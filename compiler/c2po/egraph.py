"""
Module for computing the optimal equivalent expression with respect to SCQ sizing using egglog.
"""
from __future__ import annotations
import pathlib
import dataclasses
import pprint
import resource
import signal
import sys
from typing import Optional, NewType, Any

from c2po import cpt, log, scq, util

try:
    import gurobipy as gp # type: ignore
    from gurobipy import GRB # type: ignore
except ImportError:
    raise ImportError("gurobipy is not installed")

ENodeID = NewType('ENodeID', str)
EClassID = NewType('EClassID', str)
Interval = NewType('Interval', tuple[int, int])

def encoding_timeout_handler(signum: int, frame: Any) -> None:
    raise TimeoutError("Gurobi encoding timed out")


class EncodingMemoutError(Exception):
    """Raised when Gurobi model encoding exceeds ``gurobi-max-memory`` (report as encoding_memout)."""


def _process_resident_set_mib() -> float:
    """Best-effort resident set size for this process in MiB (Linux VmRSS preferred)."""
    if sys.platform == "linux":
        try:
            with open("/proc/self/status", encoding="utf-8") as f:
                for line in f:
                    if line.startswith("VmRSS:"):
                        parts = line.split()
                        if len(parts) >= 2:
                            return int(parts[1]) / 1024.0
        except (OSError, ValueError, IndexError):
            pass
    ru = resource.getrusage(resource.RUSAGE_SELF)
    if sys.platform == "darwin":
        return float(ru.ru_maxrss) / (1024.0 * 1024.0)
    return float(ru.ru_maxrss) / 1024.0


def _raise_if_memory_over_limit(limit_mb: int) -> None:
    if limit_mb > 0 and _process_resident_set_mib() > float(limit_mb):
        raise EncodingMemoutError("encoding_memout")


# How often ``EncodingMemoutBudget.tick`` performs an RSS read (amortizes /proc and syscall cost).
_ENCODING_MEMOUT_TICK_INTERVAL = 32


@dataclasses.dataclass
class EncodingMemoutBudget:
    """
    Throttled RSS checks against the same MB cap as ``gurobi-max-memory`` for the encoding pipeline:
    JSON → EGraph, Gurobi model build, and the boundary immediately before ``model.optimize``.
    """

    limit_mb: int
    _tick: int = dataclasses.field(default=0, repr=False)

    def tick(self) -> None:
        """Call from hot loops; only reads RSS every ``_ENCODING_MEMOUT_TICK_INTERVAL`` ticks."""
        if self.limit_mb <= 0:
            return
        self._tick += 1
        if self._tick % _ENCODING_MEMOUT_TICK_INTERVAL != 0:
            return
        _raise_if_memory_over_limit(self.limit_mb)

    def check_now(self) -> None:
        """Immediate RSS check (e.g. before ``model.optimize``)."""
        _raise_if_memory_over_limit(self.limit_mb)


@dataclasses.dataclass
class ENode:
    enode_id: ENodeID
    op: str
    interval: Optional[Interval]
    string: Optional[str]
    value: Optional[bool]
    child_eclass_ids: list[EClassID]
    eclass_id: EClassID

    def is_extended_operator(self) -> bool:
        return self.op in {"Implies", "Global", "Future"}

    @staticmethod
    def from_json(id: str, content: dict) -> ENode:
        """Return an `ENode` from egglog-generated JSON."""
        enode_content = content[id]
        child_eclass_ids = [
            content[c]["eclass"]
            for c in enode_content["children"]
            if "Interval" not in c and "String" not in c and "bool" not in c
        ]

        if enode_content["op"] in {"Global", "Future", "Until", "Release"}:
            """Temporal op "G[4,10] (...)" should look like:
            {
                "function-A-Global": {
                    "op": "Global",
                    "children": ["function-B-Interval", "function-C-Operand"],
                    "eclass": "MLTL-12",
                    ...
                }
                "function-B-Interval": {
                    "op": "Interval",
                    "children": ["i64-D", "i64-E"],
                    "eclass": "IntervalSort-F",
                    ...
                }
                "function-C-Operand": {
                    ...
                }
            }
            """
            interval_id = [i for i in content[id]["children"] if "Interval" in i]
            if len(interval_id) != 1:
                raise ValueError(f"no interval found for {id}")
            interval_id = interval_id[0]
            interval_content = content[interval_id]
            if len(interval_content["children"]) != 2:
                raise ValueError(f"invalid number of children for interval {interval_id} ({len(interval_content['children'])})")
            lb_id = interval_content["children"][0]
            ub_id = interval_content["children"][1]
            lb = int(content[lb_id]["op"])
            ub = int(content[ub_id]["op"])
            return ENode(
                ENodeID(id),
                enode_content["op"],
                Interval((lb, ub)),
                None,
                None,
                child_eclass_ids,
                enode_content["eclass"],
            )
        elif enode_content["op"] == "Var":
            """Variable "a0" should look like:
            {
                "function-A-Var": {
                    "op": "Var",
                    "children": ["String-B"],
                    "eclass": "MLTL-C",
                    ...
                }
                "String-B": {
                    "op": "a0",
                    "eclass": "String-D",
                    ...
                }
            }
            """
            string_id = [i for i in enode_content["children"] if "String" in i]
            if len(string_id) != 1:
                raise ValueError(
                    f"Invalid number of strings for var {id} ({len(string_id)})"
                )
            string_id = string_id[0]
            string_value = content[string_id]["op"].strip('"')
            return ENode(
                ENodeID(id),
                enode_content["op"],
                None,
                string_value,
                None,
                child_eclass_ids,
                enode_content["eclass"],
            )
        elif enode_content["op"][0:4] == "Bool":
            """Bool true should look like:
            {
                "function-A-Bool": {
                    "op": "Bool",
                    "children": ["bool-B"],
                    "eclass": "MLTL-E",
                    ...
                }
            }
            """
            bool_id = [i for i in enode_content["children"] if "bool" in i]
            if len(bool_id) != 1:
                raise ValueError(
                    f"Invalid number of bools for var {id} ({len(bool_id)})"
                )
            bool_id = bool_id[0]
            bool_value = True if content[bool_id]["op"].find("true") > -1 else False
            return ENode(
                ENodeID(id),
                enode_content["op"],
                None,
                None,
                bool_value,
                child_eclass_ids,
                enode_content["eclass"],
            )
        else:
            """Other operators should look like:
            {
                "function-A-Operator": {
                    "op": "Operator",
                    "children": ["function-B-Operand", "function-C-Operand"],
                    "eclass": "MLTL-F",
                    ...
                }
            }
            """
            return ENode(
                ENodeID(id),
                enode_content["op"],
                None,
                None,
                None,
                child_eclass_ids,
                enode_content["eclass"],
            )
    
    def __eq__(self, __value: object) -> bool:
        return isinstance(__value, ENode) and self.enode_id ==__value.enode_id
    
    def __hash__(self) -> int:
        return hash(self.enode_id)

    def __str__(self) -> str:
        s = f"{self.enode_id}: {self.op}"
        if self.interval is not None:
            s += f"[{self.interval[0]},{self.interval[1]}]"
        if self.value is not None:
            s += f" {self.value}"
        elif self.string is not None:
            s += f" {self.string}"
        else:
            s += f" {self.child_eclass_ids}"
        return s + f" ({self.eclass_id})"

class EGraph:
    """An EGraph is a set of equivalence classes (EClasses) and the root EClass of each formula that it
    represents. Formulas can have the same root."""
    
    def __init__(
        self,
        eclasses: dict[EClassID, set[ENode]],
        root_eclasses: list[EClassID],
        atomic_exprs: dict[int, cpt.Expression],
        context: cpt.Context,
    ):
        self.eclasses = eclasses
        self.root_eclasses = root_eclasses
        # Map from atomic ID to the expression to use for it when building the extracted expressions.
        # Not `context.atomic_id_map`, which also holds nodes from the other spec set (e.g., the PT
        # copy of a signal also used in FT).
        self.atomic_exprs = atomic_exprs
        self.gurobi_enode_vars_ = {}
        self.gurobi_eclass_vars_ = {}
        self.gurobi_eclass_order_vars_ = {}
        self.context = context
        self.enodes = { n for n in eclasses.values() for n in n }
        self.gurobi_status = "ok"

    @staticmethod
    def from_json(
        content: dict[str, dict],
        atomic_exprs: dict[int, cpt.Expression],
        context: cpt.Context,
        timeout: int,
        memout_budget: Optional[EncodingMemoutBudget] = None,
    ) -> EGraph:
        """Return an `EGraph` from egglog-generated JSON. Content should the "nodes" key of the JSON.
        The roots are the operands of the `Formula` nodes, see `eqsat.to_egglog`."""
        eclasses: dict[EClassID, set[ENode]] = {}
        roots: dict[int, EClassID] = {}

        signal.signal(signal.SIGALRM, encoding_timeout_handler)
        signal.alarm(timeout)

        for enode_id in content:
            # Skip interval, string, and boolean nodes
            if (
                "Interval" in enode_id
                or "String" in enode_id
                or "i64" in enode_id
                or "bool" in enode_id
            ):
                continue

            if content[enode_id]["op"] == "Formula":
                index, root = content[enode_id]["children"]
                roots[int(content[index]["op"])] = content[root]["eclass"]
                continue

            enode = ENode.from_json(enode_id, content)

            if enode.eclass_id not in eclasses:
                eclasses[enode.eclass_id] = set()
            eclasses[enode.eclass_id].add(enode)
            if memout_budget is not None:
                memout_budget.tick()

        egraph = EGraph(eclasses, [roots[i] for i in sorted(roots)], atomic_exprs, context)
        log.debug(3, "egraph:")
        log.debug(3, "\n" + str(egraph))

        return egraph

    def get_enodes(self) -> list[ENode]:
        return sorted(self.enodes, key=lambda x: str(x.enode_id))

    def get_eclasses(self) -> list[EClassID]:
        return sorted(self.eclasses.keys(), key=lambda x: str(x))

    def get_children(self, enode: ENode) -> list[EClassID]:
        return sorted(enode.child_eclass_ids, key=lambda x: str(x))

    def get_parents(self, enode: ENode) -> list[ENode]:
        parents = []
        for enode_ in self.get_enodes():
            if enode.eclass_id in enode_.child_eclass_ids:
                parents.append(enode_)
        return parents

    def get_siblings_with_parent(self, enode: ENode) -> set[tuple[EClassID, ENode]]:
        siblings_with_parent = set()
        for parent in self.get_parents(enode):
            for sibling_eclass_id in sorted([c for c in parent.child_eclass_ids if c != enode.eclass_id], key=lambda x: str(x)):
                siblings_with_parent.add((sibling_eclass_id, parent))
        return siblings_with_parent

    def max_delay_(self) -> int:
        """Returns an upper bound on the propagation delay of every ENode in the Gurobi model.

        An extracted expression is acyclic, so each path through it visits an EClass at most once
        and its delay is at most the sum of the largest interval upper bound in each EClass. An
        inactive ENode can sit on top of such a path, which adds at most one more interval.
        """
        largest = [
            max((enode.interval[1] for enode in enodes if enode.interval), default=0)
            for enodes in self.eclasses.values()
        ]
        return sum(largest) + max(largest, default=0)

    def build_gurobi_model_(self, env: gp.Env, extended: bool, memout_budget: EncodingMemoutBudget) -> gp.Model:
        """Returns a Gurobi model representing the EGraph."""
        start_time = util.get_rusage_time()

        finished = False
        model: Optional[gp.Model] = None
        try:
            memout_budget.check_now()
            model = gp.Model("EGraph", env=env)

            eclass_vars: dict[EClassID, gp.Var] = {}
            eclass_wpd_vars: dict[EClassID, gp.Var] = {}
            eclass_bpd_vars: dict[EClassID, gp.Var] = {}
            enode_vars: dict[ENode, gp.Var] = {}
            enode_wpd_vars: dict[ENode, gp.Var] = {}
            enode_bpd_vars: dict[ENode, gp.Var] = {}
            wpd_active_vars: dict[ENode, gp.Var] = {}
            wpd_active_siblings_vars: dict[ENode, dict[ENode, dict[ENode, gp.Var]]] = {}
            max_sib_wpd_vars: dict[ENode, gp.Var] = {}
            wpb_bpd_diff_vars: dict[ENode, gp.Var] = {}
            cost_vars: dict[ENode, gp.Var] = {}
            cost_active_vars: dict[ENode, gp.Var] = {}
            eclass_order_vars: dict[EClassID, gp.Var] = {}

            # Every integer variable needs an upper bound: without one, Gurobi cannot linearize the
            # products of binary and integer variables below and falls back to much weaker SOS
            # constraints.
            max_delay = self.max_delay_()
            max_order = len(self.eclasses)
    
            for eclass_id in self.get_eclasses():
                memout_budget.tick()
                eclass_vars[eclass_id] = model.addVar(vtype=GRB.BINARY, name=f"eclass({eclass_id})")
                eclass_order_vars[eclass_id] = model.addVar(ub=max_order, vtype=GRB.INTEGER, name=f"eclass_order({eclass_id})")
                eclass_wpd_vars[eclass_id] = model.addVar(ub=max_delay, vtype=GRB.INTEGER, name=f"wpd_eclass({eclass_id})")
                eclass_bpd_vars[eclass_id] = model.addVar(ub=max_delay, vtype=GRB.INTEGER, name=f"bpd_eclass({eclass_id})")
    
            for enode in self.get_enodes():
                memout_budget.tick()
                enode_vars[enode] = model.addVar(vtype=GRB.BINARY, name=f"enode({enode.enode_id})")
                enode_wpd_vars[enode] = model.addVar(ub=max_delay, vtype=GRB.INTEGER, name=f"wpd_enode({enode.enode_id})")
                enode_bpd_vars[enode] = model.addVar(ub=max_delay, vtype=GRB.INTEGER, name=f"bpd_enode({enode.enode_id})")
                wpd_active_vars[enode] = model.addVar(ub=max_delay, vtype=GRB.INTEGER, name=f"wpd_active({enode.enode_id})")
    
                wpd_active_siblings_vars[enode] = {}
                for sibling_enode, parent_enode in [
                    (sibling_enode, parent_enode)
                    for sibling_eclass_id, parent_enode in self.get_siblings_with_parent(
                        enode
                    )
                    for sibling_enode in sorted(self.eclasses[sibling_eclass_id], key=lambda x: str(x.enode_id))
                ]:
                    memout_budget.tick()
                    if parent_enode not in wpd_active_siblings_vars[enode]:
                        wpd_active_siblings_vars[enode][parent_enode] = {}
                    wpd_active_siblings_vars[enode][parent_enode][sibling_enode] = (
                        model.addVar(
                            ub=max_delay,
                            vtype=GRB.INTEGER,
                            name=f"wpd_active_sibling({enode.enode_id},{parent_enode.enode_id},{sibling_enode.enode_id})",
                        )
                    )
    
                max_sib_wpd_vars[enode] = model.addVar(ub=max_delay, vtype=GRB.INTEGER, name=f"max_sib_wpd({enode.enode_id})")
                wpb_bpd_diff_vars[enode] = model.addVar(lb=-max_delay, ub=max_delay, vtype=GRB.INTEGER, name=f"wpb_bpd_diff({enode.enode_id})")
                cost_vars[enode] = model.addVar(ub=max_delay, vtype=GRB.INTEGER, name=f"cost({enode.enode_id})")
                cost_active_vars[enode] = model.addVar(ub=max_delay + 1, vtype=GRB.INTEGER, name=f"cost_active({enode.enode_id})")
    
            for root_eclass in set(self.root_eclasses):
                model.addConstr(eclass_vars[root_eclass] == 1)
    
            if not extended:
                for enode in [enode for enode in self.enodes if enode.is_extended_operator()]:
                    memout_budget.tick()
                    model.addConstr(enode_vars[enode] == 0)
    
            # For each enode n, if n=1 then all of n's children must be 1
            # n * len(children(n)) == n * sum(children(n))
            for enode in self.get_enodes():
                memout_budget.tick()
                var = enode_vars[enode]
                child_sum = gp.quicksum(eclass_vars[child] for child in self.get_children(enode))
                len_child = len(enode.child_eclass_ids)
                model.addConstr((var * len_child) == (var * child_sum))
    
            # For each eclass c, if c=1 then n=1 for exactly one of the nodes n in c
            # c == sum(nodes(c))
            for eclass_id in self.get_eclasses():
                memout_budget.tick()
                eclass_var = eclass_vars[eclass_id]
                nodes_sum = gp.quicksum(enode_vars[enode] for enode in self.eclasses[eclass_id])
                model.addConstr(eclass_var == nodes_sum)
    
            # For each enode n, wpd(n) = max(wpd(children(n))) + n.interval[1]
            # bpd(n) = min(bpd(children(n))) + n.interval[0]
            for enode in self.get_enodes():
                memout_budget.tick()
                enode_wpd_var = enode_wpd_vars[enode]
                enode_bpd_var = enode_bpd_vars[enode]
                eclass_wpd_var = eclass_wpd_vars[enode.eclass_id]
                eclass_bpd_var = eclass_bpd_vars[enode.eclass_id]
                # Special case for variables and booleans. We check if any of the nodes in the eclass
                # are variables or booleans in case a temporal operator is in the eclass (probably
                # something like G[a,b] true). If we don't do this then wpd and bpd constraints become
                # infeasible.
                if any([e.op == "Var" or e.op == "Bool" for e in self.eclasses[enode.eclass_id]]):
                    model.addConstr(enode_wpd_var == 0)
                    model.addConstr(enode_bpd_var == 0)
                elif enode.interval is None:
                    model.addConstr(
                        enode_wpd_var == gp.max_(
                            *[eclass_wpd_vars[c] for c in enode.child_eclass_ids],
                            constant=0
                        )
                    )
                    model.addConstr(
                        enode_bpd_var == gp.min_(
                            *[eclass_bpd_vars[c] for c in enode.child_eclass_ids]
                        )
                    )
                else:
                    tmp_wpd_var = model.addVar(ub=max_delay, vtype=GRB.INTEGER, name=f"wpd_tmp_{enode.enode_id}")
                    tmp_bpd_var = model.addVar(ub=max_delay, vtype=GRB.INTEGER, name=f"bpd_tmp_{enode.enode_id}")
                    model.addConstr(
                        tmp_wpd_var == gp.max_(
                            *[eclass_wpd_vars[c] for c in enode.child_eclass_ids],
                            constant=0
                        )
                    )
                    model.addConstr(enode_wpd_var == tmp_wpd_var + enode.interval[1])
                    model.addConstr(
                        tmp_bpd_var == gp.min_(
                            *[eclass_bpd_vars[c] for c in enode.child_eclass_ids]
                        )
                    )
                    model.addConstr(enode_bpd_var == tmp_bpd_var + enode.interval[0])
    
            # For each eclass c, wpd(c) = max(enode_vars[n] * wpd_enode(n) for n in c)
            # bpd(c) = min(enode_vars[n] * bpd_enode(n) for n in c)
            for eclass_id in self.get_eclasses():
                memout_budget.tick()
                eclass_wpd_var = eclass_wpd_vars[eclass_id]
                eclass_bpd_var = eclass_bpd_vars[eclass_id]
                enodes_sum = gp.quicksum(enode_vars[enode] * enode_wpd_vars[enode] for enode in self.eclasses[eclass_id])
                model.addConstr(eclass_wpd_var == enodes_sum)
                enodes_sum = gp.quicksum(enode_vars[enode] * enode_bpd_vars[enode] for enode in self.eclasses[eclass_id])
                model.addConstr(eclass_bpd_var == enodes_sum)
    
            for enode in self.get_enodes():
                memout_budget.tick()
                wpd_active_var = wpd_active_vars[enode]
                max_sib_wpd_var = max_sib_wpd_vars[enode]
                wpb_bpd_diff_var = wpb_bpd_diff_vars[enode]
                cost_var = cost_vars[enode]
                cost_active_var = cost_active_vars[enode]
    
                # Boolean nodes have no SCQ size
                if enode.op == "Bool":
                    model.addConstr(wpd_active_var == 0)
                    model.addConstr(max_sib_wpd_var == 0)
                    model.addConstr(wpb_bpd_diff_var == 0)
                    model.addConstr(cost_var == 0)
                    model.addConstr(cost_active_var == 0)
                    continue
    
                model.addConstr(wpd_active_var == enode_vars[enode] * enode_wpd_vars[enode])
    
                # Siblings are only counted if their shared parent is active
                for sibling_enode, parent_enode in [
                    (sibling_enode, parent_enode)
                    for sibling_eclass_id, parent_enode in self.get_siblings_with_parent(
                        enode
                    )
                    for sibling_enode in self.eclasses[sibling_eclass_id]
                ]:
                    memout_budget.tick()
                    model.addConstr(
                        wpd_active_siblings_vars[enode][parent_enode][sibling_enode]
                        == enode_vars[parent_enode] * wpd_active_vars[sibling_enode]
                    )
    
                model.addConstr(max_sib_wpd_var == gp.max_(
                        *[
                            wpd_active_siblings_vars[enode][parent_enode][sibling_enode] 
                            for sibling_eclass_id, parent_enode in self.get_siblings_with_parent(
                                enode
                            )
                            for sibling_enode in self.eclasses[sibling_eclass_id]
                        ],
                        constant=0
                    ),
                )
    
                model.addConstr(wpb_bpd_diff_var == (max_sib_wpd_var - enode_bpd_vars[enode]))
                model.addConstr(cost_var == gp.max_(wpb_bpd_diff_var, constant=0))
                model.addConstr(cost_active_var == enode_vars[enode] * (cost_var + 1))
    
            # Enforce strict topological ordering of active enodes
            for enode in self.get_enodes():
                memout_budget.tick()
                for eclass_id in self.get_children(enode):
                    model.addConstr(
                        enode_vars[enode] * eclass_order_vars[eclass_id] <= eclass_order_vars[enode.eclass_id] - 1
                    )
    
            model.setObjective(gp.quicksum(cost_active_vars[enode] for enode in self.get_enodes()), GRB.MINIMIZE)
    
            self.gurobi_enode_vars_ = enode_vars
            self.gurobi_eclass_vars_ = eclass_vars
            self.gurobi_eclass_order_vars_ = eclass_order_vars
    
            self.context.stats.eqsat_gurobi_encoding_time = util.get_rusage_time() - start_time
    
            finished = True
            return model
        except EncodingMemoutError:
            raise
        except gp.GurobiError as e:
            if "Out of memory" in str(e):
                raise EncodingMemoutError("encoding_memout") from e
            raise
        except MemoryError as e:
            raise EncodingMemoutError("encoding_memout") from e
        finally:
            if not finished and model is not None:
                model.dispose()

    def match_exprs_(self, exprs: list[cpt.Expression]) -> Optional[dict[EClassID, ENode]]:
        """Returns a map from each EClass that `exprs` use to the ENode that represents it, where
        `exprs` has an expression for each root. Returns None if the EGraph does not represent them."""
        operators = {
            cpt.OperatorKind.LOGICAL_NEGATE: "Not",
            cpt.OperatorKind.LOGICAL_IMPLIES: "Implies",
            cpt.OperatorKind.LOGICAL_EQUIV: "Equiv",
            cpt.OperatorKind.GLOBAL: "Global",
            cpt.OperatorKind.FUTURE: "Future",
            cpt.OperatorKind.UNTIL: "Until",
            cpt.OperatorKind.RELEASE: "Release",
        }

        enodes: dict[tuple, ENode] = {}
        for enode in self.get_enodes():
            data = enode.string if enode.op == "Var" else enode.value
            interval = tuple(enode.interval) if enode.interval else None
            enodes.setdefault((enode.op, data, interval, tuple(enode.child_eclass_ids)), enode)

        repr_map: dict[EClassID, ENode] = {}
        eclass_ids: dict[int, EClassID] = {}

        stack = [(expr, False) for expr in reversed(exprs)]
        while stack:
            expr, visited_children = stack.pop()
            if id(expr) in eclass_ids:
                continue
            is_atomic = expr in self.context.atomic_id_map
            if not visited_children and not is_atomic:
                stack.append((expr, True))
                stack.extend((child, False) for child in reversed(expr.children))
                continue

            key: tuple
            if is_atomic:
                key = ("Var", f"a{self.context.atomic_id_map[expr]}", None, ())
            elif isinstance(expr, cpt.Constant):
                key = ("Bool", bool(expr.value), None, ())
            elif isinstance(expr, cpt.Operator):
                children = tuple(eclass_ids[id(child)] for child in expr.children)
                op = operators.get(expr.operator)
                if expr.operator is cpt.OperatorKind.LOGICAL_AND:
                    op = f"And{len(children)}"
                elif expr.operator is cpt.OperatorKind.LOGICAL_OR:
                    op = f"Or{len(children)}"
                interval = None
                if isinstance(expr, cpt.TemporalOperator):
                    interval = (expr.interval.lb, expr.interval.ub)
                key = (op, None, interval, children)
            else:
                return None

            enode = enodes.get(key)
            if enode is None:
                log.debug(2, f"not in e-graph: {repr(expr)}")
                return None
            eclass_ids[id(expr)] = enode.eclass_id
            # Only one ENode can represent an EClass, even if `exprs` use several
            repr_map.setdefault(enode.eclass_id, enode)

        if [eclass_ids[id(expr)] for expr in exprs] != self.root_eclasses:
            return None
        return repr_map

    def set_start_(self, repr_map: dict[EClassID, ENode]) -> bool:
        """Sets the solution that Gurobi starts from to the expressions in `repr_map`, which can have
        unused EClasses. Returns False if there are no such expressions, i.e., they are cyclic."""
        # Maps each EClass to the length of its longest path to a leaf, or 0 while visiting it
        order: dict[EClassID, int] = {}
        stack = [(root_eclass, False) for root_eclass in self.root_eclasses]
        while stack:
            eclass_id, visited_children = stack.pop()
            children = repr_map[eclass_id].child_eclass_ids
            if visited_children:
                order[eclass_id] = 1 + max((order[child] for child in children), default=0)
            elif eclass_id not in order:
                order[eclass_id] = 0
                stack.append((eclass_id, True))
                stack.extend((child, False) for child in children)
            elif order[eclass_id] == 0:
                return False

        # Gurobi computes the values of the other variables from these
        for eclass_id, enodes in self.eclasses.items():
            self.gurobi_eclass_vars_[eclass_id].Start = int(eclass_id in order)
            self.gurobi_eclass_order_vars_[eclass_id].Start = order.get(eclass_id, 1)
            for enode in enodes:
                self.gurobi_enode_vars_[enode].Start = int(
                    eclass_id in order and repr_map[eclass_id] == enode
                )
        return True

    def build_repr_map_(self) -> dict[EClassID, ENode]:
        """
        Builds a map of ENode representative for each active EClass based on the Gurobi variables.
        The representative is the ENode that is active in the EClass. An EClass or ENode is active
        if its Gurobi variable value is 1 (up to the solver's integrality tolerance).
        """
        log.debug(2, "building repr map")

        repr_map: dict[EClassID, ENode] = {}
        for eclass_id in [
            c for c in self.eclasses if self.gurobi_eclass_vars_[c].X > 0.5
        ]:
            for enode in self.eclasses[eclass_id]:
                if self.gurobi_enode_vars_[enode].X > 0.5:
                    repr_map[eclass_id] = enode
                    break

        log.debug(3, "repr_map:")
        log.debug(3, pprint.pformat(repr_map))

        return repr_map

    def build_exprs_(self, repr_map: dict[EClassID, ENode]) -> list[cpt.Expression]:
        """
        Converts the repr_map into a CPT Expression for each root. The repr_map is a map of active
        EClassIDs to ENodes, where each ENode is the representative of the EClass. The expressions
        only share atomics, and the atomics keep their current parents.
        """
        log.debug(2, "building expr")

        def build_expr_recur(enode: ENode) -> cpt.Expression:
            if enode.op == "Bool":
                return cpt.Constant(log.EMPTY_FILE_LOC, enode.value)
            elif enode.op == "Var":
                if not enode.string:
                    raise ValueError("No string for Var")

                expr = self.atomic_exprs.get(int(enode.string.replace('"', "")[1:]))

                if expr is None:
                    raise ValueError(f"No expression found for atomic {enode.string}")

                return expr
            elif enode.op == "Not":
                return cpt.Operator.LogicalNegate(
                    log.EMPTY_FILE_LOC,
                    build_expr_recur(repr_map[enode.child_eclass_ids[0]]),
                )
            elif enode.op[0:3] == "And":
                return cpt.Operator.LogicalAnd(
                    log.EMPTY_FILE_LOC,
                    [build_expr_recur(repr_map[c]) for c in enode.child_eclass_ids],
                )
            elif enode.op[0:2] == "Or":
                return cpt.Operator.LogicalOr(
                    log.EMPTY_FILE_LOC,
                    [build_expr_recur(repr_map[c]) for c in enode.child_eclass_ids],
                )
            elif enode.op == "Equiv":
                return cpt.Operator.LogicalIff(
                    log.EMPTY_FILE_LOC,
                    build_expr_recur(repr_map[enode.child_eclass_ids[0]]),
                    build_expr_recur(repr_map[enode.child_eclass_ids[1]]),
                )
            elif enode.op == "Implies":
                return cpt.Operator.LogicalImplies(
                    log.EMPTY_FILE_LOC,
                    build_expr_recur(repr_map[enode.child_eclass_ids[0]]),
                    build_expr_recur(repr_map[enode.child_eclass_ids[1]]),
                )
            elif enode.op == "Global" and enode.interval is not None:
                return cpt.TemporalOperator.Global(
                    log.EMPTY_FILE_LOC,
                    enode.interval[0],
                    enode.interval[1],
                    build_expr_recur(repr_map[enode.child_eclass_ids[0]]),
                )
            elif enode.op == "Future" and enode.interval is not None:
                return cpt.TemporalOperator.Future(
                    log.EMPTY_FILE_LOC,
                    enode.interval[0],
                    enode.interval[1],
                    build_expr_recur(repr_map[enode.child_eclass_ids[0]]),
                )
            elif enode.op == "Until" and enode.interval is not None:
                return cpt.TemporalOperator.Until(
                    log.EMPTY_FILE_LOC,
                    enode.interval[0],
                    enode.interval[1],
                    build_expr_recur(repr_map[enode.child_eclass_ids[0]]),
                    build_expr_recur(repr_map[enode.child_eclass_ids[1]]),
                )
            elif enode.op == "Release" and enode.interval is not None:
                return cpt.TemporalOperator.Release(
                    log.EMPTY_FILE_LOC,
                    enode.interval[0],
                    enode.interval[1],
                    build_expr_recur(repr_map[enode.child_eclass_ids[0]]),
                    build_expr_recur(repr_map[enode.child_eclass_ids[1]]),
                )
            else:
                raise ValueError(f"Invalid node type {enode.op}")

        return [build_expr_recur(repr_map[root_eclass]) for root_eclass in self.root_eclasses]

    def extract(
        self,
        max_time: float,
        max_memory: int,
        num_gurobi_threads: int,
        extended: bool,
        model_filename: Optional[str] = None,
        memout_budget: Optional[EncodingMemoutBudget] = None,
        start: Optional[list[cpt.Expression]] = None,
    ) -> Optional[list[cpt.Expression]]:
        """
        Extracts an expression for each root from the EGraph using Gurobi optimizer, such that the
        total SCQ size of all expressions is minimal. Nodes that expressions share are counted once.

        Args:
            max_time: The maximum time to allow for the Gurobi optimizer in seconds
            max_memory: The maximum memory to allow for the Gurobi optimizer in MB
            num_gurobi_threads: Number of Gurobi solver threads (0 lets Gurobi decide)
            extended: Whether to include extended operators in the expression
            model_filename: The path to write the Gurobi model to (prior to extraction, only supported if `extraction-method` is `ilp`)
            memout_budget: Optional shared RSS budget (JSON ingest through pre-optimize); if omitted, one is created from ``max_memory``.
            start: An expression for each root that Gurobi starts from, if the EGraph represents them
        """
        budget = memout_budget if memout_budget is not None else EncodingMemoutBudget(int(max_memory))
        with gp.Env(empty=True) as env:
            env.setParam('OutputFlag', 0)
            if max_time > 0:
                env.setParam('TimeLimit', max_time)
            if max_memory > 0:
                # Gurobi expects memory in GB, so we convert from MB to GB.
                max_memory_ = int(max_memory / 1000)
                env.setParam('MemLimit', max_memory_)
            if num_gurobi_threads > 0:
                env.setParam('Threads', int(num_gurobi_threads))
            # By default, Gurobi stops within 0.01% of the optimum, which is more than 1 for sizes over
            # 10,000. Sizes are integers, so a solution less than 1 above the bound is optimal.
            env.setParam('MIPGap', 0)
            env.setParam('MIPGapAbs', 0.5)

            try:
                env.start()
            except gp.GurobiError as e:
                signal.alarm(0) # Disable the timeout handler
                if "Unable to open Gurobi license file" in str(e):
                    log.warning("gurobi failed to open license file")
                    self.context.stats.eqsat_gurobi_solver_status = "bad_license"
                    self.gurobi_status = "bad_license"
                    return None
                log.internal(f"gurobi failed to start: {e}")
                self.context.stats.eqsat_gurobi_solver_status = "start_failure"
                self.gurobi_status = "failure"
                return None

            try:
                model = self.build_gurobi_model_(env, extended, budget)
            except EncodingMemoutError:
                signal.alarm(0)
                log.warning(f"gurobi encoding exceeded memory limit ({max_memory} MB)")
                raise
            except gp.GurobiError as e:
                signal.alarm(0) # Disable the timeout handler
                log.warning(f"gurobi model building failed: {e}")
                self.context.stats.eqsat_gurobi_solver_status = "encoding_failure"
                self.gurobi_status = "failure"
                return None
            except TimeoutError:
                signal.alarm(0) # Disable the timeout handler
                log.warning(f"gurobi encoding timed out after {max_time} seconds")
                self.context.stats.eqsat_gurobi_solver_status = "encoding_timeout"
                self.gurobi_status = "timeout"
                return None
            except Exception as e:
                signal.alarm(0) # Disable the timeout handler
                log.warning(str(e))
                self.context.stats.eqsat_gurobi_solver_status = "encoding_timeout"
                self.gurobi_status = "timeout"
                return None

            if start is not None:
                start_repr_map = self.match_exprs_(start)
                if start_repr_map is None or not self.set_start_(start_repr_map):
                    log.debug(1, "e-graph does not represent the greedy solution, starting without it")

            # This is where encoding is complete. We disable the alarm to avoid the timeout
            # handler from interrupting the optimization.
            signal.alarm(0) 

            if model_filename is not None:
                budget.tick()
                model.write(model_filename)

            log.debug(2, "optimizing gurobi model")
            try:
                budget.check_now()
                model.optimize()
            except EncodingMemoutError:
                log.warning(f"gurobi encoding exceeded memory limit ({max_memory} MB)")
                raise
            except Exception as e:
                if "Model too large for size-limited license" in str(e):
                    log.error("gurobi model too large for size-limited license; see https://gurobi.com/unrestricted for more information")
                    self.context.stats.eqsat_gurobi_solver_status = "bad_license"
                    self.gurobi_status = "bad_license"
                    return None
                elif "Out of memory" in str(e):
                    log.warning(f"gurobi ran out of memory after {max_memory} MB")
                    self.context.stats.eqsat_gurobi_solver_status = "memout"
                    self.gurobi_status = "memout"
                    return None
                log.internal(f"gurobi optimization failed: {e}")
                self.context.stats.eqsat_gurobi_solver_status = "failure"
                self.gurobi_status = "failure"
                return None

            self.context.stats.eqsat_gurobi_solver_time = model.getAttr("Runtime")
            self.context.stats.eqsat_gurobi_solver_status = "ok"

            if model.status == GRB.INFEASIBLE:
                iis_path = pathlib.Path("model.ilp")
                log.internal(
                    f"gurobi model is infeasible, computing IIS and saving to {iis_path}\n"
                     "    this may take some time..."
                )
                model.computeIIS()
                model.write(str(iis_path))
                self.context.stats.eqsat_gurobi_solver_status = "infeasible"
                self.gurobi_status = "infeasible"
                return None
            elif model.status == GRB.TIME_LIMIT:
                log.warning(f"gurobi timed out after {max_time} seconds")
                self.context.stats.eqsat_gurobi_solver_status = "timeout"
                self.context.stats.eqsat_gurobi_solver_time = -1.0
                self.gurobi_status = "timeout"

                # Use the best solution found so far, if any
                if model.SolCount == 0:
                    return None
                log.warning("using best solution found by gurobi, which may not be optimal")
            elif model.status == GRB.MEM_LIMIT:
                log.warning(f"gurobi ran out of memory after {max_memory} MB")
                self.context.stats.eqsat_gurobi_solver_status = "memout"
                self.gurobi_status = "memout"
                return None
            elif model.status != GRB.OPTIMAL:
                log.internal(f"gurobi failed with status {model.status}")
                self.context.stats.eqsat_gurobi_solver_status = "failure"
                self.gurobi_status = "failure"
                return None

            log.debug(3, "Gurobi variables:")
            for v in sorted(model.getVars(), key=lambda x: x.VarName):
                log.debug(3, f"  {v.VarName:33} {v.X:g}")
            log.debug(3, f"Minimum cost: {model.ObjVal:g}")

            objective = round(model.ObjVal)

            log.debug(3, f"num enodes active: {sum(1 for enode in self.enodes if self.gurobi_enode_vars_[enode].X == 1)}")
            log.debug(3, f"enodes active: {[enode.enode_id for enode in self.enodes if self.gurobi_enode_vars_[enode].X == 1]}")

        repr_map = self.build_repr_map_()
        result = self.build_exprs_(repr_map)

        size = scq.compute_expr_size(result, self.context)
        # A solution that is not optimal can have active ENodes that no root uses, which only the
        # objective counts
        if size > objective or (size < objective and self.gurobi_status == "ok"):
            log.warning(
                f"size of extracted formulas ({size}) does not match gurobi objective ({objective}), "
                "the formulas may not be optimal"
            )

        return result

    def __str__(self) -> str:
        """Returns a string representation of the entire EGraph."""
        result = f"Roots: {', '.join(self.root_eclasses)}\n"
        for eclass_id, enodes in sorted(self.eclasses.items()):
            result += f"EClass({eclass_id}):\n"
            for enode in sorted(enodes, key=lambda x: x.enode_id):
                result += f"  {enode}\n"
        return result[:-1] # Remove the last newline
