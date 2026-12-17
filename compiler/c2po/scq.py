from __future__ import annotations
from typing import cast, Any
from c2po import cpt, log, types, command

def compute_scq_sizes_(
    exprs: list[cpt.Expression],
    context: cpt.Context,
    scq_constant: int = 0,
    merge_equal: bool = False,
) -> dict[cpt.Expression, tuple[int, int]]:
    """Computes the SCQ slots of each node in `exprs`. Returns a mapping of nodes to their respective
    SCQ slots, the size of a node's SCQ is the difference of the two. Does not change any nodes.

    Only parents in `exprs` are considered, not parents in other expressions.

    `scq_constant` is a constant to add to the SCQ size of each node. If `merge_equal` is set, then
    structurally equal nodes are treated as one node, as they are after CSE, and only the first one
    is in the mapping.
    """
    keys = cpt.StructuralKeys()

    def key(expr: cpt.Expression) -> int:
        return keys.key(expr) if merge_equal else id(expr)

    nodes = [
        expr
        for expr in cpt.postorder(exprs, context)
        if not isinstance(expr, cpt.SpecSection)
    ]

    max_sibling_wpd: dict[int, int] = {}
    for parent in nodes:
        children = [(key(child), child.wpd) for child in parent.children]
        for child_key, _ in children:
            max_sibling_wpd[child_key] = max(
                [max_sibling_wpd.get(child_key, 0)]
                + [wpd for sibling_key, wpd in children if sibling_key != child_key]
            )

    total_scq_size = 0
    scq: dict[cpt.Expression, tuple[int, int]] = {}
    visited: set[int] = set()

    for expr in nodes:
        if isinstance(expr, cpt.Formula):
            scq_size = 1 + scq_constant
        elif (
            expr.engine != types.R2U2Engine.TEMPORAL_LOGIC
            and expr not in context.atomic_id_map
        ):
            continue
        elif key(expr) in visited:
            continue
        elif isinstance(expr, cpt.Constant) and types.is_bool_type(expr.type):
            # Constant booleans have no SCQ size
            scq_size = 0
        else:
            max_wpd = max_sibling_wpd.get(key(expr), 0)
            scq_size = max(max_wpd - expr.bpd, 0) + 1 + scq_constant
            log.debug(2, f"max_wpd: {max_wpd}, expr.bpd: {expr.bpd}")

        visited.add(key(expr))
        scq[expr] = (total_scq_size, total_scq_size + scq_size)
        total_scq_size += scq_size
        log.debug(2, f"scq_size({repr(expr)}) = {scq_size}")

    return scq

def compute_expr_size(
    expr: cpt.Expression | list[cpt.Expression], context: cpt.Context
) -> int:
    """Returns the total SCQ size of `expr` on its own, or of all expressions together if `expr` is a
    list, without changing anything. This is the size that `compute_scq_sizes` computes after CSE,
    excluding the enclosing formulas.
    """
    exprs = expr if isinstance(expr, list) else [expr]
    scq = compute_scq_sizes_(exprs, context, merge_equal=True)
    return sum(end - start for start, end in scq.values())

def compute_scq_sizes(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """Computes SCQ sizes for each node and assigns them to the nodes. Stores the total SCQ size in
    `program` and `context.stats`.
    
    `options` is a dictionary of options for the SCQ size computation.
    - `scq-constant`: A constant to add to the SCQ size of each node
    """
    scq = compute_scq_sizes_(
        cast("list[cpt.Expression]", program.get_specs()), context, options["scq_constant"]
    )

    for expr, (start, end) in scq.items():
        expr.scq_size = end - start
        expr.scq = (start, end)

    total_scq_size = sum(expr.scq_size for expr in scq)
    log.debug(2, f"program SCQ size: {total_scq_size}")

    program.total_scq_size = total_scq_size
    context.stats.total_scq_size = total_scq_size

    return command.ReturnCode.SUCCESS


compute_scq_sizes_command = command.Command(
    name="compute_scq_sizes",
    description="Compute SCQ sizes for the program. Likely does not need to be run manually.",
    options=[{
        "name": "scq-constant",
        "description": "A constant to add to the SCQ size of each node",
        "required": False,
        "type": int,
        "default": 0,
        "choices": None
    }],
    func=compute_scq_sizes,
    # FIXME: SCQ computation gets invalidated any time the program is modified, we need to check for this
    guards=[command.VALID_PROGRAM, command.WELL_TYPED, command.DESUGARED],
)
command.CommandRegistry.register(compute_scq_sizes_command)
