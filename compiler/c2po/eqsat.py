"""
Module for computing the optimal equivalent expression with respect to SCQ sizing using egglog.
"""
from __future__ import annotations
import enum
import subprocess
import shutil
import pathlib
import tempfile
import json
import signal
from typing import cast, Any, Optional
from c2po import cpt, log, util, types, sat, scq, command, parse_egglog_output

try:
    from c2po import egraph
except ImportError:
    egraph = None

SRC_DIR = pathlib.Path(__file__).parent
EGGLOG_DIR = SRC_DIR / "egglog"
GREEDY_DIR = EGGLOG_DIR / "greedy"
ILP_DIR = EGGLOG_DIR / "ilp"
REWRITES_DIR = EGGLOG_DIR / "rewrites"

GREEDY_EXTRACTION_PATHS = [
    GREEDY_DIR / "mltl.egg",
    GREEDY_DIR / "wpd.egg",
    GREEDY_DIR / "bpd.egg",
]

GREEDY_EXTENDED_COST_PATH = GREEDY_DIR / "cost_extended.egg"
GREEDY_COST_PATH = GREEDY_DIR / "cost.egg"

ILP_EXTRACTION_PATHS = [
    ILP_DIR / "mltl.egg"
]

REWRITE_PATHS = {
    "associative": REWRITES_DIR / "associative.egg",
    "commutative": REWRITES_DIR / "commutative.egg",
    "multi_arity": REWRITES_DIR / "multi_arity.egg",
    "const_folding": REWRITES_DIR / "const_folding.egg",
    "temporal": REWRITES_DIR / "temporal.egg",
}

def find_egglog(
    context: cpt.Context, use_experimental: bool = False, use_context_path: bool = True
) -> Optional[str]:
    """Find egglog executable by checking the context first, then checking PATH, then compiler/deps/egglog[-experimental]/target/release.

    Args:
        `use_experimental`: Whether to check for egglog-experimental executable (default: False)
        `use_context_path`: Whether to check the path set in the context (default: True)

    Returns:
        The path to egglog if found, otherwise returns None.
    """
    # First, check if the egglog path is set in the context and is executable
    if use_context_path and context.egglog_path is not None and util.check_executable(context.egglog_path):
        return context.egglog_path

    # First, check if 'egglog' or 'egglog-experimental' is in PATH
    egglog_in_path = shutil.which(
        "egglog" if not use_experimental else "egglog-experimental"
    )
    if egglog_in_path is not None and util.check_executable(egglog_in_path):
        return egglog_in_path

    # If not in PATH, check in compiler/deps/egglog[-experimental]/target/release
    compiler_dir = pathlib.Path(__file__).parent.parent
    deps_path = (
        compiler_dir
        / "deps"
        / ("egglog" if not use_experimental else "egglog-experimental")
        / "target"
        / "release"
        / ("egglog" if not use_experimental else "egglog-experimental")
    )
    if util.check_executable(str(deps_path)):
        return str(deps_path)
    return None
    
def to_egglog(
    exprs: list[cpt.Expression], context: cpt.Context, options: dict[str, Any]
) -> str:
    """Generates the egglog encoding for `exprs` and returns it as a string. All expressions are in the
    same e-graph, so they share equivalent subexpressions.
    
    `options` is a dictionary of options for the writing.
    - `greedy-extraction`: Whether to enable greedy extraction of the egglog output
    - `associative`: Whether to enable associative rewrites
    - `commutative`: Whether to enable commutative rewrites
    - `multi-arity`: Whether to enable multi-arity rewrites
    - `const-folding`: Whether to enable const folding
    - `temporal`: Whether to enable temporal rewrites
    - `extended`: Whether to enable extended operator rewrites

    Returns:
        The egglog encoding for `exprs`. With greedy extraction, it extracts each of `exprs` in order.
        Otherwise, the operand of the node `(Formula i e)` is the i-th of `exprs`.
    """
    egglog = ""

    for path in (
        GREEDY_EXTRACTION_PATHS
        if options["greedy_extraction"]
        else ILP_EXTRACTION_PATHS
    ):
        with open(path, "r") as f:
            egglog += f.read()
            egglog += "\n\n"

    if options["extended"] and options["greedy_extraction"]:
        with open(GREEDY_EXTENDED_COST_PATH, "r") as f:
            egglog += f.read()
            egglog += "\n\n"
    elif options["greedy_extraction"]:
        with open(GREEDY_COST_PATH, "r") as f:
            # To force extraction to avoid extended operators, we set their costs to wpd * 2. 
            # No term in the egraph will have a cost greater than this.
            egglog += f.read().replace("MAX_COST", str(max(expr.wpd for expr in exprs) * 2))
            egglog += "\n\n"

    for rewrite, path in REWRITE_PATHS.items():
        if options.get(rewrite, False):
            with open(path, "r") as f:
                egglog += f.read()
                egglog += "\n\n"

    start_time = util.get_rusage_time()

    expr_cnt = 0
    expr_map: dict[cpt.Expression, int] = {}

    # Assign an integer to every non-Booleanizer expression (that is not an Atomic) in the program
    for expr in cpt.postorder(exprs, context):
        if (
            expr.engine == types.R2U2Engine.BOOLEANIZER
            and not isinstance(expr, cpt.Atomic)
            # Boolean constants (e.g., the `true` in `true U[a,b] p`) may be
            # assigned to the Booleanizer but are still TL operands.
            and not (isinstance(expr, cpt.Constant) and types.is_bool_type(expr.type))
        ):
            continue

        expr_map[expr] = expr_cnt
        expr_cnt += 1

        if isinstance(expr, cpt.Constant) and types.is_bool_type(expr.type):
            egglog += f"(let $e{expr_map[expr]} (Bool {expr.symbol.lower()}))\n"
        elif expr in context.atomic_id_map:
            egglog += f'(let $e{expr_map[expr]} (Var "a{context.atomic_id_map[expr]}"))\n'
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_NEGATE):
            egglog += f"(let $e{expr_map[expr]} (Not $e{expr_map[expr.children[0]]}))\n"
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_AND):
            arity = len(expr.children)
            egglog += f"(let $e{expr_map[expr]} (And{arity} {' '.join([f'$e{expr_map[c]}' for c in expr.children])}))\n"
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_OR):
            arity = len(expr.children)
            egglog += f"(let $e{expr_map[expr]} (Or{arity} {' '.join([f'$e{expr_map[c]}' for c in expr.children])}))\n"
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_IMPLIES):
            egglog += f"(let $e{expr_map[expr]} (Implies $e{expr_map[expr.children[0]]} $e{expr_map[expr.children[1]]}))\n"
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_EQUIV):
            egglog += f"(let $e{expr_map[expr]} (Equiv $e{expr_map[expr.children[0]]} $e{expr_map[expr.children[1]]}))\n"
        elif cpt.is_operator(expr, cpt.OperatorKind.GLOBAL):
            expr = cast(cpt.TemporalOperator, expr)
            egglog += f"(let $e{expr_map[expr]} (Global (Interval {expr.interval.lb} {expr.interval.ub}) $e{expr_map[expr.children[0]]}))\n"
        elif cpt.is_operator(expr, cpt.OperatorKind.FUTURE):
            expr = cast(cpt.TemporalOperator, expr)
            egglog += f"(let $e{expr_map[expr]} (Future (Interval {expr.interval.lb} {expr.interval.ub}) $e{expr_map[expr.children[0]]}))\n"
        elif cpt.is_operator(expr, cpt.OperatorKind.UNTIL):
            expr = cast(cpt.TemporalOperator, expr)
            egglog += f"(let $e{expr_map[expr]} (Until (Interval {expr.interval.lb} {expr.interval.ub}) $e{expr_map[expr.children[0]]} $e{expr_map[expr.children[1]]}))\n"
        elif cpt.is_operator(expr, cpt.OperatorKind.RELEASE):
            expr = cast(cpt.TemporalOperator, expr)
            egglog += f"(let $e{expr_map[expr]} (Release (Interval {expr.interval.lb} {expr.interval.ub}) $e{expr_map[expr.children[0]]} $e{expr_map[expr.children[1]]}))\n"

    if not options["greedy_extraction"]:
        egglog += "\n(datatype FormulaSort (Formula i64 MLTL))\n"
        for i, expr in enumerate(exprs):
            egglog += f"(let $f{i} (Formula {i} $e{expr_map[expr]}))\n"

    egglog += "\n"
    egglog += "(run-schedule (saturate mltl-rewrites))\n"
    egglog += "(run-schedule (saturate const-folding))\n"

    if options["greedy_extraction"]:
        egglog += "(run-schedule (saturate analysis))\n"
        for expr in exprs:
            egglog += f"(extract $e{expr_map[expr]})\n"

    end_time = util.get_rusage_time()
    context.stats.eqsat_encoding_time = end_time - start_time

    return egglog

def run_egglog(
    egglog_encoding: str,
    max_time: int,
    max_memory: int,
    context: cpt.Context,
    use_experimental_egglog: bool = False,
    use_context_path: bool = True,
) -> tuple[str, dict, str, float]:
    """Runs egglog on the given egglog encoding file and returns the result as a string and the time taken.
    
    Args:
        `egglog_encoding`: The egglog encoding to run
        `max_time`: The maximum time to allow for egglog in seconds
        `max_memory`: The maximum memory to allow for egglog in MB, use 0 for no maximum
        `context`: The context to use for finding the egglog executable
        `use_experimental_egglog`: Whether to use the experimental egglog executable
        `use_context_path`: Whether to use the egglog executable set in the context, if any

    Returns:
        A tuple containing the egglog output, the status of the egglog run, and the time taken
    """
    egglog_bin = find_egglog(context, use_experimental_egglog, use_context_path)
    if egglog_bin is None:
        log.error("could not find egglog executable, please set the `egglog-path` option")
        return "", {}, "failure", -1.0

    with tempfile.TemporaryDirectory() as temp_dir:
        egglog_encoding_path = pathlib.Path(temp_dir) / "tmp.egg"
        with open(egglog_encoding_path, "w") as f:
            f.write(egglog_encoding)

        command = [egglog_bin, str(egglog_encoding_path), "--to-json"]
        log.debug(2, f"running command '{' '.join(command)}'")

        start_time = util.get_children_rusage_time()
        try:
            proc = subprocess.Popen(
                command,
                preexec_fn=util.set_max_memory_offset(max_memory),
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
        except OSError as e:
            log.internal(f"error running command '{' '.join(command)}': {e}")
            return "", {}, "failure", -1.0

        try:
            (stdout, stderr) = proc.communicate(timeout=max_time)
        except subprocess.TimeoutExpired:
            proc.kill()
            log.warning(f"{egglog_bin} timed out")
            return "", {}, "timeout", -1.0

        end_time = util.get_children_rusage_time()

        if proc.returncode == -6:
            log.error(f"error running egglog (out of memory)\n{stderr.decode()}")
            return "", {}, "memout", -1.0
        elif proc.returncode != 0:
            log.error(f"error running egglog ({proc.returncode})\n{stderr.decode()}")
            return "", {}, "failure", -1.0

        json_output_path = pathlib.Path(temp_dir) / "tmp.json"
        with open(json_output_path, "r") as f:
            json_output = json.loads(f.read())

    return stdout.decode(), json_output, "ok", end_time - start_time

def write_eqsat_encoding(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """Writes the EQSat encoding for the program to the given file.
    
    `options` is a dictionary of options for the writing.
    - `location`: The path to write the EQSat encoding to
    - `formula`: The formula to write the EQSat encoding for. If not provided, all formulas will be written
    - `greedy-extraction`: Whether to enable greedy extraction of the egglog output
    - `rewrites`: The set of rewrites to enable
        - `incomplete`: Enable the incomplete set of rewrites (default)
        - `complete`: Enable the complete set of rewrites

    Returns:
        a ReturnCode.SUCCESS if the encoding was written successfully, ReturnCode.ERROR otherwise
    """
    def write_egglog(formula: cpt.Formula, location: pathlib.Path, output_is_dir: bool) -> command.ReturnCode:
        egglog_encoding = to_egglog([formula.get_expr()], context, options)
        egglog_path = location / f"{formula.symbol}.eqsat.egglog" if output_is_dir else location
        with open(egglog_path, "w") as f:
            f.write(egglog_encoding)
        return command.ReturnCode.SUCCESS

    # Setup the output location
    # If the location is a file, we will overwrite it
    # If the location is a directory and already exists, we will write the encodings to it
    # If we only have one encoding and the location is not a directory, we will write it to the location as a file
    location = pathlib.Path(options["location"])
    output_is_dir = False
    if location.is_file():
        location.unlink()
    elif location.is_dir():
        output_is_dir = True

    if options["formula"] is not None:
        formula = program.get_spec(options["formula"])
        if formula is None:
            log.error(f"formula {options['formula']} not found")
            return command.ReturnCode.ERROR
        elif isinstance(formula, cpt.Contract):
            log.error(f"formula {options['formula']} is a contract")
            return command.ReturnCode.ERROR
        elif cpt.is_past_time_spec(program, formula):
            log.error(f"formula {options['formula']} is past-time; only future-time formulas can be encoded to egglog", formula.loc)
            return command.ReturnCode.ERROR
        return write_egglog(formula, location, output_is_dir)

    cpt.warn_past_time_specs_ignored(program.pt_spec_set, "only future-time formulas are considered in egglog encoding")

    if len(program.ft_spec_set.get_specs()) > 1:
        output_is_dir = True

    if output_is_dir:
        location.mkdir(parents=True, exist_ok=True)

    for formula in program.ft_spec_set.get_specs():
        if isinstance(formula, cpt.Contract):
            log.debug(2, f"found contract{cpt.spec_label(formula)}, skipping", formula.loc)
            continue
        result = write_egglog(formula, location, output_is_dir)
        if result != command.ReturnCode.SUCCESS:
            return result

    return command.ReturnCode.SUCCESS

write_eqsat_encoding_command = command.Command(
    name="write_eqsat_encoding",
    description="Write the EQSat encoding for the program",
    options=[
        {
            "name": "location",
            "description": "The path to write the EQSat encoding to",
            "required": True,
            "type": str,
            "default": None,
            "choices": None,
        },
        {
            "name": "formula",
            "description": "The formula to write the EQSat encoding for. If not provided, all formulas will be written",
            "required": False,
            "type": str,
            "default": None,
            "choices": None,
        },
        {
            "name": "greedy-extraction",
            "description": "Whether to enable greedy extraction of the egglog output",
            "required": False,
            "type": bool,
            "default": False,
            "choices": None,
        },
        {
            "name": "associative",
            "description": "Whether to enable associative rewrites",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "commutative",
            "description": "Whether to enable commutative rewrites",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "multi-arity",
            "description": "Whether to enable multi-arity rewrites",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "const-folding",
            "description": "Whether to enable const folding",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "extended",
            "description": "Whether to enable extended operator rewrites",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "temporal",
            "description": "Whether to enable temporal rewrites",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
    ],
    func=write_eqsat_encoding,
    guards=[command.COMPUTED_ATOMICS],
)
command.CommandRegistry.register(write_eqsat_encoding_command)

def pick_exprs(
    old: list[cpt.Expression], new: list[cpt.Expression], context: cpt.Context
) -> list[cpt.Expression]:
    """Returns either the old or the new expression of each formula, such that their total size is at
    most that of `old`.

    The new expressions can be larger than the old ones, even if none is larger on its own: formulas
    can share subexpressions, and replacing one formula can break that sharing. In that case, replaces
    one formula at a time, and only if that does not make the total larger.
    """
    size = scq.compute_expr_size(old, context)
    new_size = scq.compute_expr_size(new, context)
    if new_size <= size:
        return new

    log.debug(1, f"optimized formulas are larger than the originals ({new_size} > {size}), replacing them one at a time")
    picked = list(old)
    for i, expr in enumerate(new):
        candidate = picked[:i] + [expr] + picked[i + 1 :]
        new_size = scq.compute_expr_size(candidate, context)
        if new_size <= size:
            picked = candidate
            size = new_size
    return picked

def optimize_eqsat(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """Performs equality saturation on the FT formulas of `program`, see `optimize_formulas` for the
    options. Keeps the original formulas where replacing them would make the program larger.
    """
    cpt.warn_past_time_specs_ignored(
        program.pt_spec_set, "only future-time formulas are considered in eqsat"
    )

    formulas: list[cpt.Formula] = []
    for spec in program.ft_spec_set.get_specs():
        if isinstance(spec, cpt.Formula):
            formulas.append(spec)
        else:
            log.warning("found contract, skipping")
    if len(formulas) == 0:
        return command.ReturnCode.SUCCESS

    # Atomics in the optimized formulas resolve to nodes of the FT spec set. This shares atomics
    # across FT formulas but never with the PT spec set, which later passes require.
    ft_atomic_exprs = cpt.get_atomic_exprs(program.ft_spec_set, context)

    # Repairing is necessary since formulas can share nodes, so extracting, replacing, or rejecting
    # the expression of one formula can leave nodes of another with missing parents (which
    # undersizes queues), parents that are no longer in the program, or the delays of a
    # subexpression that was replaced.
    cpt.repair_links(program, context)
    old = [formula.get_expr() for formula in formulas]
    result, new = optimize_formulas(formulas, context, options, ft_atomic_exprs)
    for formula, expr in zip(formulas, pick_exprs(old, new, context)):
        formula.children[0] = expr
    cpt.repair_links(program, context)

    log.debug(2, f"post EQSat:\n{repr(program)}")
    return result

def optimize_formulas(
    formulas: list[cpt.Formula],
    context: cpt.Context,
    options: dict[str, Any],
    atomic_exprs: dict[int, cpt.Expression],
) -> tuple[command.ReturnCode, list[cpt.Expression]]:
    """Performs equality saturation on `formulas`. Fails if equivalence checking is enabled and an optimized formula is not equivalent to the original formula.

    `options` is a dictionary of options for the optimization.
    - `multi-formula`: Whether to optimize all formulas in a single e-graph, for their total size. If it
        runs out of time or memory, or if disabled, optimizes each formula individually.
    - `extraction-method`: The method to use for extraction.
        - `greedy`: Use greedy extraction (default)
        - `ilp`: Use ILP-based extraction using Gurobi (requires gurobipy to be installed)
    - `greedy-start`: Whether to also run greedy extraction if `extraction-method` is `ilp`. Gurobi starts
        from its result, which is also used if Gurobi finds nothing smaller.
    - `const-folding`: Whether to enable const folding
    - `associative`: Whether to enable associative rewrites
    - `commutative`: Whether to enable commutative rewrites
    - `multi-arity`: Whether to enable multi-arity rewrites
    - `temporal`: Whether to enable temporal rewrites
    - `extended`: Whether to enable extended operator rewrites
    - `egglog-max-time`: The maximum time to allow for egglog in seconds
    - `egglog-max-memory`: The maximum memory to allow for egglog in MB, use 0 for no maximum
    - `egglog-bin`: The path to the egglog executable
    - `gurobi-max-time`: The maximum time to allow for Gurobi in seconds if `extraction-method` is `ilp`. On a timeout, the best solution found is used
    - `gurobi-max-memory`: The maximum memory to allow for Gurobi in MB, use 0 for no maximum if `extraction-method` is `ilp`
    - `num-gurobi-threads`: Number of Gurobi solver threads if `extraction-method` is `ilp`, use 0 for Gurobi default
    - `equiv-smt-encoding-filename`: The path to write the SMT encoding for equivalence checking to
    - `check-equiv`: Whether to check equivalence of the optimized formula
    - `smt-encoding`: The SMT encoding to use if `check-equiv` is enabled
    - `smt-max-time`: The maximum time to allow for the SMT solver in seconds if `check-equiv` is enabled
    - `smt-max-memory`: The maximum memory to allow for the SMT solver in MB, use 0 for no maximum if `check-equiv` is enabled
    - `gurobi-model-filename`: The path to write the Gurobi model to (prior to extraction, only supported if `extraction-method` is `ilp`)

    Returns:
        a ReturnCode.SUCCESS if the optimization was successful, ReturnCode.ERROR otherwise, and the
        expression to use for each formula, which is the original one if it was not optimized. Does not
        change `formulas`.
    """
    # After CSE, equal formulas have the same expression, which only needs to be optimized once
    unique: dict[int, int] = {}
    for i, formula in enumerate(formulas):
        unique.setdefault(id(formula.get_expr()), i)

    old = [formula.get_expr() for formula in formulas]
    optimized = list(old)

    if options["check_equiv"]:
        context.stats.eqsat_equiv_result = "none"

    result = command.ReturnCode.SUCCESS
    extraction_method = options["extraction_method"]
    indices = list(unique.values())
    groups = [indices] if options["multi_formula"] else [[i] for i in indices]
    while len(groups) > 0:
        group = groups.pop(0)
        status, new = extract_exprs(
            [old[i] for i in group], context, {**options, "extraction_method": extraction_method}, atomic_exprs
        )
        if status is ExtractionStatus.ERROR:
            return command.ReturnCode.ERROR, optimized
        elif status is ExtractionStatus.FAILED:
            formula = formulas[group[0]]
            log.warning(f"eqsat failed{f' for formula{cpt.spec_label(formula)}' if len(group) == 1 else ''}, skipping", formula.loc)
            continue
        elif new is None and len(group) > 1:
            # Out of time or memory, the formulas may still be small enough on their own
            log.warning("eqsat ran out of time or memory for all formulas together, optimizing them individually")
            groups = [[i] for i in group]
            continue
        elif new is None:
            break

        log.debug(2, f"eqsat result: {repr(new)}")

        for i, expr in zip(group, new):
            if expr is old[i]:
                continue
            if options["check_equiv"]:
                equiv_result = check_equiv(formulas[i], old[i], expr, context, options)
                if equiv_result is None:
                    return command.ReturnCode.ERROR, optimized
                # Report the worst result of all formulas
                context.stats.eqsat_equiv_result = max(
                    context.stats.eqsat_equiv_result, equiv_result, key=EQUIV_RESULTS.index
                )
                if equiv_result == "not-equiv":
                    result = command.ReturnCode.ERROR
                    continue
            optimized = [expr if o is old[i] else e for o, e in zip(old, optimized)]

        # After the first timeout, only use greedy extraction, if at all
        if status is ExtractionStatus.TIMEOUT:
            if extraction_method == "greedy" or not options["greedy_start"]:
                break
            extraction_method = "greedy"

    return result, optimized

class ExtractionStatus(enum.Enum):
    OK = "ok"
    # Out of time or memory. There can still be a result, which may not be optimal.
    TIMEOUT = "timeout"
    # egglog failed, the other formulas can still be optimized
    FAILED = "failed"
    ERROR = "error"

# From best to worst
EQUIV_RESULTS = ["none", "equiv", "unknown", "not-equiv"]

def extract_exprs(
    exprs: list[cpt.Expression],
    context: cpt.Context,
    options: dict[str, Any],
    atomic_exprs: dict[int, cpt.Expression],
) -> tuple[ExtractionStatus, Optional[list[cpt.Expression]]]:
    """Runs equality saturation on all of `exprs` in a single e-graph and returns an equivalent
    expression for each, or None if there is no result. Their total size is at most that of `exprs`.
    With `ilp` extraction, it is minimal if the status is `OK`, and if `greedy-start` is enabled, it is
    at most that of greedy extraction. See `optimize_formulas` for the options.
    """
    if options["extraction_method"] == "greedy":
        return run_extraction(exprs, context, options, atomic_exprs)

    if egraph is None:
        log.error(
            "gurobipy is not installed, please install it and try again or use `greedy` extraction"
        )
        return ExtractionStatus.ERROR, None

    start: Optional[list[cpt.Expression]] = None
    if options["greedy_start"]:
        if find_egglog(context, True, use_context_path=False) is None:
            log.warning("could not find egglog-experimental, running ILP extraction without a greedy start")
        else:
            _, start = run_extraction(
                exprs, context, {**options, "extraction_method": "greedy"}, atomic_exprs, use_context_path=False
            )

    status, new = run_extraction(exprs, context, options, atomic_exprs, start)
    if start is None:
        return status, new

    # Gurobi can time out before it starts, or fail
    if new is None or scq.compute_expr_size(start, context) < scq.compute_expr_size(new, context):
        log.debug(1, "using the result of greedy extraction")
        return ExtractionStatus.TIMEOUT if status is ExtractionStatus.TIMEOUT else ExtractionStatus.OK, start
    return status, new

def run_extraction(
    exprs: list[cpt.Expression],
    context: cpt.Context,
    options: dict[str, Any],
    atomic_exprs: dict[int, cpt.Expression],
    start: Optional[list[cpt.Expression]] = None,
    use_context_path: bool = True,
) -> tuple[ExtractionStatus, Optional[list[cpt.Expression]]]:
    """Runs a single extraction method, see `extract_exprs`. ILP extraction starts from `start`, if
    given. `use_context_path` is whether to use the egglog executable set in `context`."""
    options["greedy_extraction"] = options["extraction_method"] == "greedy"
    egglog_encoding = to_egglog(exprs, context, options)

    egglog_output, json_output, egglog_status, time = run_egglog(
        egglog_encoding,
        options["egglog_max_time"],
        options["egglog_max_memory"],
        context,
        options["greedy_extraction"], # Use experimental egglog if we are using greedy extraction
        use_context_path,
    )
    context.stats.eqsat_solver_time += time
    context.stats.eqsat_solver_status = egglog_status
    if egglog_status in {"timeout", "memout"}:
        return ExtractionStatus.TIMEOUT, None
    elif egglog_status != "ok":
        return ExtractionStatus.FAILED, None

    if "nodes" not in json_output or "class_data" not in json_output:
        log.error(f"error in egglog output (no nodes or no class data)\n{repr(json_output)}")
        return ExtractionStatus.ERROR, None

    # Count the number of enodes and eclasses that are not interval, string, or boolean
    context.stats.eqsat_num_enodes = len(
        [
            n
            for n in json_output["nodes"].values()
            if n["op"]
            in {
                "Bool",
                "Var",
                "Not",
                "And2",
                "And3",
                "And4",
                "Or2",
                "Or3",
                "Or4",
                "Global",
                "Future",
                "Until",
                "Release",
            }
        ]
    )
    context.stats.eqsat_num_eclasses = len(
        [c for c in json_output["class_data"].keys() if c.startswith("MLTL-")]
    )

    if options["greedy_extraction"]:
        new = parse_egglog_output.parse(egglog_output, context, atomic_exprs)
        status = ExtractionStatus.OK
    elif egraph is not None:
        mem_budget = egraph.EncodingMemoutBudget(int(options["gurobi_max_memory"]))
        try:
            egraph_instance = egraph.EGraph.from_json(
                json_output["nodes"],
                atomic_exprs,
                context,
                int(options["gurobi_max_time"]),
                mem_budget,
            )
            new = egraph_instance.extract(
                options["gurobi_max_time"],
                options["gurobi_max_memory"],
                options["num_gurobi_threads"],
                options["extended"],
                options["gurobi_model_filename"],
                memout_budget=mem_budget,
                start=start,
            )
        except TimeoutError:
            context.stats.eqsat_gurobi_solver_status = "encoding_timeout"
            return ExtractionStatus.TIMEOUT, None
        except egraph.EncodingMemoutError:
            signal.alarm(0)
            context.stats.eqsat_gurobi_solver_status = "encoding_memout"
            return ExtractionStatus.TIMEOUT, None

        if egraph_instance.gurobi_status in {"timeout", "memout"}:
            # On a timeout, `new` is the best solution found, if any
            if new is None:
                return ExtractionStatus.TIMEOUT, None
            status = ExtractionStatus.TIMEOUT
        elif egraph_instance.gurobi_status != "ok":
            return ExtractionStatus.ERROR, None
        else:
            status = ExtractionStatus.OK
    else:
        # Should not be possible since check occurs inside extraction function but need it so
        # pylance doesn't complain
        return ExtractionStatus.ERROR, None

    if new is None or len(new) != len(exprs):
        log.error("failed to extract expressions from egglog output")
        return ExtractionStatus.ERROR, None

    return status, pick_exprs(exprs, new, context)

def check_equiv(
    formula: cpt.Formula,
    old: cpt.Expression,
    new: cpt.Expression,
    context: cpt.Context,
    options: dict[str, Any],
) -> Optional[str]:
    """Returns whether `new` is equivalent to `old`, the original expression of `formula`, as one of
    `EQUIV_RESULTS`. Returns None on an error."""
    encoding = sat.SMTEncoding(options["smt_encoding"])
    eqsat_smt_encoding = sat.to_smt_equiv(old, new, context, encoding)
    if eqsat_smt_encoding is None:
        log.error("failed to generate SMT encoding for equivalence", formula.loc)
        return None

    if options["equiv_smt_encoding_filename"] is not None:
        with open(options["equiv_smt_encoding_filename"], "w") as f:
            f.write(eqsat_smt_encoding)

    sat_result = sat.run_smt_solver(
        eqsat_smt_encoding,
        encoding,
        options["smt_max_time"],
        options["smt_max_memory"],
        context,
    )

    if sat_result is sat.SatResult.UNSAT:
        log.debug(2, "equality saturation produced equivalent formula")
        return "equiv"
    elif sat_result is sat.SatResult.SAT:
        log.warning("equality saturation produced non-equivalent formula, defaulting to non-optimized formula")
        log.warning(f"original: {repr(old)}")
        log.warning(f"optimized: {repr(new)}")
        return "not-equiv"
    log.warning("equality saturation could not be validated, still using optimized formula")
    return "unknown"

optimize_eqsat_command = command.Command(
    name="optimize_eqsat",
    description="Optimize the program via EQSat",
    options=[
        {
            "name": "extraction-method",
            "description": "The method to use for extraction",
            "required": False,
            "type": str,
            "default": "greedy",
            "choices": ["greedy", "ilp"],
        },
        {
            "name": "greedy-start",
            "description": "Whether to also run greedy extraction if `extraction-method` is `ilp`, start Gurobi from its result, and use it if Gurobi finds nothing smaller",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "multi-formula",
            "description": "Whether to optimize all formulas together for their total size, instead of each individually",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "associative",
            "description": "Whether to enable associative rewrites",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "commutative",
            "description": "Whether to enable commutative rewrites",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "multi-arity",
            "description": "Whether to enable multi-arity rewrites",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "const-folding",
            "description": "Whether to enable const folding",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "extended",
            "description": "Whether to enable extended operator rewrites",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "temporal",
            "description": "Whether to enable temporal rewrites",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
        {
            "name": "egglog-max-time",
            "description": "The maximum time to allow for egglog in seconds",
            "required": False,
            "type": int,
            "default": 5,
            "choices": None,
        },
        {
            "name": "egglog-max-memory",
            "description": "The maximum memory to allow for egglog in MB, use 0 for no maximum",
            "required": False,
            "type": int,
            "default": 0,
            "choices": None,
        }, 
        {
            "name": "egglog-bin",
            "description": "The path to the egglog executable",
            "required": False,
            "type": str,
            "default": None,
            "choices": None,
        },
        {
            "name": "gurobi-max-time",
            "description": "The maximum time to allow for Gurobi in seconds if `extraction-method` is `ilp`. On a timeout, the best solution found is used",
            "required": False,
            "type": int,
            "default": 10,
            "choices": None,
        },
        {
            "name": "gurobi-max-memory",
            "description": "The maximum memory to allow for Gurobi in MB, use 0 for no maximum if `extraction-method` is `ilp`",
            "required": False,
            "type": int,
            "default": 0,
            "choices": None,
        },
        {
            "name": "num-gurobi-threads",
            "description": "Number of Gurobi solver threads if `extraction-method` is `ilp`, use 0 for Gurobi default",
            "required": False,
            "type": int,
            "default": 0,
            "choices": None,
        },
        {
            "name": "check-equiv",
            "description": "Whether to check equivalence of the optimized formula",
            "required": False,
            "type": bool,
            "default": False,
            "choices": None,
        },
        {
            "name": "equiv-smt-encoding-filename",
            "description": "The path to write the SMT encoding for equivalence checking to",
            "required": False,
            "type": str,
            "default": None,
            "choices": None,
        },
        {
            "name": "smt-encoding",
            "description": "The SMT encoding to use if `check-equiv` is enabled",
            "required": False,
            "type": str,
            "default": sat.SMTEncoding.QUANTIFIED.value,
            "choices": [member.value for member in sat.SMTEncoding],
        },
        {
            "name": "smt-max-time",
            "description": "The maximum time to allow for the SMT solver in seconds",
            "required": False,
            "type": int,
            "default": 5,
            "choices": None
        }, 
        {
            "name": "smt-max-memory",
            "description": "The maximum memory to allow for the SMT solver in MB, use 0 for no maximum",
            "required": False,
            "type": int,
            "default": 0,
            "choices": None
        },
        {
            "name": "gurobi-model-filename",
            "description": "The path to write the Gurobi model to (prior to extraction, only supported if `extraction-method` is `ilp`)",
            "required": False,
            "type": str,
            "default": None,
            "choices": None,
        }
    ],
    func=optimize_eqsat,
    guards=[command.COMPUTED_ATOMICS],
)
command.CommandRegistry.register(optimize_eqsat_command)