import re
import subprocess
import enum
import sys
import pathlib
import shutil
import tempfile
from typing import cast, Any, Optional
from c2po import cpt, log, util, types, command

PREAMBLE = f"""(set-info :source |SMT encoding for satisfiability checking of Mission-time Linear Temporal Logic (MLTL) formulas.
Encoded by C2PO v{log.VERSION}, see https://github.com/R2U2/r2u2/tree/develop/compiler.|)"""

class SatResult(enum.Enum):
    SAT = "sat"
    UNSAT = "unsat"
    UNKNOWN = "unknown"
    TIMEOUT = "timeout"
    MEMOUT = "memout"
    FAILURE = "fail"

def check_sat_result(result: SatResult) -> bool:
    """Checks the result of a SMT solver and returns True if the result is SAT, UNSAT, or UNKNOWN, False otherwise."""
    return result in [SatResult.SAT, SatResult.UNSAT, SatResult.UNKNOWN]

class SMTEncoding(enum.Enum):
    QUANTIFIED = "quantified" # quantifies over time steps
    UNROLLED = "unrolled" # one constant per expression and time step
    BITVECTOR = "bitvector" # one bit-vector per expression with one bit per time step

def find_smt_solver(context: cpt.Context) -> Optional[str]:
    """Returns the path to the SMT solver, or None if there is no usable one.

    If a solver is set in `context` (a path, or a name to look up in the PATH), only that solver is
    considered, Otherwise, the first known solver in the PATH is used."""
    if context.smt_solver_path is not None:
        smt_solver_path = shutil.which(context.smt_solver_path)
        if smt_solver_path is None or not util.check_executable(smt_solver_path):
            log.error(f"SMT solver '{context.smt_solver_path}' not found or not executable")
            return None
        return smt_solver_path

    for solver in ["z3", "cvc5", "yices-smt2", "mathsat", "bitwuzla"]:
        smt_solver_path = shutil.which(solver)
        if smt_solver_path is not None:
            if util.check_executable(smt_solver_path):
                return smt_solver_path
            break
    log.error("could not find SMT solver")
    return None

def run_smt_solver(
    smt_encoding: str,
    encoding: SMTEncoding,
    max_time: int,
    max_memory: int,
    context: cpt.Context,
) -> SatResult:
    """Runs the SMT solver on the given SMT-LIB2 encoding string and returns the result. Uses the
    solver set in `context` if there is one, and records the result and time in `context.stats`."""
    log.debug(2, "running SMT solver.")

    smt_solver_path = find_smt_solver(context)
    if smt_solver_path is None:
        return SatResult.FAILURE

    # TODO: Add options to the command, will have to address list[str] type for command parser
    # command = [smt_solver_path] + [opt.replace('"', '') for opt in smt_options]
    command = [smt_solver_path]
    
    if encoding == SMTEncoding.QUANTIFIED and "cvc5" in smt_solver_path:
        # cvc5 requires the --finite-model-find option for the quantified encoding
        command += ["--finite-model-find", "--fmf-bound"]
    
    with tempfile.TemporaryDirectory() as temp_dir:
        temp_file = f"{temp_dir}/tmp.smt2"
        with open(temp_file, "w") as f:
            f.write(smt_encoding)
        command += [temp_file]

        log.debug(2, f"running '{' '.join(command)}'")

        start_time = util.get_children_rusage_time()

        def record(result: SatResult) -> SatResult:
            """Records a finished solver call in the stats, including ones without an answer."""
            context.stats.smt_solver_time += util.get_children_rusage_time() - start_time
            context.stats.smt_num_calls += 1
            context.stats.smt_solver_result = result.value
            return result

        try:
            proc = subprocess.Popen(
                command,
                preexec_fn=util.set_max_memory_offset(max_memory),
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
        except OSError as e:
            log.internal(f"error running command '{' '.join(command)}': {e}")
            return SatResult.FAILURE

        try:
            (stdout, stderr) = proc.communicate(timeout=max_time)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.communicate() # reap the solver so that its time is counted
            log.warning(f"{smt_solver_path} timed out")
            return record(SatResult.TIMEOUT)
    
    stdout = stdout.decode() if stdout else ""
    stderr = stderr.decode() if stderr else ""

    if proc.returncode != 0:
        # z3 memout: 
        #   stdout=
        #   stderr=(error "out of memory")
        #   returncode=101
        if "z3" in smt_solver_path and "(error \"out of memory\")" in stderr:
            log.warning(f"{smt_solver_path} ran out of memory")
            return record(SatResult.MEMOUT)

        # cvc5 memout: 
        #   stdout(error "std::bad_alloc")
        #   stderr=
        #   returncode=1
        if "cvc5" in smt_solver_path and "std::bad_alloc" in stdout or "std::bad_alloc" in stderr:
            log.warning(f"{smt_solver_path} ran out of memory")
            return record(SatResult.MEMOUT)

        # yices memout:
        #   stdout=
        #   stderr=out of memory
        #   returncode=16
        if "yices" in smt_solver_path and "Out of memory" in stderr:
            log.warning(f"{smt_solver_path} ran out of memory")
            return record(SatResult.MEMOUT)

        # mathsat memout
        #   stdout=
        #   stderr=
        #   returncode=6
        if "mathsat" in smt_solver_path and proc.returncode == -6:
            log.warning(f"{smt_solver_path} ran out of memory")
            return record(SatResult.MEMOUT)

        # bitwuzla memout
        #   stdout=
        #   stderr=terminate called after throwing an instance of 'std::bad_alloc'
        #            what():  std::bad_alloc
        #   returncode=-6
        if "bitwuzla" in smt_solver_path and "std::bad_alloc" in stderr:
            log.warning(f"{smt_solver_path} ran out of memory")
            return record(SatResult.MEMOUT)
        
        log.error(
            f"{smt_solver_path} failed with return code {proc.returncode}",
        )
        log.debug(2, "stdout:" + stdout[:-1])
        log.debug(2, "stderr:" + stderr[:-1])
        return record(SatResult.FAILURE)

    if stdout.find("unsat") > -1:
        log.debug(2, "unsat")
        result = SatResult.UNSAT
    elif stdout.find("sat") > -1:
        log.debug(2, "sat")
        result = SatResult.SAT
    else:
        log.debug(2, "unknown")
        result = SatResult.UNKNOWN

    return record(result)

def smt_symbol(name: str) -> str:
    """Returns `name` as an SMT-LIB symbol, quoting it if it is not a simple symbol (e.g., the
    element `arr[0]` of an expanded signal array)."""
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name):
        return name
    return "|" + name.replace("|", "_").replace("\\", "_") + "|"

def is_lia_supported_type(t: types.Type) -> bool:
    """Returns True if expressions of type `t` can be encoded in the quantified and unrolled encodings: bools and
    integers, including enums (see `smt_signal_value`)."""
    return types.is_bool_type(t) or types.is_integer_type(t)

def smt_int(value: int) -> str:
    """Returns `value` as an SMT-LIB term. SMT-LIB has no negative literals: -5 is written (- 5)."""
    return str(value) if value >= 0 else f"(- {-value})"

def smt_signal_value(fun: str, t: types.Type, context: cpt.Context) -> str:
    """Returns the SMT term for the value at time `k` of a signal declared as the function `fun`.

    An enum signal is declared as an unconstrained Int, so out-of-range values are mapped to the
    enum's first member. Every model then only gives values of the enum's members, and every trace of
    members is still a model, so this is exact without quantifiers."""
    value = f"({fun} k)"
    if not types.is_enum_type(t) or t.symbol not in context.enums:
        return value

    members = [cast(cpt.Constant, m).value for m in context.enums[t.symbol].values()]
    if len(members) == 0:
        return value
    in_range = " ".join(f"(= {value} {smt_int(m)})" for m in sorted(set(members)))
    return f"(ite (or {in_range} false) {value} {smt_int(members[0])})"

def uses_symbolic_intervals(start: cpt.Expression, context: cpt.Context) -> bool:
    """Returns True if `start` has a temporal operator with a symbolic interval. This includes
    intervals with constant bounds in .equiv files, since `parse_equiv` makes every interval symbolic."""
    return any(
        isinstance(expr, cpt.SymbolicTemporalOperator) for expr in cpt.postorder(start, context)
    )

def to_smt_type(t: types.Type) -> str:
    """Convert a C2PO type to an SMT type."""
    if isinstance(t, types.BoolType):
        return "Bool"
    if isinstance(t, (types.IntType, types.EnumType)):
        return "Int"
    if isinstance(t, types.FloatType):
        return "Real"
    return "NoType"

def to_bitvector_smtlib2(start: cpt.Expression, context: cpt.Context) -> Optional[str]:
    """Encodes the given expression into an SMT encoding using the QF_BV logic and returns it. Returns None if the encoding fails."""
    log.debug(
        1, f"encoding MLTL formula in QF_BV logic:\n\t{repr(start)}",
    )

    if len(context.bounds) > 0 or len(context.constraints) > 0:
        log.error("symbolic bounds and constraints are not supported for the bitvector encoding")
        return None

    if len(context.assumptions) > 0:
        log.error("assumptions are not supported for the bitvector encoding")
        return None

    if uses_symbolic_intervals(start, context):
        log.error(
            "symbolic temporal intervals are not supported for the bitvector encoding, use quantified instead "
            "(all intervals in .equiv files are symbolic, even those with constant bounds)",
            start.loc,
        )
        return None

    # The encoding does not implement Release directly, so convert all instances: p R q = !(!p U !q)
    start = cpt.remove_releases(start, context)

    bv_width = start.wpd + 1 # proxy for cplen
    bv_sort = f"(_ BitVec {bv_width})"

    # Need to set this in case bv literals have more than 4300 digits (in decimal) for to_bv
    # 0 means no limit
    sys.set_int_max_str_digits(0) 

    def to_bv(value: int):
        nonlocal bv_width
        return f"(_ bv{min(value, (2**bv_width) - 1)} {bv_width})"

    def ones():
        nonlocal bv_width
        return f"(_ bv{2**bv_width - 1} {bv_width})"

    def zeros():
        nonlocal bv_width
        return f"(_ bv0 {bv_width})"

    smt_commands: list[str] = [PREAMBLE]
    smt_commands.append("(set-logic QF_BV)")

    expr_map: dict[cpt.Expression, str] = {}
    # Structurally equal expressions share one function definition
    keys = cpt.StructuralKeys()
    key_map: dict[int, str] = {}
    cnt = 0

    atomic_map: dict[str, str] = {}
    for signal in context.signals.keys():
        atomic_map[signal] = smt_symbol(f"f_{signal}")
        smt_commands.append(f"(declare-fun {atomic_map[signal]} () {bv_sort})")

    for variable in context.variables.keys():
        atomic_map[variable] = smt_symbol(f"f_{variable}")
        smt_commands.append(f"(declare-fun {atomic_map[variable]} () {bv_sort})")

    # Example with wpd = 4 (bv_width = 5), where p@i is the value of p at time i:
    #
    #                  MSB                 LSB
    #     bit           4    3    2    1    0
    #                +----+----+----+----+----+
    #     p          | p@0| p@1| p@2| p@3| p@4|
    #                +----+----+----+----+----+
    #     p << 2     | p@2| p@3| p@4|  0 |  0 |   bit for time i now holds p@(i+2)
    #                +----+----+----+----+----+
    #                  ^              \______/
    #                  |              past the end of the trace
    #                  asserted bit (time 0, the whole trace)
    #
    # Bit j of an expression's bit-vector is its value on the suffix of length j+1 (bit `bv_width-1`
    # is the whole trace). Shifting left looks ahead; the bits shifted in (zeros) are positions past
    # the end of the suffix. Only the leading bit of the formula is asserted, and every subformula's
    # look-ahead from there stays within `bv_width` = wpd + 1 positions, so those bits never affect
    # the result.
    def shift(term: str, amount: int) -> str:
        """`term` shifted left by `amount`."""
        return f"(bvshl {term} {to_bv(amount)})"

    status = True
    for expr in cpt.postorder(start, context):
        if expr in expr_map:
            continue

        if isinstance(expr, cpt.Atomic):
            expr_map[expr] = expr_map[expr.children[0]]
            continue

        key = keys.key(expr)
        if key in key_map:
            expr_map[expr] = key_map[key]
            continue

        # Signals and variables have a prefix (`f_` or `p_`), so these names cannot clash with them
        expr_id = f"e{cnt}"
        cnt += 1
        expr_map[expr] = expr_id
        key_map[key] = expr_id

        if expr.type != types.BoolType():
            log.error(f"unsupported type '{expr.type}' for expression {expr}")
            status = False
            continue

        fun_signature = "define-fun {0} () " + bv_sort

        if isinstance(expr, cpt.Constant) and expr.value:
            smt_commands.append(f"({fun_signature.format(expr_id)} {ones()})")
        elif isinstance(expr, cpt.Constant) and not expr.value:
            smt_commands.append(f"({fun_signature.format(expr_id)} {zeros()})")
        elif isinstance(expr, (cpt.Signal, cpt.Variable)):
            smt_commands.append(f"({fun_signature.format(expr_id)} {atomic_map[expr.symbol]})")
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_NEGATE):
            smt_commands.append(
                f"({fun_signature.format(expr_id)} (bvnot {expr_map[expr.children[0]]}))"
            )
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_AND):
            op = f"(bvand {expr_map[expr.children[0]]} {expr_map[expr.children[1]]})"
            for child in expr.children[2:]:
                op = f"(bvand {op} {expr_map[child]})"
            smt_commands.append(f"({fun_signature.format(expr_id)} {op})")
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_OR):
            op = f"(bvor {expr_map[expr.children[0]]} {expr_map[expr.children[1]]})"
            for child in expr.children[2:]:
                op = f"(bvor {op} {expr_map[child]})"
            smt_commands.append(f"({fun_signature.format(expr_id)} {op})")
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_XOR):
            op = f"(bvxor {expr_map[expr.children[0]]} {expr_map[expr.children[1]]})"
            for child in expr.children[2:]:
                op = f"(bvxor {op} {expr_map[child]})"
            smt_commands.append(f"({fun_signature.format(expr_id)} {op})")
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_IMPLIES):
            smt_commands.append(
                f"({fun_signature.format(expr_id)} (bvor (bvnot {expr_map[expr.children[0]]}) {expr_map[expr.children[1]]}))"
            )
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_EQUIV):
            smt_commands.append(
                f"({fun_signature.format(expr_id)} (bvxnor {expr_map[expr.children[0]]} {expr_map[expr.children[1]]}))"
            )
        elif cpt.is_operator(expr, cpt.OperatorKind.GLOBAL) or cpt.is_operator(expr, cpt.OperatorKind.FUTURE):
            # As in SABRE: shift by lb, combine intervals of length 1, 2, 4, ... up to the largest
            # power of two j <= n = ub-lb+1, then combine once more with a shift by the leftover n-j
            # (<= j), so the two intervals of length j cover [0, n-1] exactly.
            expr = cast(cpt.TemporalOperator, expr)
            child = expr.children[0]
            lb = expr.interval.lb
            n = expr.interval.ub - lb + 1
            op = "bvand" if cpt.is_operator(expr, cpt.OperatorKind.GLOBAL) else "bvor"
            step = 0

            def define(term: str) -> str:
                nonlocal step
                name = f"{expr_id}_{step}"
                step += 1
                smt_commands.append(f"({fun_signature.format(name)} {term})")
                return name

            cur = expr_map[child]
            if lb > 0:
                cur = define(shift(cur, lb))

            j = 1
            while j <= n // 2:
                cur = define(f"({op} {cur} {shift(cur, j)})")
                j *= 2

            if n - j > 0:
                cur = define(f"({op} {cur} {shift(cur, n - j)})")

            smt_commands.append(f"({fun_signature.format(expr_id)} {cur})")
        elif cpt.is_operator(expr, cpt.OperatorKind.UNTIL):
            # Same intervals as G/F. `lhs_acc` is lhs on the whole current interval, `until` is lhs U rhs
            # within it.
            expr = cast(cpt.TemporalOperator, expr)
            lhs = expr.children[0]
            rhs = expr.children[1]
            lb = expr.interval.lb
            n = expr.interval.ub - lb + 1
            step = 0

            def define(term: str) -> str:
                nonlocal step
                name = f"{expr_id}_{step}"
                step += 1
                smt_commands.append(f"({fun_signature.format(name)} {term})")
                return name

            lhs_acc = expr_map[lhs]
            until = expr_map[rhs]
            if lb > 0:
                lhs_acc = define(shift(lhs_acc, lb))
                until = define(shift(until, lb))

            j = 1
            while j <= n // 2:
                until, lhs_acc = (
                    define(f"(bvor {until} (bvand {lhs_acc} {shift(until, j)}))"),
                    define(f"(bvand {lhs_acc} {shift(lhs_acc, j)})"),
                )
                j *= 2

            if n - j > 0:
                until = define(f"(bvor {until} (bvand {lhs_acc} {shift(until, n - j)}))")

            smt_commands.append(f"({fun_signature.format(expr_id)} {until})")
        else:
            log.error(f"unsupported expression {expr}")
            status = False
            continue

    if not status:
        return None

    # The formula holds on the whole trace (the leading bit)
    smt_commands.append(f"(assert (= ((_ extract {start.wpd} {start.wpd}) {expr_map[start]}) (_ bv1 1)))")

    smt_commands.append("(check-sat)")

    smt = "\n".join(smt_commands)

    return smt

def to_unrolled_smtlib2(start: cpt.Expression, context: cpt.Context) -> Optional[str]:
    """Returns a string representing an SMT-LIB2 encoding of the MLTL sat problem using the QF_UF logic.

    This is the "fast" Boolean translation of Hariharan et al., "Maximum Satisfiability of
    Mission-Time Linear Temporal Logic" (FORMATS 2023): each subformula has one Bool per time it is
    needed at, defined by the Bools of its children. Integer expressions are encoded the same way with
    Ints, in which case the logic is QF_LIA (or QF_NIA) instead, since QF_UF has no integers."""
    log.debug(
        1, f"encoding MLTL formula in QF_UF logic:\n\t{repr(start)}"
    )

    if len(context.bounds) > 0 or len(context.constraints) > 0:
        log.error("symbolic bounds and constraints are not supported for the unrolled encoding")
        return None

    if len(context.assumptions) > 0:
        log.error("assumptions are not supported for the unrolled encoding")
        return None

    if uses_symbolic_intervals(start, context):
        log.error(
            "symbolic temporal intervals are not supported for the unrolled encoding, use quantified instead "
            "(all intervals in .equiv files are symbolic, even those with constant bounds)",
            start.loc,
        )
        return None

    # The encoding does not implement Release directly, so convert all instances: p R q = !(!p U !q)
    start = cpt.remove_releases(start, context)

    is_integer: bool = False
    is_nonlinear: bool = False
    smt_commands: list[str] = [PREAMBLE]
    smt_commands.append("(set-logic QF_UF)")

    expr_map: dict[cpt.Expression, str] = {}
    # Structurally equal expressions share one set of constants
    keys = cpt.StructuralKeys()
    key_map: dict[int, str] = {}
    cnt = 0

    atomic_map: dict[str, str] = {}
    for signal in context.signals.keys():
        atomic_map[signal] = f"f_{signal}"

    for variable in context.variables.keys():
        atomic_map[variable] = f"p_{variable}"

    # Distinct expressions, children before parents
    exprs: list[cpt.Expression] = []
    for expr in cpt.postorder(start, context):
        if not is_lia_supported_type(expr.type):
            # Stop here: the parents of `expr` would refer to an encoding that does not exist
            log.error(f"unsupported type '{expr.type}' for expression {expr}")
            return None

        if expr in expr_map:
            continue

        if isinstance(expr, cpt.Atomic):
            expr_map[expr] = expr_map[expr.children[0]]
            continue

        key = keys.key(expr)
        if key in key_map:
            expr_map[expr] = key_map[key]
            continue

        if isinstance(expr, (cpt.Signal, cpt.Variable)):
            expr_id = atomic_map[expr.symbol]
        else:
            # Signals and variables start with `f_` and `p_`, so these names cannot clash with them
            expr_id = f"e{cnt}"
            cnt += 1
        expr_map[expr] = expr_id
        key_map[key] = expr_id
        exprs.append(expr)

    # Compute the times at which each expression is needed, parents before children. 
    # The formula is needed at time 0, and an expression needed at time k needs
    #
    #     G[lb,ub] p, F[lb,ub] p:    p at [k+lb, k+ub]
    #     p U[lb,ub] q:              p at [k+lb, k+ub-1], q at [k+lb, k+ub]
    #     all other operators:       each child at k
    #
    # This is a set and not an interval since a shared expression can be needed at times far apart.
    times: dict[str, set[int]] = {expr_map[expr]: set() for expr in exprs}
    times[expr_map[start]].add(0)
    for expr in reversed(exprs):
        expr_times = times[expr_map[expr]]
        for i, child in enumerate(expr.children):
            if not isinstance(expr, cpt.TemporalOperator):
                times[expr_map[child]].update(expr_times)
                continue

            lb = expr.interval.lb
            ub = expr.interval.ub
            if cpt.is_operator(expr, cpt.OperatorKind.UNTIL) and i == 0:
                ub -= 1
            for k in expr_times:
                times[expr_map[child]].update(range(k + lb, k + ub + 1))

    def at(expr: cpt.Expression, k: int) -> str:
        """The constant for the value of `expr` at time `k`."""
        return smt_symbol(f"{expr_map[expr]}_{k}")

    status = True
    for expr in exprs:
        if not types.is_bool_type(expr.type):
            is_integer = True

        for k in sorted(times[expr_map[expr]]):
            smt_commands.append(f"(declare-fun {at(expr, k)} () {to_smt_type(expr.type)})")

            if (
                isinstance(expr, (cpt.Signal, cpt.Variable))
                and types.is_enum_type(expr.type)
                and len(context.enums.get(expr.type.symbol, {})) > 0
            ):
                # Only allow the values of the enum's members
                members = [cast(cpt.Constant, m).value for m in context.enums[expr.type.symbol].values()]
                in_range = " ".join(f"(= {at(expr, k)} {smt_int(m)})" for m in sorted(set(members)))
                smt_commands.append(f"(assert (or {in_range} false))")
            elif isinstance(expr, (cpt.Signal, cpt.Variable)):
                continue
            elif isinstance(expr, cpt.Constant) and types.is_bool_type(expr.type) and expr.value:
                smt_commands.append(f"(assert {at(expr, k)})")
            elif isinstance(expr, cpt.Constant) and types.is_bool_type(expr.type) and not expr.value:
                smt_commands.append(f"(assert (not {at(expr, k)}))")
            elif isinstance(expr, cpt.Constant):
                smt_commands.append(f"(assert (= {at(expr, k)} {smt_int(expr.value)}))")
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_ADD):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (+ {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_SUBTRACT):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (- {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_MULTIPLY):
                is_nonlinear = True
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (* {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_DIVIDE):
                is_nonlinear = True
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (div {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_MODULO):
                is_nonlinear = True
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (mod {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_NEGATE):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (- {at(expr.children[0], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.EQUAL):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (= {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.NOT_EQUAL):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (not (= {at(expr.children[0], k)} {at(expr.children[1], k)}))))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.GREATER_THAN):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (> {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.GREATER_THAN_OR_EQUAL):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (>= {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.LESS_THAN):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (< {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.LESS_THAN_OR_EQUAL):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (<= {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_NEGATE):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (not {at(expr.children[0], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_AND):
                operands = " ".join([at(child, k) for child in expr.children])
                smt_commands.append(f"(assert (= {at(expr, k)} (and {operands})))")
            elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_OR):
                operands = " ".join([at(child, k) for child in expr.children])
                smt_commands.append(f"(assert (= {at(expr, k)} (or {operands})))")
            elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_XOR):
                operands = " ".join([at(child, k) for child in expr.children])
                smt_commands.append(f"(assert (= {at(expr, k)} (xor {operands})))")
            elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_IMPLIES):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (=> {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_EQUIV):
                smt_commands.append(
                    f"(assert (= {at(expr, k)} (= {at(expr.children[0], k)} {at(expr.children[1], k)})))"
                )
            elif cpt.is_operator(expr, cpt.OperatorKind.GLOBAL):
                expr = cast(cpt.TemporalOperator, expr)
                lb = expr.interval.lb
                ub = expr.interval.ub
                conds = [at(expr.children[0], k + i) for i in range(lb, ub + 1)]
                smt_commands.append(f"(assert (= {at(expr, k)} (and {' '.join(conds)} true)))")
            elif cpt.is_operator(expr, cpt.OperatorKind.FUTURE):
                expr = cast(cpt.TemporalOperator, expr)
                lb = expr.interval.lb
                ub = expr.interval.ub
                conds = [at(expr.children[0], k + i) for i in range(lb, ub + 1)]
                smt_commands.append(f"(assert (= {at(expr, k)} (or {' '.join(conds)} false)))")
            elif cpt.is_operator(expr, cpt.OperatorKind.UNTIL):
                expr = cast(cpt.TemporalOperator, expr)
                lhs = expr.children[0]
                rhs = expr.children[1]
                lb = expr.interval.lb
                ub = expr.interval.ub

                unroll = at(rhs, k + ub)
                for i in reversed(range(lb, ub)):
                    unroll = f"(or {at(rhs, k + i)} (and {at(lhs, k + i)} {unroll}))"

                smt_commands.append(f"(assert (= {at(expr, k)} {unroll}))")
            else:
                log.error(f"unsupported expression {expr}")
                status = False
                break

    if not status:
        return None

    # The formula holds at time 0
    smt_commands.append(f"(assert {at(start, 0)})")

    smt_commands.append("(check-sat)")

    if is_nonlinear:
        log.warning("nonlinear arithmetic detected, setting logic to QF_NIA")
        smt_commands[1] = "(set-logic QF_NIA)"
    elif is_integer:
        smt_commands[1] = "(set-logic QF_LIA)"

    smt = "\n".join(smt_commands)

    return smt

def to_quantified_smtlib2(
    start: cpt.Expression,
    context: cpt.Context,
) -> Optional[str]:
    """Encodes the given expression into an SMT encoding using the UFLIA logic and returns it. Returns None if the encoding fails.

    The constraints and assumptions in `context` are asserted alongside `start`. Assumptions are MLTL
    formulas that hold at time 0."""
    log.debug(2, f"bounds: {context.bounds}")
    log.debug(2, f"constraints: {context.constraints}")
    log.debug(2, f"assumptions: {context.assumptions}")
    is_nonlinear: bool = False
    status: bool = True

    def smt_min_expr(expr1: str, expr2: str) -> str:
        return f"(ite (<= {expr1} {expr2}) {expr1} {expr2})"

    def smt_max_expr(expr1: str, expr2: str) -> str:
        return f"(ite (>= {expr1} {expr2}) {expr1} {expr2})"

    def interval_constraint_to_smt(constraint: cpt.Expression, cache: dict[cpt.Expression, str]) -> str:
        nonlocal is_nonlinear
        nonlocal status

        for expr in cpt.postorder(constraint, context):
            if expr in cache:
                continue
            if isinstance(expr, cpt.SymbolicIntervalVariable):
                cache[expr] = expr.symbol
            elif isinstance(expr, cpt.MissionTime):
                cache[expr] = "M"
            elif isinstance(expr, cpt.Constant):
                cache[expr] = smt_int(expr.value)
            elif cpt.is_operator(expr, cpt.OperatorKind.EQUAL):
                cache[expr] = f"(= {cache[expr.children[0]]} {cache[expr.children[1]]})"
            elif cpt.is_operator(expr, cpt.OperatorKind.NOT_EQUAL):
                cache[expr] = f"(not (= {cache[expr.children[0]]} {cache[expr.children[1]]}))"
            elif cpt.is_operator(expr, cpt.OperatorKind.GREATER_THAN):
                cache[expr] = f"(> {cache[expr.children[0]]} {cache[expr.children[1]]})"
            elif cpt.is_operator(expr, cpt.OperatorKind.GREATER_THAN_OR_EQUAL):
                cache[expr] = f"(>= {cache[expr.children[0]]} {cache[expr.children[1]]})"
            elif cpt.is_operator(expr, cpt.OperatorKind.LESS_THAN):
                cache[expr] = f"(< {cache[expr.children[0]]} {cache[expr.children[1]]})"
            elif cpt.is_operator(expr, cpt.OperatorKind.LESS_THAN_OR_EQUAL):
                cache[expr] = f"(<= {cache[expr.children[0]]} {cache[expr.children[1]]})"
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_ADD):
                cache[expr] = f"(+ {cache[expr.children[0]]} {cache[expr.children[1]]})"
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_SUBTRACT):
                cache[expr] = f"(- {cache[expr.children[0]]} {cache[expr.children[1]]})"
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_MULTIPLY):
                is_nonlinear = True
                cache[expr] = f"(* {cache[expr.children[0]]} {cache[expr.children[1]]})"
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_DIVIDE):
                is_nonlinear = True
                cache[expr] = f"(/ {cache[expr.children[0]]} {cache[expr.children[1]]})"
            elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_MODULO):
                is_nonlinear = True
                cache[expr] = f"(mod {cache[expr.children[0]]} {cache[expr.children[1]]})"
            elif cpt.is_operator(expr, cpt.OperatorKind.MIN):
                cache[expr] = smt_min_expr(cache[expr.children[0]], cache[expr.children[1]])
            elif cpt.is_operator(expr, cpt.OperatorKind.MAX):
                cache[expr] = smt_max_expr(cache[expr.children[0]], cache[expr.children[1]])
            else:
                log.error(f"unsupported constraint expression {expr} {type(expr)}")
                status = False
                return ""

        return cache[constraint]

    # cplen covers every look-ahead from position 0, so no position past the end of the trace is ever
    # read. The mission time M is an ordinary symbolic bound: the trace may extend past M.
    def expr_to_smt(
        expr: cpt.Expression,
        cnt: int,
        expr_map: dict[cpt.Expression, str],
        key_map: dict[int, str],
        constr_cache: dict[cpt.Expression, str],
    ) -> str:
        """Converts an expression to an SMT-LIB2 encoding using the given expression map, structural
        key map (structurally equal expressions share one function definition, see
        `cpt.StructuralKeys`), and constraint cache. Returns "" if no definition is needed."""
        nonlocal is_nonlinear
        nonlocal status

        if not is_lia_supported_type(expr.type):
            log.error(f"unsupported type '{expr.type}' ({expr})")
            status = False
            return ""

        # An atomic has the same value as the expression it wraps
        if isinstance(expr, cpt.Atomic):
            expr_map[expr] = expr_map[expr.children[0]]
            return ""

        key = keys.key(expr)
        if key in key_map:
            expr_map[expr] = key_map[key]
            return ""

        # Signals and variables have a prefix (`f_` or `p_`), so these names cannot clash with them
        expr_id = f"e{cnt}"
        expr_map[expr] = expr_id
        key_map[key] = expr_id

        fun_signature = (
            f"define-fun {expr_id} ((k Int) (len Int)) {to_smt_type(expr.type)}"
        )

        if isinstance(expr, cpt.Constant) and types.is_bool_type(expr.type) and expr.value:
            return f"({fun_signature} true)"
        elif isinstance(expr, cpt.Constant) and types.is_bool_type(expr.type) and not expr.value:
            return f"({fun_signature} false)"
        elif isinstance(expr, cpt.Constant):
            return f"({fun_signature} {smt_int(expr.value)})"
        elif isinstance(expr, (cpt.Signal, cpt.Variable)) and types.is_bool_type(expr.type):
            body = f"({atomic_map[expr.symbol]} k)"
            return f"({fun_signature} {body})"
        elif isinstance(expr, (cpt.Signal, cpt.Variable)):
            return f"({fun_signature} {smt_signal_value(atomic_map[expr.symbol], expr.type, context)})"
        elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_ADD):
            return f"({fun_signature} (+ ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len)))"
        elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_SUBTRACT):
            return f"({fun_signature} (- ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len)))"
        elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_MULTIPLY):
            is_nonlinear = True
            return f"({fun_signature} (* ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len)))"
        elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_DIVIDE):
            is_nonlinear = True
            return f"({fun_signature} (div ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len)))"
        elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_MODULO):
            is_nonlinear = True
            return f"({fun_signature} (mod ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len)))"
        elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_NEGATE):
            return f"({fun_signature} (- ({expr_map[expr.children[0]]} k len)))"
        elif cpt.is_operator(expr, cpt.OperatorKind.EQUAL):
            body = f"(= ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len))"
            return f"({fun_signature} {body})"
        elif cpt.is_operator(expr, cpt.OperatorKind.NOT_EQUAL):
            body = f"(not (= ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len)))"
            return f"({fun_signature} {body})"
        elif cpt.is_operator(expr, cpt.OperatorKind.GREATER_THAN):
            body = f"(> ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len))"
            return f"({fun_signature} {body})"
        elif cpt.is_operator(expr, cpt.OperatorKind.GREATER_THAN_OR_EQUAL):
            body = f"(>= ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len))"
            return f"({fun_signature} {body})"
        elif cpt.is_operator(expr, cpt.OperatorKind.LESS_THAN):
            body = f"(< ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len))"
            return f"({fun_signature} {body})"
        elif cpt.is_operator(expr, cpt.OperatorKind.LESS_THAN_OR_EQUAL):
            body = f"(<= ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len))"
            return f"({fun_signature} {body})"
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_NEGATE):
            return f"({fun_signature} (not ({expr_map[expr.children[0]]} k len)))"
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_AND):
            operands = " ".join([f"({expr_map[child]} k len)" for child in expr.children])
            return f"({fun_signature} (and {operands}))"
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_OR):
            operands = " ".join([f"({expr_map[child]} k len)" for child in expr.children])
            return f"({fun_signature} (or {operands}))"
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_XOR):
            operands = " ".join([f"({expr_map[child]} k len)" for child in expr.children])
            return f"({fun_signature} (xor {operands}))"
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_IMPLIES):
            return f"({fun_signature} (=> ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len)))"
        elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_EQUIV):
            return f"({fun_signature} (= ({expr_map[expr.children[0]]} k len) ({expr_map[expr.children[1]]} k len)))"
        elif cpt.is_operator(expr, cpt.OperatorKind.GLOBAL):
            # pi,k |= G[lb,ub] p iff for all i such that lb+k <= i <= ub+k it holds that pi,i |= p
            result = ""
            if isinstance(expr, cpt.SymbolicTemporalOperator):
                # If symbolic constraints are used we need to assert that the lower bound is less than or equal to the upper bound
                expr = cast(cpt.SymbolicTemporalOperator, expr)
                lb = interval_constraint_to_smt(expr.interval.lb, constr_cache)
                ub = interval_constraint_to_smt(expr.interval.ub, constr_cache)

                # Special case for G[0,0] phi and G[1,1] phi -- no need for quantifier
                # This is necessary for performance reasons, many FRET formulas timeout without this optimization
                if lb == "0" and ub == "0":
                    body = f"({expr_map[expr.children[0]]} k len)"
                    return f"({fun_signature} {body})"
                elif lb == "1" and ub == "1":
                    body = f"({expr_map[expr.children[0]]} (+ 1 k) len)"
                    return f"({fun_signature} {body})"

                result = f"(assert (<= {lb} {ub}))\n"
            else: 
                expr = cast(cpt.TemporalOperator, expr)
                lb = expr.interval.lb
                ub = expr.interval.ub

                if lb == 0 and ub == 0:
                    body = f"({expr_map[expr.children[0]]} k len)"
                    return f"({fun_signature} {body})"
                elif lb == 1 and ub == 1:
                    body = f"({expr_map[expr.children[0]]} (+ 1 k) len)"
                    return f"({fun_signature} {body})"

            body = f"(forall ((i Int)) (=> (and (<= (+ {lb} k) i) (<= i (+ {ub} k))) ({expr_map[expr.children[0]]} i len)))"
            return result + f"({fun_signature} {body})"
        elif cpt.is_operator(expr, cpt.OperatorKind.FUTURE):
            # pi,k |= F[lb,ub] p iff there exists i such that lb+k <= i <= ub+k and pi,i |= p
            result = ""
            if isinstance(expr, cpt.SymbolicTemporalOperator):
                expr = cast(cpt.SymbolicTemporalOperator, expr)
                lb = interval_constraint_to_smt(expr.interval.lb, constr_cache)
                ub = interval_constraint_to_smt(expr.interval.ub, constr_cache)

                # Special case for F[0,0] phi and F[1,1] phi -- no need for quantifier
                # This is necessary for performance reasons, many FRET formulas timeout without this optimization
                if lb == "0" and ub == "0":
                    body = f"({expr_map[expr.children[0]]} k len)"
                    return f"({fun_signature} {body})"
                elif lb == "1" and ub == "1":
                    body = f"({expr_map[expr.children[0]]} (+ 1 k) len)"
                    return f"({fun_signature} {body})"

                result = f"(assert (<= {lb} {ub}))\n"
            else: 
                expr = cast(cpt.TemporalOperator, expr)
                lb = expr.interval.lb
                ub = expr.interval.ub

                if lb == 0 and ub == 0:
                    body = f"({expr_map[expr.children[0]]} k len)"
                    return f"({fun_signature} {body})"
                elif lb == 1 and ub == 1:
                    body = f"({expr_map[expr.children[0]]} (+ 1 k) len)"
                    return f"({fun_signature} {body})"

            body = f"(exists ((i Int)) (and (<= (+ {lb} k) i) (<= i (+ {ub} k)) ({expr_map[expr.children[0]]} i len)))"
            return result + f"({fun_signature} {body})"
        elif cpt.is_operator(expr, cpt.OperatorKind.UNTIL):
            # pi,k |= p U[lb,ub] q iff there exists i such that lb+k <= i <= ub+k and 
            #   pi,i |= q and for all j such that lb+k <= j < i it holds that pi,j |= p
            result = ""
            if isinstance(expr, cpt.SymbolicTemporalOperator):
                expr = cast(cpt.SymbolicTemporalOperator, expr)
                lb = interval_constraint_to_smt(expr.interval.lb, constr_cache)
                ub = interval_constraint_to_smt(expr.interval.ub, constr_cache)
                result = f"(assert (<= {lb} {ub}))\n"
            else: 
                expr = cast(cpt.TemporalOperator, expr)
                lb = expr.interval.lb
                ub = expr.interval.ub

            body = f"(exists ((i Int)) (and (<= (+ {lb} k) i) (<= i (+ {ub} k)) ({expr_map[expr.children[1]]} i len) (forall ((j Int)) (=> (and (<= (+ {lb} k) j) (< j i)) ({expr_map[expr.children[0]]} j len)))))"
            return result + f"({fun_signature} {body})"
        elif cpt.is_operator(expr, cpt.OperatorKind.RELEASE):
            # pi,k |= p R[lb,ub] q iff for all i such that lb+k <= i <= ub+k it holds that
            #   pi,i |= q or there exists j such that lb+k <= j < i it holds that pi,j |= p
            result = ""
            if isinstance(expr, cpt.SymbolicTemporalOperator):
                expr = cast(cpt.SymbolicTemporalOperator, expr)
                lb = interval_constraint_to_smt(expr.interval.lb, constr_cache)
                ub = interval_constraint_to_smt(expr.interval.ub, constr_cache)
                result = f"(assert (<= {lb} {ub}))\n"
            else: 
                expr = cast(cpt.TemporalOperator, expr)
                lb = expr.interval.lb
                ub = expr.interval.ub

            body = f"(forall ((i Int)) (=> (and (<= (+ {lb} k) i) (<= i (+ {ub} k))) (or ({expr_map[expr.children[1]]} i len) (exists ((j Int)) (and (<= (+ {lb} k) j) (< j i) ({expr_map[expr.children[0]]} j len))))))"
            return result + f"({fun_signature} {body})"
        else:
            log.error(f"unsupported expression {expr}")
            status = False
            return ""

    def expr_to_cplen(
        expr_: cpt.Expression,
        constr_cache: dict[cpt.Expression, str],
        cplen_cache: dict[cpt.Expression, str],
    ) -> str:
        """cplen(phi) is the computation length of phi:

        - cplen(p) = 1
        - cplen(! phi) = cplen(phi)
        - cplen(phi and psi) = max(cplen(phi), cplen(psi))
        - cplen(F[lb,ub] phi) = cplen(phi) + ub
        - cplen(phi U[lb,ub] psi) = max(cplen(phi) - 1, cplen(psi)) + ub
        """
        nonlocal status

        for expr in cpt.postorder(expr_, context):
            if expr in cplen_cache:
                continue

            if isinstance(expr, cpt.Atomic):
                cplen = cplen_cache[expr.children[0]]
            elif isinstance(expr, cpt.Constant):
                cplen = "1"
            elif isinstance(expr, (cpt.Signal, cpt.Variable)):
                cplen = "1"
            elif cpt.is_arithmetic_operator(expr):
                cplen = "1"
            elif cpt.is_relational_operator(expr):
                cplen = "1"
            elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_NEGATE):
                cplen = cplen_cache[expr.children[0]]
            elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_AND) or cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_OR) or cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_XOR):
                # AND/OR/XOR may have any number of operands (e.g., the conjunction of all specs in check_sat)
                cplen = cplen_cache[expr.children[0]]
                for child in expr.children[1:]:
                    cplen = smt_max_expr(cplen, cplen_cache[child])
            elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_IMPLIES):
                cplen = smt_max_expr(cplen_cache[expr.children[0]], cplen_cache[expr.children[1]])
            elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_EQUIV):
                cplen = smt_max_expr(cplen_cache[expr.children[0]], cplen_cache[expr.children[1]])
            elif cpt.is_operator(expr, cpt.OperatorKind.GLOBAL):
                if isinstance(expr, cpt.SymbolicTemporalOperator):
                    expr = cast(cpt.SymbolicTemporalOperator, expr)
                    ub = interval_constraint_to_smt(expr.interval.ub, constr_cache)
                else: 
                    expr = cast(cpt.TemporalOperator, expr)
                    ub = expr.interval.ub
                cplen = f"(+ {cplen_cache[expr.children[0]]} {ub})"
            elif cpt.is_operator(expr, cpt.OperatorKind.FUTURE):
                if isinstance(expr, cpt.SymbolicTemporalOperator):
                    expr = cast(cpt.SymbolicTemporalOperator, expr)
                    ub = interval_constraint_to_smt(expr.interval.ub, constr_cache)
                else: 
                    expr = cast(cpt.TemporalOperator, expr)
                    ub = expr.interval.ub
                cplen = f'(+ {cplen_cache[expr.children[0]]} {ub})'
            elif cpt.is_operator(expr, cpt.OperatorKind.UNTIL):
                if isinstance(expr, cpt.SymbolicTemporalOperator):
                    expr = cast(cpt.SymbolicTemporalOperator, expr)
                    ub = interval_constraint_to_smt(expr.interval.ub, constr_cache)
                else: 
                    expr = cast(cpt.TemporalOperator, expr)
                    ub = expr.interval.ub
                cplen = f"(+ (ite (> (- {cplen_cache[expr.children[0]]} 1) {cplen_cache[expr.children[1]]}) {cplen_cache[expr.children[0]]} {cplen_cache[expr.children[1]]}) {ub})"
            elif cpt.is_operator(expr, cpt.OperatorKind.RELEASE):
                if isinstance(expr, cpt.SymbolicTemporalOperator):
                    expr = cast(cpt.SymbolicTemporalOperator, expr)
                    ub = interval_constraint_to_smt(expr.interval.ub, constr_cache)
                else: 
                    expr = cast(cpt.TemporalOperator, expr)
                    ub = expr.interval.ub
                cplen = f"(+ (ite (> (- {cplen_cache[expr.children[0]]} 1) {cplen_cache[expr.children[1]]}) {cplen_cache[expr.children[0]]} {cplen_cache[expr.children[1]]}) {ub})"
            else:
                log.error(f"unsupported expression {expr}")   
                status = False
                return ""

            cplen_cache[expr] = cplen

        return cplen_cache[expr_]

    smt_commands: list[str] = [PREAMBLE]

    smt_commands.append("(set-logic UFLIA)")
    smt_commands.append("(declare-fun M () Int)")
    smt_commands.append("(assert (>= M 0))")

    # Declare symbolic interval variables and constraints on them
    for bound in context.bounds:
        smt_commands.append(f"(declare-fun {bound.symbol} () Int)")
        smt_commands.append(f"(assert (>= {bound.symbol} 0))")

    constr_cache: dict[cpt.Expression, str] = {}
    for constraint in context.constraints:
        smt_commands.append(f"(assert {interval_constraint_to_smt(constraint, constr_cache)})")

    # Only declare signals and variables of supported types: formulas that use the others are
    # rejected when encoding the use (previously any such signal rejected every formula, and the
    # empty encoding was reported as 'unknown')
    atomic_map: dict[str, str] = {}
    for signal, typ in context.signals.items():
        if not is_lia_supported_type(typ):
            continue
        atomic_map[signal] = smt_symbol(f"f_{signal}")
        smt_commands.append(f"(declare-fun {atomic_map[signal]} (Int) {to_smt_type(typ)})")

    for variable, typ in context.variables.items():
        if not is_lia_supported_type(typ):
            continue
        atomic_map[variable] = smt_symbol(f"p_{variable}")
        smt_commands.append(f"(declare-fun {atomic_map[variable]} (Int) {to_smt_type(typ)})")

    expr_map: dict[cpt.Expression, str] = {}
    keys = cpt.StructuralKeys()
    key_map: dict[int, str] = {}
    cnt = 0

    # Build SMT expressions for all assumptions and `start`
    roots = [*context.assumptions, start]
    for root in roots:
        for expr in cpt.postorder(root, context):
            smt_expr = expr_to_smt(expr, cnt, expr_map, key_map, constr_cache)
            if not status:
                # Stop here: the parents of `expr` would refer to an encoding that does not exist
                return None
            if smt_expr == "":
                continue
            smt_commands.append(smt_expr)
            cnt += 1

    # The trace must be long enough for the assumptions as well as for `start`
    cplen_cache: dict[cpt.Expression, str] = {}
    cplen = expr_to_cplen(start, constr_cache, cplen_cache)
    for assumption in context.assumptions:
        assumption_cplen = expr_to_cplen(assumption, constr_cache, cplen_cache)
        if assumption_cplen != cplen:
            cplen = smt_max_expr(cplen, assumption_cplen)
    smt_commands.append(f"(define-fun cplen () Int {cplen})")

    # Assert all assumptions and `start`
    for root in roots:
        smt_commands.append(f"(assert ({expr_map[root]} 0 cplen))")

    if not status:
        return None

    smt_commands.append("(check-sat)")

    if is_nonlinear:
        log.warning("nonlinear arithmetic detected, setting logic to UFNIA")
        smt_commands[1] = "(set-logic UFNIA)"

    smt = "\n".join(smt_commands)

    return smt

def to_smt(
    expr: cpt.Expression,
    context: cpt.Context,
    encoding: SMTEncoding,
) -> Optional[str]:
    """Encodes the given expression into an SMT encoding and returns it. Returns None if the encoding fails."""
    log.debug(2, f"encoding expression:\n\t{repr(expr)}")

    start = util.get_rusage_time()
    if encoding == SMTEncoding.QUANTIFIED:
        smt = to_quantified_smtlib2(expr, context)
    elif encoding == SMTEncoding.BITVECTOR:
        smt = to_bitvector_smtlib2(expr, context)
    elif encoding == SMTEncoding.UNROLLED:
        smt = to_unrolled_smtlib2(expr, context)
    else:
        log.error(f"unsupported SMT encoding {encoding}")
        return None

    end = util.get_rusage_time()
    encoding_time = end - start
    context.stats.smt_encoding_time += encoding_time

    return smt

def write_smt_encoding(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """Writes the SMT encoding for the program to the given file.
    
    `options` is a dictionary of options for the writing.
    - `location`: The path to write the SMT encoding to
    - `smt-encoding`: The SMT encoding to use
    - `formula`: The formula to write the SMT encoding for. If not provided, all formulas will be written

    Returns:
        a ReturnCode.SUCCESS if the encoding was written successfully, ReturnCode.ERROR otherwise
    """
    def write_smt(
        formula: cpt.Formula,
        encoding: SMTEncoding,
        location: pathlib.Path,
        output_is_dir: bool,
    ) -> command.ReturnCode:
        smt_encoding = to_smt(formula.get_expr(), context, encoding)
        if smt_encoding is None:
            log.error(f"failed to write SMT encoding for formula{cpt.spec_label(formula)}", formula.loc)
            return command.ReturnCode.ERROR
        smt_path = location / f"{formula.symbol}.smt2" if output_is_dir else location
        with open(smt_path, "w") as f:
            f.write(smt_encoding)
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

    encoding = SMTEncoding(options["smt_encoding"])

    if options["formula"] is not None:
        formula = program.get_spec(options["formula"])
        if formula is None:
            log.error(f"formula '{options['formula']}' not found")
            return command.ReturnCode.ERROR
        elif isinstance(formula, cpt.Contract):
            log.error(f"formula '{options['formula']}' is a contract")
            return command.ReturnCode.ERROR
        elif cpt.is_past_time_spec(program, formula):
            log.error(f"formula '{options['formula']}' is past-time; only future-time formulas can be encoded to SMT", formula.loc)
            return command.ReturnCode.ERROR
        return write_smt(formula, encoding, location, output_is_dir)

    cpt.warn_past_time_specs_ignored(program.pt_spec_set, "only future-time formulas are considered in SMT encoding")

    if len(program.ft_spec_set.get_specs()) > 1:
        output_is_dir = True

    if output_is_dir:
        location.mkdir(parents=True, exist_ok=True)

    for formula in program.ft_spec_set.get_specs():
        if isinstance(formula, cpt.Contract):
            log.debug(2, f"found contract{cpt.spec_label(formula)}, skipping", formula.loc)
            continue
        result = write_smt(formula, encoding, location, output_is_dir)
        if result != command.ReturnCode.SUCCESS:
            return result

    return command.ReturnCode.SUCCESS

write_smt_encoding_command = command.Command(
    name="write_smt_encoding",
    description="Write the SMT encoding for the program or formula to the given location",
    options=[{
        "name": "location",
        "description": "The path to write the SMT encoding to",
        "required": True,
        "type": str,
        "default": None,
        "choices": None
    }, {
        "name": "smt-encoding",
        "description": "The SMT encoding to use",
        "required": True,
        "type": str,
        "default": None,
        "choices": [member.value for member in SMTEncoding]
    }, {
        "name": "formula",
        "description": "The formula to write the SMT encoding for. If not provided, all formulas will be written",
        "required": False,
        "type": str,
        "default": None,
        "choices": None
    }],
    func=write_smt_encoding,
    guards=[command.DESUGARED],
)
command.CommandRegistry.register(write_smt_encoding_command)

def check_sat(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """Checks the satisfiability of the program using the SMT encoding.
    
    `options` is a dictionary of options for the checking.
    - `smt-encoding`: The SMT encoding to use
    - `print`: Whether to print the results of the satisfiability checks. If not provided, unsat and unknown results will be sent as warnings.
    - `smt_max_time`: The maximum time to allow for the SMT solver in seconds
    - `smt_max_memory`: The maximum memory to allow for the SMT solver in MB, use 0 for no maximum

    Returns:
        a ReturnCode.SUCCESS if the satisfiability was checked successfully, ReturnCode.ERROR otherwise
    """
    encoding = SMTEncoding(options["smt_encoding"]) # We have to cast to SMTEncoding since the command parser will return a string

    status = True
    exprs = []

    # The SMT encoding only supports future-time operators
    cpt.warn_past_time_specs_ignored(
        program.pt_spec_set, "only future-time formulas are considered in SAT checking"
    )

    for spec in program.ft_spec_set.get_specs():
        if isinstance(spec, cpt.Contract):
            log.warning("found contract, skipping")
            continue
        log.debug(2, f"encoding SAT for formula{cpt.spec_label(spec)}", spec.loc)

        expr = spec.get_expr()
        exprs.append(expr)

        sat_smt_encoding = to_smt(expr, context, encoding)
        if sat_smt_encoding is None:
            log.error("failed to generate SMT encoding for specification", spec.loc)
            return command.ReturnCode.ERROR
        result = run_smt_solver(
            sat_smt_encoding,
            encoding,
            options["smt_max_time"],
            options["smt_max_memory"],
            context,
        )
        status = status and check_sat_result(result)
        spec_str_reference = cpt.get_spec_str_reference(spec)

        log.debug(2, f"specification '{spec_str_reference}' is {result.value}")

        if not check_sat_result(result):
            log.error(f"unexpected result from SMT solver for specification '{spec_str_reference}': {result}")
            return command.ReturnCode.ERROR
        elif not options["print"] and result in [SatResult.UNSAT, SatResult.UNKNOWN]:
            log.warning(f"specification '{spec_str_reference}' is {result.value}")
            continue
        elif options["print"]:
            print(f"{spec_str_reference} : {result.value}")

    # we only check the conjunction of all specifications if there are more than one
    if len(exprs) <= 1:
        return command.ReturnCode.SUCCESS if status else command.ReturnCode.ERROR

    formula = cpt.Operator.LogicalAnd(program.loc, exprs, set_parents=False)
    sat_smt_encoding = to_smt(formula, context, encoding)
    if sat_smt_encoding is None:
        log.error("failed to generate SMT encoding for program", program.loc)
        return command.ReturnCode.ERROR

    result = run_smt_solver(
        sat_smt_encoding,
        encoding,
        options["smt_max_time"],
        options["smt_max_memory"],
        context,
    )
    status = status and check_sat_result(result)

    log.debug(2, f"program is {result.value}")

    if not check_sat_result(result):
        log.error(f"unexpected result from SMT solver for program: {result}")
    elif not options["print"] and result in [SatResult.UNSAT, SatResult.UNKNOWN]:
        log.warning(f"program is {result.value}")
    elif options["print"]:
        print(f"program : {result.value}")

    return command.ReturnCode.SUCCESS if status else command.ReturnCode.ERROR

check_sat_command = command.Command(
    name="check_sat",
    description="Check the satisfiability of the program using the SMT encoding",
    options=[{
        "name": "smt-encoding",
        "description": "The SMT encoding to use",
        "required": True,
        "type": str,
        "default": None,
        "choices": [member.value for member in SMTEncoding]
    }, {
        "name": "print",
        "description": "Whether to print the results of the satisfiability checks. If not provided, unsat and unknown results will be sent as warnings.",
        "required": False,
        "type": bool,
        "default": False,
        "choices": None
    }, {
        "name": "smt-max-time",
        "description": "The maximum time to allow for the SMT solver in seconds",
        "required": False,
        "type": int,
        "default": 5,
        "choices": None
    }, {
        "name": "smt-max-memory",
        "description": "The maximum memory to allow for the SMT solver in MB, use 0 for no maximum",
        "required": False,
        "type": int,
        "default": 0,
        "choices": None
    }],
    func=check_sat,
    guards=[command.DESUGARED],
)
command.CommandRegistry.register(check_sat_command)

def to_smt_equiv(
    expr1: cpt.Expression,
    expr2: cpt.Expression,
    context: cpt.Context,
    encoding: SMTEncoding,
) -> Optional[str]:
    """Encodes the negation of `expr1 <-> expr2` into SMT and returns it, so "unsat" means they are
    equivalent (under the constraints and assumptions in `context`). Returns None if the encoding
    fails."""
    log.debug(
        1, f"encoding equivalence SMT encoding for:\n\t{repr(expr1)}\n\t\t<->\n\t{repr(expr2)}",
    )

    neg_equiv_expr = cpt.Operator.LogicalNegate(
        expr1.loc,
        cpt.Operator.LogicalIff(expr1.loc, expr1, expr2, set_parents=False),
        set_parents=False,
    )

    return to_smt(neg_equiv_expr, context, encoding)

def write_equiv_smt(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Writes the SMT encoding for the equivalence of all formulas in the program to the given file.

    `options` is a dictionary of options for the writing.
    - `location`: The path to write the SMT encoding(s) to
    - `smt-encoding`: The SMT encoding to use

    Returns:
        a ReturnCode.SUCCESS if the encoding was written successfully, ReturnCode.ERROR otherwise
    """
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

    encoding = SMTEncoding(options["smt_encoding"])

    cpt.warn_past_time_specs_ignored(program.pt_spec_set, "only future-time formulas are considered in SMT encoding")

    if len(program.ft_spec_set.get_specs()) == 1:
        log.warning("only one formula in the program, nothing to do")
        return command.ReturnCode.SUCCESS

    if len(program.ft_spec_set.get_specs()) > 2:
        output_is_dir = True

    if output_is_dir:
        location.mkdir(parents=True, exist_ok=True) 

    for formula1, formula2 in zip(program.ft_spec_set.get_specs(), program.ft_spec_set.get_specs()[1:]):
        if isinstance(formula1, cpt.Contract):
            log.debug(2, f"found contract{cpt.spec_label(formula1)}, skipping", formula1.loc)
            continue
        if isinstance(formula2, cpt.Contract):
            log.debug(2, f"found contract{cpt.spec_label(formula2)}, skipping", formula2.loc)
            continue

        equiv_smt = to_smt_equiv(formula1.get_expr(), formula2.get_expr(), context, encoding)
        if not equiv_smt:
            log.error("failed to generate SMT encoding for equivalence", formula1.loc)
            return command.ReturnCode.ERROR

        smt_path = location / f"equiv_{formula1.symbol}_{formula2.symbol}.smt2" if output_is_dir else location
        with open(smt_path, "w") as f:
            f.write(equiv_smt)

    return command.ReturnCode.SUCCESS

write_equiv_smt_command = command.Command(
    name="write_equiv_smt_encoding",
    description="Write the SMT encoding(s) for the equivalence of all formulas in the program to the given location. If there are more than two formulas, the encodings will be written to a directory.",
    options=[{
        "name": "location",
        "description": "The path to write the SMT encoding(s) to",
        "required": True,
        "type": str,
        "default": None,
        "choices": None
    }, {
        "name": "smt-encoding",
        "description": "The SMT encoding to use",
        "required": True,
        "type": str,
        "default": None,
        "choices": [member.value for member in SMTEncoding]
    }],
    func=write_equiv_smt,
    guards=[command.DESUGARED],
)
command.CommandRegistry.register(write_equiv_smt_command)

def check_equiv(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """Checks that all formulas in the program are equivalent.
    
    `options` is a dictionary of options for the checking.
    - `smt-encoding`: The SMT encoding to use
    - `quiet`: Whether to print the results of the equivalence checks.
    - `smt_max_time`: The maximum time to allow for the SMT solver in seconds
    - `smt_max_memory`: The maximum memory to allow for the SMT solver in MB, use 0 for no maximum

    Returns:
        a ReturnCode.SUCCESS if the equivalence was checked successfully, ReturnCode.ERROR otherwise
    """
    class EquivResult(enum.Enum):
        EQUIV = "equiv"
        NOT_EQUIV = "not-equiv"
        UNKNOWN = "unknown"

    status = True
    equiv = EquivResult.EQUIV
    encoding = SMTEncoding(options["smt_encoding"]) # We have to cast to SMTEncoding since the command parser will return a string

    # The SMT encoding only supports future-time operators
    cpt.warn_past_time_specs_ignored(
        program.pt_spec_set, "only future-time formulas are considered in equivalence checking"
    )

    ft_specs = program.ft_spec_set.get_specs()
    if len(ft_specs) < 2:
        log.warning("fewer than two formulas in the program, nothing to compare")
        return command.ReturnCode.SUCCESS

    for spec1, spec2 in zip(ft_specs, ft_specs[1:]):
        if isinstance(spec1, cpt.Contract):
            log.warning("found contract, skipping")
            continue

        if isinstance(spec2, cpt.Contract):
            log.warning("found contract, skipping")
            continue

        log.debug(2, f"checking equivalence of '{cpt.get_spec_str_reference(spec1)}' and '{cpt.get_spec_str_reference(spec2)}'")

        expr1 = spec1.get_expr()
        expr2 = spec2.get_expr()
        equiv_smt = to_smt_equiv(expr1, expr2, context, encoding)
        if equiv_smt is None:
            log.error("failed to generate SMT encoding for equivalence", spec1.loc)
            return command.ReturnCode.ERROR

        result = run_smt_solver(
            equiv_smt,
            encoding,
            options["smt_max_time"],
            options["smt_max_memory"],
            context,
        )
        status = status and check_sat_result(result)
        spec_str_reference = f"{cpt.get_spec_str_reference(spec1)} = {cpt.get_spec_str_reference(spec2)}"

        if result == SatResult.SAT:
            equiv = EquivResult.NOT_EQUIV
            log.debug(2, f"'{spec_str_reference}' does not hold")
        elif result == SatResult.UNSAT:
            log.debug(2, f"'{spec_str_reference}' holds")
        else:
            equiv = equiv if equiv == EquivResult.NOT_EQUIV else EquivResult.UNKNOWN
            log.debug(2, f"'{spec_str_reference}' is unknown")

    if not options["quiet"]:
        print(equiv.value)

    return command.ReturnCode.SUCCESS if status else command.ReturnCode.ERROR

check_equiv_command = command.Command(
    name="check_equiv",
    description="Check that all formulas in the program are equivalent using the SMT encoding",
    options=[{
        "name": "smt-encoding",
        "description": "The SMT encoding to use",
        "required": True,
        "type": str,
        "default": None,
        "choices": [member.value for member in SMTEncoding]
    },
    {
        "name": "quiet",
        "description": "Whether to print the results of the equivalence checks.",
        "required": False,
        "type": bool,
        "default": False,
        "choices": None
    },
    {
        "name": "smt-max-time",
        "description": "The maximum time to allow for the SMT solver in seconds",
        "required": False,
        "type": int,
        "default": 5,
        "choices": None
    }, {
        "name": "smt-max-memory",
        "description": "The maximum memory to allow for the SMT solver in MB, use 0 for no maximum",
        "required": False,
        "type": int,
        "default": 0,
        "choices": None
    }],
    func=check_equiv,
    guards=[command.DESUGARED],
)   
command.CommandRegistry.register(check_equiv_command)
