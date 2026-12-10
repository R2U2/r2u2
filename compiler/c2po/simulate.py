from __future__ import annotations
import enum
import random
from typing import Any, Callable, Optional, cast

from c2po import cpt, types, log, command, parse_c2po, type_check


class SimulateMode(enum.Enum):
    SATISFY = "satisfy"
    VIOLATE = "violate"
    RANDOM = "random"


def _import_z3() -> Any:
    """Import the z3 Python package, raising a clear error if it is not installed."""
    try:
        import z3  # type: ignore
    except ImportError as exc:
        raise ImportError(
            "z3 Python package not found; install with 'pip install z3-solver'"
        ) from exc
    return z3


def _format_z3_value(value: Any, typ: types.Type, z3: Any) -> str:
    """Format a Z3 model value as an R2U2 CSV cell."""
    if types.is_bool_type(typ):
        return "1" if z3.is_true(value) else "0"
    if types.is_float_type(typ):
        try:
            return value.as_decimal(6).rstrip("?")
        except AttributeError:
            return str(value)
    return str(value)


def _make_z3_vars(context: cpt.Context, z3: Any) -> dict[str, Any]:
    """Create a Z3 uninterpreted function for each signal in `context`."""
    z3_vars = {}
    for sig, typ in context.signals.items():
        if isinstance(typ, types.BoolType):
            z3_vars[sig] = z3.Function(sig, z3.IntSort(), z3.BoolSort())
        elif isinstance(typ, types.IntType):
            z3_vars[sig] = z3.Function(sig, z3.IntSort(), z3.IntSort())
        elif isinstance(typ, types.FloatType):
            z3_vars[sig] = z3.Function(sig, z3.IntSort(), z3.RealSort())
        else:
            raise ValueError(f"Unsupported signal type: {typ}")
    return z3_vars


def _constraint_z3_exprs(
    context: cpt.Context, z3_vars: dict[str, Any]
) -> list[Callable[[Any], Any]]:
    """Convert each simulation constraint to a Z3 time-indexed expression."""
    z3_exprs = []
    for constraint in context.simulation_constraints:
        unrolled = cpt.unroll_temporal_operators(constraint, context)
        z3_exprs.append(cpt_to_z3(unrolled, context, z3_vars))
    return z3_exprs


def _add_global_constraints(
    solver: Any,
    constraint_z3_exprs: list[Callable[[Any], Any]],
    length: int,
    z3: Any,
) -> None:
    """Assert that every simulation constraint holds at each time step."""
    for i in range(length):
        for z3_expr in constraint_z3_exprs:
            solver.add(z3_expr(z3.IntVal(i)))


def _cell_to_z3(value: str, typ: types.Type, z3: Any) -> Any:
    """Convert a CSV cell string back into a Z3 value of the given type."""
    if types.is_bool_type(typ):
        return z3.BoolVal(value in ("1", "true", "True"))
    if types.is_float_type(typ):
        return z3.RealVal(value)
    return z3.IntVal(int(value))


def _add_trace_blocking_constraints(
    solver: Any,
    z3_vars: dict[str, Any],
    context: cpt.Context,
    length: int,
    z3: Any,
) -> None:
    """
    Assert that the current model differs from every cached trace of the same
    length and signal header.
    """
    header = list(z3_vars)
    for cached in context.simulation_trace_cache:
        if not cached or cached[0] != header:
            continue
        if len(cached) - 1 != length:
            continue
        equalities = []
        for i, row in enumerate(cached[1:]):
            if len(row) != len(header):
                equalities = []
                break
            for sig, cell in zip(header, row):
                equalities.append(
                    z3_vars[sig](z3.IntVal(i))
                    == _cell_to_z3(cell, context.signals[sig], z3)
                )
        if equalities:
            solver.add(z3.Not(z3.And(equalities)))


def _model_to_trace(
    model: Any,
    z3_vars: dict[str, Any],
    context: cpt.Context,
    length: int,
    z3: Any,
) -> list[list[str]]:
    """Extract a CSV-style header-plus-rows trace from a Z3 model."""
    header = list(z3_vars)
    trace = [header]
    for i in range(length):
        trace.append(
            [
                _format_z3_value(
                    model.eval(z3_vars[sig](z3.IntVal(i)), model_completion=True),
                    context.signals[sig],
                    z3,
                )
                for sig in z3_vars
            ]
        )
    return trace


def _cache_trace(context: cpt.Context, trace: list[list[str]]) -> None:
    """Record a generated trace in the session cache (skips header-only traces)."""
    if len(trace) <= 1:
        return
    context.simulation_trace_cache.append([row[:] for row in trace])
    log.debug(
        1,
        f"cached simulation trace ({len(context.simulation_trace_cache)} total)",
    )


def cpt_to_z3(
    expr: cpt.Expression,
    context: cpt.Context,
    z3_vars: dict[str, Any],
) -> Callable[[Any], Any]:
    """
    Convert a CPT expression to a Z3 expression, which is a function that takes an integer and
    returns a Z3 expression representing the value of the expression at that time step.
    """
    z3 = _import_z3()

    if isinstance(expr, cpt.Signal):
        return z3_vars[expr.symbol]
    elif isinstance(expr, (cpt.Atomic, cpt.Formula)):
        return lambda k: cpt_to_z3(expr.children[0], context, z3_vars)(k)
    elif isinstance(expr, cpt.Constant) and types.is_bool_type(expr.type):
        return lambda k: z3.BoolVal(expr.value)
    elif isinstance(expr, cpt.Constant) and types.is_integer_type(expr.type):
        return lambda k: z3.IntVal(expr.value)
    elif isinstance(expr, cpt.Constant) and types.is_float_type(expr.type):
        return lambda k: z3.RealVal(expr.value)
    elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_NEGATE):
        return lambda k: z3.Not(cpt_to_z3(expr.children[0], context, z3_vars)(k))
    elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_AND):
        return lambda k: z3.And(
            [cpt_to_z3(child, context, z3_vars)(k) for child in expr.children]
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_OR):
        return lambda k: z3.Or(
            [cpt_to_z3(child, context, z3_vars)(k) for child in expr.children]
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_XOR):
        def xor_at(k: Any) -> Any:
            result = cpt_to_z3(expr.children[0], context, z3_vars)(k)
            for child in expr.children[1:]:
                result = z3.Xor(result, cpt_to_z3(child, context, z3_vars)(k))
            return result
        return xor_at
    elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_IMPLIES):
        return lambda k: z3.Implies(
            cpt_to_z3(expr.children[0], context, z3_vars)(k),
            cpt_to_z3(expr.children[1], context, z3_vars)(k),
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_EQUIV):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            == cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.EQUAL):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            == cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.NOT_EQUAL):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            != cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.GREATER_THAN):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            > cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.LESS_THAN):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            < cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.GREATER_THAN_OR_EQUAL):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            >= cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.LESS_THAN_OR_EQUAL):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            <= cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_ADD):
        return lambda k: z3.Sum(
            [cpt_to_z3(child, context, z3_vars)(k) for child in expr.children]
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_SUBTRACT):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            - cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_MULTIPLY):
        return lambda k: z3.Product(
            [cpt_to_z3(child, context, z3_vars)(k) for child in expr.children]
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_DIVIDE):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            / cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_MODULO):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            % cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_NEGATE):
        if types.is_integer_type(expr.children[0].type):
            return lambda k: z3.IntVal(-1) * cpt_to_z3(expr.children[0], context, z3_vars)(k)
        elif types.is_float_type(expr.children[0].type):
            return lambda k: z3.RealVal(-1) * cpt_to_z3(expr.children[0], context, z3_vars)(k)
        else:
            raise ValueError(f"Bad type: {expr.children[0].type}")
    elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_POWER):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            ** cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_SQRT):
        return lambda k: z3.Sqrt(cpt_to_z3(expr.children[0], context, z3_vars)(k))
    elif cpt.is_operator(expr, cpt.OperatorKind.ARITHMETIC_ABS):
        return lambda k: z3.Abs(cpt_to_z3(expr.children[0], context, z3_vars)(k))
    elif cpt.is_operator(expr, cpt.OperatorKind.SHIFT_LEFT):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            << cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.SHIFT_RIGHT):
        return lambda k: (
            cpt_to_z3(expr.children[0], context, z3_vars)(k)
            >> cpt_to_z3(expr.children[1], context, z3_vars)(k)
        )
    elif cpt.is_operator(expr, cpt.OperatorKind.GLOBAL):
        expr = cast(cpt.TemporalOperator, expr)
        lb = expr.interval.lb
        ub = expr.interval.ub
        if lb != ub:
            raise ValueError(
                f"Global operator with non-singleton interval: {expr}\n"
                "Was the expression unrolled?"
            )
        return lambda k: cpt_to_z3(expr.children[0], context, z3_vars)(k + z3.IntVal(lb))
    elif cpt.is_operator(expr, cpt.OperatorKind.FUTURE):
        expr = cast(cpt.TemporalOperator, expr)
        lb = expr.interval.lb
        ub = expr.interval.ub
        if lb != ub:
            raise ValueError(
                f"Future operator with non-singleton interval: {expr}\n"
                "Was the expression unrolled?"
            )
        return lambda k: cpt_to_z3(expr.children[0], context, z3_vars)(k + z3.IntVal(lb))
    else:
        raise ValueError(
            f"Unsupported expression: {expr}, {type(expr)}, {expr.type}\n"
            "Was the expression unrolled?"
        )


def simulate_sat(
    program: cpt.Program, context: cpt.Context, length: int, sat: bool
) -> list[list[str]]:
    """
    Simulate a CPT program, returning a satisfying trace if `sat` is True. The approach is naive:
    - Generate an uninterpreted function for each signal.
    - Create a Z3 expression for each spec, which is a function that takes an integer and returns a
      Z3 expression representing the value of the spec at that time step.
    - For each time step in 0..length:
        - Add the constraints for the spec at that time step.
        - Check satisfiability.
        - If unsat, pop the constraints and continue.
        - If sat, continue
    - By the end (assuming sat at least once), we have a model that satisfies the spec for as many
      time steps as possible given the constraints.

    TODO: A more efficient approach would be to use formula progression, but this naive approach
    is good enough for now.
    """
    z3 = _import_z3()

    z3_vars = _make_z3_vars(context, z3)

    z3_exprs = []
    # Only future-time formulas are simulated; `simulate` warns about any past-time ones.
    for spec in [s for s in program.ft_spec_set.get_specs() if isinstance(s, cpt.Formula)]:
        # We unroll the temporal operators to avoid quantifier alternation; so long as the interval
        # sizes are <1000 or so this is fine.
        unrolled = cpt.unroll_temporal_operators(spec.get_expr(), context)
        z3_exprs.append(cpt_to_z3(unrolled, context, z3_vars))

    constraint_z3_exprs = _constraint_z3_exprs(context, z3_vars)

    s = z3.Solver()
    # Global constraints are permanent: they must hold at every time step even if
    # a formula-satisfaction push is later popped.
    _add_global_constraints(s, constraint_z3_exprs, length, z3)
    _add_trace_blocking_constraints(s, z3_vars, context, length, z3)

    if length > 0 and s.check() != z3.sat:
        if constraint_z3_exprs or context.simulation_trace_cache:
            log.error(
                "simulation constraints (including trace-cache blocking) are unsatisfiable"
            )
        else:
            log.error("no model available for simulated trace")
        return [list(z3_vars)]

    for i in range(length):
        log.debug(1, f"k = {i}")
        s.push()

        if z3_exprs:
            constraint = (
                z3.And([z3_expr(z3.IntVal(i)) for z3_expr in z3_exprs])
                if sat
                else z3.Not(z3.And([z3_expr(z3.IntVal(i)) for z3_expr in z3_exprs]))
            )
        else:
            constraint = z3.BoolVal(True)
        s.add(constraint)

        if s.check() != z3.sat:
            log.warning(f"unsat at k = {i}")
            s.pop()
            continue

    header = list(z3_vars)
    if length <= 0:
        return [header]

    if s.check() != z3.sat:
        log.error("no model available for simulated trace")
        return [header]

    return _model_to_trace(s.model(), z3_vars, context, length, z3)


def simulate_random(
    program: cpt.Program, context: cpt.Context, length: int
) -> list[list[str]]:
    """Simulate a CPT program with random signal values.

    When simulation constraints or a non-empty trace cache are present, values are
    drawn from a Z3 model that satisfies those constraints and avoids cached traces.
    """
    if context.simulation_constraints or context.simulation_trace_cache:
        z3 = _import_z3()
        z3_vars = _make_z3_vars(context, z3)
        constraint_z3_exprs = _constraint_z3_exprs(context, z3_vars)
        s = z3.Solver()
        _add_global_constraints(s, constraint_z3_exprs, length, z3)
        _add_trace_blocking_constraints(s, z3_vars, context, length, z3)
        if length <= 0:
            return [list(z3_vars)]
        if s.check() != z3.sat:
            log.error(
                "simulation constraints (including trace-cache blocking) are unsatisfiable"
            )
            return [list(z3_vars)]
        return _model_to_trace(s.model(), z3_vars, context, length, z3)

    header = list(context.signals)
    trace = [header]
    for _ in range(max(length, 0)):
        row = []
        for _, typ in context.signals.items():
            if types.is_bool_type(typ):
                row.append(str(random.randint(0, 1)))
            elif types.is_float_type(typ):
                row.append(f"{random.random():.5f}")
            elif types.is_integer_type(typ):
                row.append(str(random.randint(0, 1000)))
            else:
                raise ValueError(f"Unsupported signal type: {typ}")
        trace.append(row)
    return trace


def simulate(
    program: cpt.Program, context: cpt.Context, length: int, mode: SimulateMode
) -> list[list[str]]:
    """
    Simulate a CPT program.

    Successful traces (those with at least one data row) are appended to
    `context.simulation_trace_cache` so later simulates cannot repeat them.
    The cache is cleared when a new spec is parsed.
    """
    if length < 0:
        length = program.max_wpd + 1

    cpt.warn_past_time_specs_ignored(
        program.pt_spec_set, "only future-time formulas are considered in simulation"
    )

    if mode == SimulateMode.SATISFY:
        trace = simulate_sat(program, context, length, True)
    elif mode == SimulateMode.VIOLATE:
        trace = simulate_sat(program, context, length, False)
    elif mode == SimulateMode.RANDOM:
        trace = simulate_random(program, context, length)
    else:
        raise ValueError(f"Invalid simulate mode: {mode}")

    _cache_trace(context, trace)
    return trace


def _trace_to_csv(trace: list[list[str]]) -> list[str]:
    """Convert a header-plus-rows trace into CSV lines with a `#` header."""
    if not trace:
        return []
    lines = [f"#{','.join(trace[0])}"]
    lines.extend(",".join(row) for row in trace[1:])
    return lines


def simulate_command(
    program: cpt.Program, context: cpt.Context, options: dict[str, Any]
) -> command.ReturnCode:
    """
    Simulate a program and produce a CSV trace.

    `options` is a dictionary of options that must contain the following keys:
    - `mode`: Simulation mode (`satisfy`, `violate`, or `random`)
    - `len`: Trace length. If negative, uses the maximum worst-case propagation delay plus one.
    - `output`: Optional path to write the trace file
    - `print`: Whether to print the trace to the console
    """
    try:
        mode = SimulateMode(options["mode"])
    except ValueError:
        log.error(f"invalid simulate mode: {options['mode']}")
        return command.ReturnCode.ERROR

    length = options["len"]
    output_file: Optional[str] = options["output"]
    print_trace: bool = options["print"]

    try:
        trace = simulate(program, context, length, mode)
    except ImportError as e:
        log.error(str(e))
        return command.ReturnCode.ERROR
    except ValueError as e:
        log.error(str(e))
        return command.ReturnCode.ERROR

    # `simulate` resolves a negative len to max_wpd+1; mirror that for the
    # emptiness check so a failed solve is reported as an error.
    effective_length = length if length >= 0 else program.max_wpd + 1
    if effective_length > 0 and len(trace) <= 1:
        return command.ReturnCode.ERROR

    output_lines = _trace_to_csv(trace)
    context.trace = output_lines
    context.trace_length = max(len(output_lines) - 1, 0)

    if output_file is not None:
        with open(output_file, "w") as f:
            f.write("\n".join(output_lines))
            if output_lines:
                f.write("\n")

    if print_trace:
        print("\n".join(output_lines), flush=True)

    return command.ReturnCode.SUCCESS


simulate_cmd = command.Command(
    name="simulate",
    description="Simulate a program and generate a CSV trace (satisfy/violate modes require the z3 Python package)",
    options=[
        {
            "name": "mode",
            "description": "Simulation mode: satisfy generates a satisfying trace, violate a violating trace, random unconstrained values",
            "required": True,
            "type": str,
            "default": None,
            "choices": [member.value for member in SimulateMode],
        },
        {
            "name": "len",
            "description": "Trace length. If negative, uses the maximum worst-case propagation delay plus one",
            "required": False,
            "type": int,
            "default": -1,
            "choices": None,
        },
        {
            "name": "output",
            "description": "Path to write the generated CSV trace",
            "required": False,
            "type": str,
            "default": None,
            "choices": None,
        },
        {
            "name": "print",
            "description": "Print the generated trace to the console",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        },
    ],
    func=simulate_command,
    guards=[command.DESUGARED],
)
command.CommandRegistry.register(simulate_cmd)


def add_constraint_command(
    program: cpt.Program, context: cpt.Context, options: dict[str, Any]
) -> command.ReturnCode:
    """
    Parse an expression and add it to the corpus of global simulation constraints.

    `options` must contain:
    - `expression`: C2PO expression string (e.g. `x > 5`) that must evaluate to bool
    """
    expression = options["expression"]
    expr = parse_c2po.parse_expression(expression, context)
    if expr is None:
        return command.ReturnCode.PARSE_ERROR

    # Simulation constraints are compiled to Z3, not the booleanizer engine, so
    # temporarily allow non-bool signals during type checking.
    prev_booleanizer = context.enable_booleanizer
    context.enable_booleanizer = True
    try:
        # Constraints are unrolled with the future-time semantics (see `_constraint_z3_exprs`)
        if not type_check.type_check_expr(
            expr, context, options, type_check.TimeMode.FUTURE, "simulation constraint"
        ):
            return command.ReturnCode.ERROR
    finally:
        context.enable_booleanizer = prev_booleanizer

    if not types.is_bool_type(expr.type):
        log.error(
            f"constraint must be a bool expression, found '{expr.type}': {expression}"
        )
        return command.ReturnCode.ERROR

    context.simulation_constraints.append(expr)
    log.debug(1, f"added simulation constraint: {expr}")
    return command.ReturnCode.SUCCESS


add_constraint_cmd = command.Command(
    name="add_constraint",
    description=(
        "Add a global simulation constraint (C2PO bool expression). "
        "All constraints must hold at every time step of subsequent simulate calls"
    ),
    options=[
        {
            "name": "expression",
            "description": 'Constraint expression in quotes, e.g. "x > 5"',
            "required": True,
            "type": str,
            "default": None,
            "choices": None,
        },
    ],
    func=add_constraint_command,
    guards=[command.WELL_TYPED],
)
command.CommandRegistry.register(add_constraint_cmd)


def clear_simulation_cache_command(
    program: cpt.Program, context: cpt.Context, options: dict[str, Any]
) -> command.ReturnCode:
    """Clear the simulation trace cache so previously generated traces may be repeated."""
    n = len(context.simulation_trace_cache)
    context.simulation_trace_cache.clear()
    log.debug(1, f"cleared simulation trace cache ({n} traces removed)")
    return command.ReturnCode.SUCCESS


clear_simulation_cache_cmd = command.Command(
    name="clear_simulation_cache",
    description="Clear the simulation trace cache, allowing previously generated traces to be repeated",
    options=[],
    func=clear_simulation_cache_command,
    guards=[],
)
command.CommandRegistry.register(clear_simulation_cache_cmd)
