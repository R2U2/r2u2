from __future__ import annotations
from typing import cast, Any
from c2po import cpt, log, types, command


def is_future_aggregate(expr: cpt.Expression) -> bool:
    """Recognize F/G before and after lowering to True U or False R."""
    if not isinstance(expr, cpt.TemporalOperator):
        return False
    if expr.operator in (cpt.OperatorKind.FUTURE, cpt.OperatorKind.GLOBAL):
        return True
    if len(expr.children) != 2:
        return False
    left = expr.children[0]
    if not isinstance(left, cpt.Constant) or not types.is_bool_type(left.type):
        return False
    return (
        cpt.is_operator(expr, cpt.OperatorKind.UNTIL) and left.value
    ) or (
        cpt.is_operator(expr, cpt.OperatorKind.RELEASE) and not left.value
    )


def aggregated_verdict_changes(
    expr: cpt.Expression,
    cache: dict[cpt.Expression, tuple[int, int]],
) -> tuple[int, int]:
    """Additional alternating records after a true/false record, respectively.

    These are the proposed vb_T/vb_F recurrences, not a proved SCQ capacity.
    The cache is scoped to one sizing pass, including shared AST subexpressions.
    """
    if expr in cache:
        return cache[expr]
    if is_future_aggregate(expr):
        aggregate = cast(cpt.TemporalOperator, expr)
        child = aggregate.children[-1]  # p in F p, G p, True U p, or False R p
        child_cap = max(aggregated_verdict_changes(child, cache))
        span = max(child.wpd - child.bpd, 0)
        interval = aggregate.interval
        width = interval.ub - interval.lb
        early = min(child_cap, span // (width + 2) + (span + 1) // (width + 2))
        late = min(child_cap, span // (width + 2) + (span + width + 1) // (width + 2))
        is_eventually = aggregate.operator in (cpt.OperatorKind.FUTURE, cpt.OperatorKind.UNTIL)
        result = (early, late) if is_eventually else (late, early)
    elif cpt.is_operator(expr, cpt.OperatorKind.LOGICAL_NEGATE):
        child_true, child_false = aggregated_verdict_changes(expr.children[0], cache)
        result = (child_false, child_true)
    else:
        # Atoms/constants have span zero. Boolean and general U/R operators
        # use the propagation-delay recurrence, without an aggregation saving.
        span = max(expr.wpd - expr.bpd, 0)
        result = (span, span)
    cache[expr] = result
    return result


def retained_verdict_truths(expr: cpt.Expression, parent: cpt.Expression) -> tuple[bool, ...]:
    """Truths a consuming operator may need across more than one visit."""
    if (not isinstance(parent, cpt.Operator)
            or not any(child is not expr for child in parent.children)
            or is_future_aggregate(parent)
            or cpt.is_operator(parent, cpt.OperatorKind.LOGICAL_NEGATE)):
        return ()
    if cpt.is_operator(parent, cpt.OperatorKind.LOGICAL_AND):
        return (True,)
    if cpt.is_operator(parent, cpt.OperatorKind.LOGICAL_OR):
        return (False,)
    if parent.operator in {cpt.OperatorKind.UNTIL, cpt.OperatorKind.RELEASE}:
        if parent.children[1] is expr:
            return (parent.operator == cpt.OperatorKind.RELEASE,)
    return (True, False)


def compute_scq_sizes(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """Allocate SCQs from sibling propagation delays and future-time verdict bursts."""
    future_exprs = set(cpt.postorder(program.ft_spec_set, context))
    burst_cache: dict[cpt.Expression, tuple[int, int]] = {}
    total_scq_size = 0

    for expr in cpt.postorder(cast("list[cpt.Expression]", program.get_specs()), context):
        if isinstance(expr, cpt.SpecSection):
            continue

        if isinstance(expr, cpt.Formula):
            expr.scq_size = 1
            total_scq_size += expr.scq_size
            expr.scq = (
                total_scq_size - expr.scq_size,
                total_scq_size,
            )
            continue

        if (
            expr.engine != types.R2U2Engine.TEMPORAL_LOGIC
            and expr not in context.atomic_id_map
        ):
            continue

        # Constant booleans have no SCQ size
        if isinstance(expr, cpt.Constant) and types.is_bool_type(expr.type):
            expr.scq_size = 0
            expr.scq = (
                total_scq_size,
                total_scq_size,
            )
            continue

        max_wpd = max([sibling.wpd for sibling in expr.get_siblings()] + [0])
        sibling_slack = max(max_wpd - expr.bpd, 0)
        extra = 0
        if expr in future_exprs:
            true_bound, false_bound = aggregated_verdict_changes(expr, burst_cache)
            retained = [true_bound if truth else false_bound
                        for parent in expr.parents
                        for truth in retained_verdict_truths(expr, parent)]
            extra = max(max(retained + [0]) - sibling_slack, 0)
        expr.scq_size = sibling_slack + extra + 1
        total_scq_size += expr.scq_size
        expr.scq = (
            total_scq_size - expr.scq_size,
            total_scq_size,
        )

        log.debug(2, f"siblings of {repr(expr)} = {[repr(sibling) for sibling in expr.get_siblings()]}")
        log.debug(2, f"max_wpd: {max_wpd}, expr.bpd: {expr.bpd}")
        log.debug(2, f"SCQ extra burst slots: {extra}")

    for expr in program.postorder(context):
        if (
            expr.engine != types.R2U2Engine.TEMPORAL_LOGIC
            and expr not in context.atomic_id_map
        ):
            continue
        log.debug(2, f"scq_size({repr(expr)}) = {expr.scq_size}")
    log.debug(2, f"program SCQ size: {total_scq_size}")

    program.total_scq_size = total_scq_size
    context.stats.total_scq_size = total_scq_size

    return command.ReturnCode.SUCCESS

compute_scq_sizes_command = command.Command(
    name="compute_scq_sizes",
    description="Compute SCQ sizes for the program. Likely does not need to be run manually.",
    options=[],
    func=compute_scq_sizes,
    # FIXME: SCQ computation gets invalidated any time the program is modified, we need to check for this
    guards=[command.VALID_PROGRAM, command.WELL_TYPED, command.DESUGARED],
)
command.CommandRegistry.register(compute_scq_sizes_command)
