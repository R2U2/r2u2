from typing import Any
from c2po import cpt, log, command, types

def compute_atomics(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Compute atomics and store them in `context`.
    An atomic is any expression that is *not* computed by the TL engine, but has at least one parent that is computed by the TL engine.

    With the booleanizer, structurally equal expressions (see `cpt.StructuralKeys`) share an atomic:
    within a spec set they share one `Atomic` node, and across the FT and PT sets (which must not
    share nodes) their `Atomic` nodes share one atomic ID.

    This pass is idempotent: running it again keeps existing atomic IDs and only assigns new IDs
    (above every existing one) to atomics that did not exist before.

    Returns a ReturnCode.SUCCESS if successful, ReturnCode.ERROR otherwise.
    """
    def replace_expr_parents(expr: cpt.Expression, new: cpt.Expression, parents: set[cpt.Expression]) -> None:
        """Replaces `expr` with `new` in the children of each of `parents`, and moves those parents
        from `expr` to `new`. Leaving them in `expr.parents` would make a later run see `expr` as
        still having TL parents."""
        for parent in parents:
            for i in range(0, len(parent.children)):
                if id(parent.children[i]) == id(expr):
                    parent.children[i] = new
            new.parents.add(parent)
            expr.parents.discard(parent)

    # New IDs start above every ID already in use, so a re-run never reuses an ID
    next_aid: int = max(context.atomic_id_map.values(), default=-1) + 1

    # Temporary IDs for signals missing from the signal mapping (booleanizer disabled), one per
    # signal symbol. They start above every mapped signal ID so they never collide with one.
    temp_signal_ids: dict[str, int] = {
        expr.symbol: aid
        for expr, aid in context.atomic_id_map.items()
        if isinstance(expr, cpt.Signal) and expr.signal_id < 0
    }
    next_temp_aid = max(next_aid, max(context.signal_mapping.values(), default=-1) + 1)

    # One key table for both spec sets, so equal expressions in FT and PT get the same atomic ID
    keys = cpt.StructuralKeys()
    aid_by_key: dict[int, int] = {}

    def live_parents(expr: cpt.Expression) -> set[cpt.Expression]:
        """Returns the parents of `expr` that still have it as a child (`parents` may be stale)."""
        return {p for p in expr.parents if any(id(c) == id(expr) for c in p.children)}

    # Seed from atomics of a previous run. Keep the first ID seen for each key.
    for spec_set in (program.ft_spec_set, program.pt_spec_set):
        for expr in cpt.postorder(spec_set, context):
            if isinstance(expr, cpt.Atomic) and expr in context.atomic_id_map:
                aid_by_key.setdefault(keys.key(expr.get_expr()), context.atomic_id_map[expr])

    for spec_set in (program.ft_spec_set, program.pt_spec_set):
        # Atomic nodes of this spec set by the key of their child, so equal expressions in this set
        # share a node. Nodes are never shared with the other spec set.
        atomic_by_key: dict[int, cpt.Atomic] = {
            keys.key(expr.get_expr()): expr
            for expr in reversed(list(cpt.postorder(spec_set, context)))
            if isinstance(expr, cpt.Atomic) and expr in context.atomic_id_map
        }
        for expr in cpt.postorder(spec_set, context):
            if (
                expr.engine == types.R2U2Engine.TEMPORAL_LOGIC
                or isinstance(expr, cpt.Constant)
                or expr in context.atomic_id_map
            ):
                continue

            # We just cast signals as atomics when we have no frontend
            if not context.enable_booleanizer:
                if isinstance(expr, cpt.Signal):
                    # If the signal id is negative it means its not in the signal mapping, so we assign
                    # it a temporary atomic id. This will have to be resolved later if the user wants to
                    # assemble the program, but we catch this in the
                    # 'has_atomic_consistent_signal_mapping' check, which checks that each Signal's
                    # signal ID is the same as its atomic ID.
                    if expr.signal_id < 0:
                        if expr.symbol not in temp_signal_ids:
                            temp_signal_ids[expr.symbol] = next_temp_aid
                            next_temp_aid += 1
                        aid = temp_signal_ids[expr.symbol]
                    else:
                        aid = expr.signal_id
                    context.atomic_id_map[expr] = aid
                    context.atomic_expr_map[aid] = expr
            elif not isinstance(expr, cpt.Atomic):
                if expr.engine != types.R2U2Engine.BOOLEANIZER:
                    continue

                # add atomic node between any TL and BZ nodes. Only count parents that still have
                # `expr` as a child: `parents` may hold stale entries left by other passes.
                tl_parents = {
                    p for p in live_parents(expr) if p.engine == types.R2U2Engine.TEMPORAL_LOGIC
                }

                if len(tl_parents) == 0:
                    continue

                key = keys.key(expr)

                # Reuse the atomic already wrapping `expr` (e.g., from a previous run) so `expr` keeps
                # a single atomic ID
                existing = [
                    p for p in expr.parents
                    if isinstance(p, cpt.Atomic) and p in context.atomic_id_map
                ]
                if len(existing) > 0:
                    new = existing[0]
                elif key in atomic_by_key:
                    # A structurally equal expression in this spec set is already wrapped: share its node
                    new = atomic_by_key[key]
                else:
                    new = cpt.Atomic(expr.loc, expr)
                    if key in aid_by_key:
                        # Equal to an atomic of the other spec set: share its ID, not its node
                        context.atomic_id_map[new] = aid_by_key[key]
                    else:
                        context.atomic_id_map[new] = next_aid
                        context.atomic_expr_map[next_aid] = new
                        aid_by_key[key] = next_aid
                        next_aid += 1
                    atomic_by_key[key] = new

                log.debug(2, f"adding atomic node between {repr(expr)} and {repr(tl_parents)}")
                replace_expr_parents(expr, new, tl_parents)

                # If `expr` was replaced by another expression's atomic and nothing else uses it, it is
                # no longer in the program: detach it from its children like `Expression.replace` does
                if new.get_expr() is not expr and len(live_parents(expr)) == 0:
                    for child in expr.children:
                        child.parents.discard(expr)

                log.debug(3, f"computed atomic: {repr(new)}")
                log.debug(3, f"new parents: {[repr(p) for p in new.parents]}")
                log.debug(3, f"new children: {[repr(c) for c in new.children]}")

    log.debug(
        1, f"computed atomics: [{', '.join(f'({a},{i})' for a,i in context.atomic_id_map.items())}]",
    )

    return command.ReturnCode.SUCCESS

compute_atomics_command = command.Command(
    name="compute_atomics",
    description="Compute atomics and store them in the context. Likely does not need to be run manually. An atomic is any expression that is *not* computed by the TL engine, but has at least one parent that is computed by the TL engine. With the booleanizer, structurally equal expressions share an atomic ID (and, within the FT or PT spec set, an Atomic node). Without the booleanizer, each signal's atomic ID is its signal ID.",
    options=[],
    func=compute_atomics,
    guards=[command.DESUGARED],
)
command.CommandRegistry.register(compute_atomics_command)
