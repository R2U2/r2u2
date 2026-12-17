from typing import Any
from c2po import cpt, log, command

def optimize_cse(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Performs syntactic common sub-expression elimination (CSE) on program. 
    Uses structural keys (see `cpt.StructuralKeys`) to determine syntactic equivalence. 
    Applies CSE to FT/PT formulas separately.
    Returns a ReturnCode.SUCCESS if successful, ReturnCode.ERROR otherwise.
    """
    keys: cpt.StructuralKeys
    expr_map: dict[int, cpt.Expression]

    def _optimize_cse(expr: cpt.Expression) -> None:
        # Postorder visits children first, so they are already replaced by their representatives
        key = keys.key(expr)

        if key in expr_map:
            log.debug(2, f"replacing -- {repr(expr)} -> {id(expr_map[key])}")
            expr.replace(expr_map[key])
        else:
            log.debug(2, f"visiting --- {repr(expr)} -> {id(expr)}")
            expr_map[key] = expr

    # FT and PT sets must not share nodes, so they use separate tables
    for spec_set in (program.ft_spec_set, program.pt_spec_set):
        keys = cpt.StructuralKeys()
        expr_map = {}
        for expr in cpt.postorder(spec_set, context):
            _optimize_cse(expr)

    log.debug(2, f"post CSE:\n{repr(program)}")
    return command.ReturnCode.SUCCESS

optimize_cse_command = command.Command(
    name="optimize_cse",
    description="Performs syntactic common sub-expression elimination on program. Applies CSE to FT/PT formulas separately.",
    options=[],
    func=optimize_cse,
    guards=[command.DESUGARED],
)
command.CommandRegistry.register(optimize_cse_command)
