from typing import Any, Optional, cast
from c2po import cpt, log, command, types

def expand_definitions(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Expands each definition symbol in the definitions and specifications of `program` to its
    expanded definition. This is essentially macro expansion.

    The FT and PT specification sets are expanded in separate passes: FT uses the definition
    expressions directly, PT uses deep copies of them. Later passes (CSE, SCQ sizing, assembly)
    assume no expression node is shared between FT and PT, so a definition used in both must not
    expand to the same object (see issue #71). Sharing within a single
    set is preserved. Returns a ReturnCode.SUCCESS if successful, ReturnCode.ERROR otherwise.
    """
    ft_spec_ids = {id(spec) for spec in program.ft_spec_set.get_specs()}

    def expand(exprs: list[cpt.Expression], copy_memo: Optional[dict[int, cpt.Expression]]) -> None:
        for expr in exprs:
            if not isinstance(expr, cpt.Variable):
                continue

            if expr.symbol in context.definitions:
                new = context.definitions[expr.symbol]
                needs_copy = copy_memo is not None
            elif expr.symbol in context.specifications:
                spec = context.specifications[expr.symbol]
                new = spec.get_expr()
                # Referencing a spec from the same set can share it; only an FT spec
                # referenced from PT must be copied
                needs_copy = copy_memo is not None and id(spec) in ft_spec_ids
            else:
                continue

            if needs_copy:
                assert copy_memo is not None
                new = cpt.deepcopy_expr(new, context, copy_memo)

            expr.replace(new)

    # Expand definitions used inside other definitions first, so each definition is fully expanded
    # before it is substituted (or copied) into a specification
    expand(
        [
            expr
            for define in context.definitions.values()
            for expr in cpt.postorder(define, context)
        ],
        None,
    )

    expand(list(cpt.postorder(program.ft_spec_set, context)), None)

    # One memo for the whole PT set, so a definition used several times in PT shares one copy
    expand(list(cpt.postorder(program.pt_spec_set, context)), {})

    log.debug(1, f"post definition expansion:\n{repr(program)}")
    return command.ReturnCode.SUCCESS

expand_definitions_command = command.Command(
    name="expand_definitions",
    description="Expands each definition symbol in the definitions and specifications of `program` to its expanded definition. This is essentially macro expansion.",
    options=[],
    func=expand_definitions,
    guards=[command.WELL_TYPED],
)
command.CommandRegistry.register(expand_definitions_command)

def convert_function_calls_to_structs(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Converts each function call in `program` that corresponds to a struct instantiation to a `cpt.Struct`.
    Returns a ReturnCode.SUCCESS if successful, ReturnCode.ERROR otherwise.
    """
    for expr in [
        expr
        for define in context.definitions.values()
        for expr in cpt.postorder(define, context)
    ] + [expr for expr in program.postorder(context)]:
        if not isinstance(expr, cpt.FunctionCall):
            continue

        if expr.symbol not in context.structs:
            continue

        struct_members = [m for m in context.structs[expr.symbol].keys()]
        expr.replace(
            cpt.Struct(
                expr.loc,
                expr.symbol,
                {
                    name: struct_members.index(name)
                    for name in context.structs[expr.symbol].keys()
                },
                expr.children,
            )
        )

    return command.ReturnCode.SUCCESS

convert_function_calls_to_structs_command = command.Command(
    name="convert_function_calls_to_structs",
    description="Converts each function call in `program` that corresponds to a struct instantiation to a `cpt.Struct`.",
    options=[],
    func=convert_function_calls_to_structs,
    guards=[command.WELL_TYPED], 
)
command.CommandRegistry.register(convert_function_calls_to_structs_command)

def resolve_enum_references(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Resolves enum references to the underlying member expression.

    As in `expand_definitions`, the FT and PT specification sets are resolved in separate passes so
    that no member expression object is shared between FT and PT (see issue #71): FT uses the member
    expressions directly, PT uses deep copies of them.
    """
    log.debug(1, "Resolving enum references.")

    enum_members = {name for enum in context.enums.values() for name in enum.keys()}

    def resolve(spec_set: cpt.SpecificationSet, copy_memo: Optional[dict[int, cpt.Expression]]) -> None:
        for expr in cpt.postorder(spec_set, context):
            if not types.is_enum_type(expr.type):
                continue

            if expr.symbol not in enum_members:
                continue

            new = context.enums[expr.type.symbol][expr.symbol]
            if copy_memo is not None:
                new = cpt.deepcopy_expr(new, context, copy_memo)

            expr.replace(new)

    resolve(program.ft_spec_set, None)
    # One memo for the whole PT set, so each member used in PT shares one copy
    resolve(program.pt_spec_set, {})

    log.debug(1, f"Post enum member resolution:\n{repr(program)}")
    return command.ReturnCode.SUCCESS

resolve_enum_references_command = command.Command(
    name="resolve_enum_references",
    description="Resolves each enum member to its underlying value.",
    options=[],
    func=resolve_enum_references,
    guards=[command.WELL_TYPED],
)
command.CommandRegistry.register(resolve_enum_references_command)


def resolve_contracts(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Removes each contract from each specification in Program and adds the corresponding conditions to track.
    Returns a ReturnCode.SUCCESS if successful, ReturnCode.ERROR otherwise.
    """
    for contract in [
        spec for spec in program.get_specs() if isinstance(spec, cpt.Contract)
    ]:
        new_formulas = [
            cpt.Formula(
                contract.loc,
                f"__{contract.symbol}_active__",
                contract.formula_numbers[0],
                contract.get_assumption(),
            ),
            cpt.Formula(
                contract.loc,
                f"__{contract.symbol}_valid__",
                contract.formula_numbers[1],
                cpt.Operator.LogicalImplies(
                    contract.loc, contract.get_assumption(), contract.get_guarantee()
                ),
            ),
            cpt.Formula(
                contract.loc,
                f"__{contract.symbol}_verified__",
                contract.formula_numbers[2],
                cpt.Operator.LogicalAnd(
                    contract.loc, [contract.get_assumption(), contract.get_guarantee()]
                ),
            ),
        ]

        for formula in new_formulas:
            formula.get_expr().type = types.BoolType()

        new_formulas = cast("list[cpt.Specification]", new_formulas)

        program.replace_spec(contract, new_formulas)

        log.debug(1, f"replaced contract '{contract.symbol}'")

    log.debug(1, f"post contract replacement:\n{repr(program)}")
    return command.ReturnCode.SUCCESS

resolve_contracts_command = command.Command(
    name="resolve_contracts",
    description="Removes each contract from each specification in Program and adds the corresponding conditions to track.",
    options=[],
    func=resolve_contracts,
    guards=[command.WELL_TYPED],
)
command.CommandRegistry.register(resolve_contracts_command)


def unroll_set_aggregation(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Unrolls set aggregation operators into equivalent engine-supported operations e.g., `foreach` is rewritten into a conjunction.
    Returns a ReturnCode.SUCCESS if successful, ReturnCode.ERROR otherwise.
    """
    def resolve_struct_accesses(expr: cpt.Expression, context: cpt.Context) -> None:
        if not isinstance(expr, cpt.StructAccess):
            return

        s = expr.get_struct()
        if not isinstance(s, cpt.Struct):
            return

        member = s.get_member(expr.member)
        if not member:
            raise ValueError(f"Member {expr.member} not found in struct {s} --- issue with type checking\n"
                             f"Please open an issue at {log.ISSUE_URL}.")

        new_type = member.type
        if member:
            expr.replace(member)
            member.type = new_type

    for expr in program.preorder(context):
        if not isinstance(expr, cpt.SetAggregation):
            continue

        if expr.operator is cpt.SetAggregationKind.FOR_EACH:
            for subexpr in cpt.postorder(expr.get_set(), context):
                resolve_struct_accesses(subexpr, context)

            members = [
                cpt.rename(expr.bound_var, e, expr.get_expr(), context)
                for e in expr.get_set().children
            ]
            # Vacuous truth: conjunction over an empty set is true
            new: cpt.Expression = (
                cpt.Constant(expr.loc, True)
                if not members
                else cpt.Operator.LogicalAnd(expr.loc, members)
            )

            expr.replace(new)

            for subexpr in cpt.postorder(new, context):
                resolve_struct_accesses(subexpr, context)
        elif expr.operator is cpt.SetAggregationKind.FOR_SOME:
            for subexpr in cpt.postorder(expr.get_set(), context):
                resolve_struct_accesses(subexpr, context)

            members = [
                cpt.rename(expr.bound_var, e, expr.get_expr(), context)
                for e in expr.get_set().children
            ]
            # Vacuous falsehood: disjunction over an empty set is false
            new = (
                cpt.Constant(expr.loc, False)
                if not members
                else cpt.Operator.LogicalOr(expr.loc, members)
            )

            expr.replace(new)

            for subexpr in cpt.postorder(new, context):
                resolve_struct_accesses(subexpr, context)
        elif expr.operator is cpt.SetAggregationKind.FOR_EXACTLY:
            for subexpr in cpt.postorder(expr.get_set(), context):
                resolve_struct_accesses(subexpr, context)

            num = expr.get_num()
            if not num:
                raise ValueError(f"Number of exactly aggregation is required ({expr})")

            new = cpt.Operator.Equal(
                expr.loc,
                cpt.Operator.ArithmeticAdd(
                    expr.loc,
                    [
                        cpt.rename(expr.bound_var, e, expr.get_expr(), context)
                        for e in expr.get_set().children
                    ],
                    types.IntType(),
                ),
                num,
            )

            expr.replace(new)

            for subexpr in cpt.postorder(new, context):
                resolve_struct_accesses(subexpr, context)
        elif expr.operator is cpt.SetAggregationKind.FOR_AT_LEAST:
            for subexpr in cpt.postorder(expr.get_set(), context):
                resolve_struct_accesses(subexpr, context)

            num = expr.get_num()
            if not num:
                raise ValueError(f"Number of at least aggregation is required ({expr})")

            new = cpt.Operator.GreaterThanOrEqual(
                expr.loc,
                cpt.Operator.ArithmeticAdd(
                    expr.loc,
                    [
                        cpt.rename(expr.bound_var, e, expr.get_expr(), context)
                        for e in expr.get_set().children
                    ],
                    types.IntType(),
                ),
                num,
            )

            expr.replace(new)

            for subexpr in cpt.postorder(new, context):
                resolve_struct_accesses(subexpr, context)
        elif expr.operator is cpt.SetAggregationKind.FOR_AT_MOST:
            for subexpr in cpt.postorder(expr.get_set(), context):
                resolve_struct_accesses(subexpr, context)

            num = expr.get_num()
            if not num:
                raise ValueError(f"Number of at most aggregation is required ({expr})")

            new = cpt.Operator.LessThanOrEqual(
                expr.loc,
                cpt.Operator.ArithmeticAdd(
                    expr.loc,
                    [
                        cpt.rename(expr.bound_var, e, expr.get_expr(), context)
                        for e in expr.get_set().children
                    ],
                    types.IntType(),
                ),
                num,
            )

            expr.replace(new)

            for subexpr in cpt.postorder(new, context):
                resolve_struct_accesses(subexpr, context)

    log.debug(1, f"post set aggregation unrolling:\n{repr(program)}")

    return command.ReturnCode.SUCCESS

unroll_set_aggregation_command = command.Command(
    name="unroll_set_aggregation",
    description="Unrolls set aggregation operators into equivalent engine-supported operations e.g., `foreach` is rewritten into a conjunction.",
    options=[],
    func=unroll_set_aggregation,
    guards=[command.WELL_TYPED],
)
command.CommandRegistry.register(unroll_set_aggregation_command)


_LOGICAL_TO_BITWISE = {
    cpt.OperatorKind.LOGICAL_AND: cpt.OperatorKind.BITWISE_AND,
    cpt.OperatorKind.LOGICAL_OR: cpt.OperatorKind.BITWISE_OR,
    cpt.OperatorKind.LOGICAL_XOR: cpt.OperatorKind.BITWISE_XOR,
    cpt.OperatorKind.LOGICAL_NEGATE: cpt.OperatorKind.BITWISE_NEGATE,
}


def cast_bool_ops_in_numerical_set_aggregation(
    program: cpt.Program, context: cpt.Context, options: dict[str, Any]
) -> command.ReturnCode:
    """
    Casts Boolean operators in the argument of numerical set aggregations
    (`forexactly`, `foratleast`, `foratmost`) to their bitwise variants so the
    body can be evaluated by the Booleanizer when unrolled into a sum.
    Returns a ReturnCode.SUCCESS if successful, ReturnCode.ERROR otherwise.
    """
    numerical = {
        cpt.SetAggregationKind.FOR_EXACTLY,
        cpt.SetAggregationKind.FOR_AT_LEAST,
        cpt.SetAggregationKind.FOR_AT_MOST,
    }

    for expr in program.postorder(context):
        if not isinstance(expr, cpt.SetAggregation):
            continue
        if expr.operator not in numerical:
            continue

        # Deep-copy so shared definition bodies used by foreach/forsome stay logical.
        old_body = expr.get_expr()
        body = old_body.deepcopy(context)
        expr.children[-1] = body
        body.parents.add(expr)
        if expr in old_body.parents:
            old_body.parents.remove(expr)

        for subexpr in cpt.postorder(body, context):
            if not isinstance(subexpr, cpt.Operator):
                continue
            if subexpr.operator not in _LOGICAL_TO_BITWISE:
                continue

            new_kind = _LOGICAL_TO_BITWISE[subexpr.operator]
            subexpr.operator = new_kind
            subexpr.symbol = new_kind.value
            subexpr.engine = types.R2U2Engine.BOOLEANIZER
            subexpr.type = types.IntType(subexpr.type.is_const)

    log.debug(1, f"post numerical set aggregation bool-to-bitwise cast:\n{repr(program)}")
    return command.ReturnCode.SUCCESS


cast_bool_ops_in_numerical_set_aggregation_command = command.Command(
    name="cast_bool_ops_in_numerical_set_aggregation",
    description=(
        "Casts Boolean operators in the argument of numerical set aggregations "
        "(`forexactly`, `foratleast`, `foratmost`) to their bitwise variants."
    ),
    options=[],
    func=cast_bool_ops_in_numerical_set_aggregation,
    guards=[command.WELL_TYPED],
)
command.CommandRegistry.register(cast_bool_ops_in_numerical_set_aggregation_command)


def resolve_struct_accesses(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Resolves struct access operations to the underlying member expression.
    Returns a ReturnCode.SUCCESS if successful, ReturnCode.ERROR otherwise.
    """
    for expr in program.postorder(context):
        if not isinstance(expr, cpt.StructAccess):
            continue

        s = expr.get_struct()
        if not isinstance(s, cpt.Struct):
            continue

        member = s.get_member(expr.member)
        if not member:
            raise ValueError(f"Member {expr.member} not found in struct {s} --- issue with type checking\n"
                             f"Please open an issue at {log.ISSUE_URL}.")

        new_type = member.type
        if member:
            expr.replace(member)
            member.type = new_type

    log.debug(1, f"post struct access resolution:\n{repr(program)}")
    return command.ReturnCode.SUCCESS

resolve_struct_accesses_command = command.Command(
    name="resolve_struct_accesses",
    description="Resolves struct access operations to the underlying member expression.",
    options=[],
    func=resolve_struct_accesses,
    guards=[command.WELL_TYPED],
)
command.CommandRegistry.register(resolve_struct_accesses_command)


def resolve_array_accesses(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Resolves array access operations to the underlying member expression.
    Returns a ReturnCode.SUCCESS if successful, ReturnCode.ERROR otherwise.
    """
    for expr in program.postorder(context):
        if isinstance(expr, cpt.ArrayIndex):

            # Not all out-of-bounds errors are checked during type checking
            # Ex: a struct has an array member type of uninterpreted size,
            # must check this case here
            if not isinstance(expr.get_array().type, types.ArrayType):
                log.error(f"array access on a non-array expression, did you run type_check first? ({expr})", expr.loc)
                return command.ReturnCode.ERROR
                
            array_type = cast(types.ArrayType, expr.get_array().type)
            if expr.get_index() >= array_type.size:
                log.error(f"out-of-bounds array index ({expr})", expr.loc)
                return command.ReturnCode.ERROR

            array = expr.get_array()
            # Literal/expanded arrays have children; signal arrays must be expanded via
            # expand_definitions first. Skip (do not crash) if children are unavailable.
            if not isinstance(array, cpt.ArrayExpression):
                continue
            if expr.get_index() >= len(array.children):
                log.error(f"out-of-bounds array index ({expr})", expr.loc)
                return command.ReturnCode.ERROR
            expr.replace(array.children[expr.get_index()])
        
        elif isinstance(expr, cpt.ArraySlice):

            # Not all out-of-bounds errors are checked during type checking
            # Ex: a struct has an array member type of uninterpreted size,
            # must check this case here
            array = expr.get_array()
            if not isinstance(array, cpt.ArrayExpression):
                continue
            array_type = cast(types.ArrayType, array.type)
            if expr.get_indices()[0] >= array_type.size or expr.get_indices()[1] >= array_type.size:
                log.error(f"Out-of-bounds array index ({expr})", expr.loc)
                context.status = False
                continue

            new = cpt.ArrayExpression(
                expr.loc,
                [
                    array.children[i]
                    for i in range(expr.get_indices()[0], expr.get_indices()[1]+1)
                ],
            )
            expr.replace(new)

    log.debug(1, f"post array access resolution:\n{repr(program)}")
    return command.ReturnCode.SUCCESS

resolve_array_accesses_command = command.Command(
    name="resolve_array_accesses",
    description="Resolves array access operations to the underlying member expression.",
    options=[],
    func=resolve_array_accesses,
    guards=[command.WELL_TYPED],
)
command.CommandRegistry.register(resolve_array_accesses_command)

def unroll_array_accesses(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """Unrolls array operators into equivalent engine-supported operations e.g., array1 == array2 is rewritten into a conjunction."""
    log.debug(1, "Unrolling array expressions.")

    for expr in program.preorder(context):
        if (expr.engine != types.R2U2Engine.BOOLEANIZER) or (len(expr.children) != 2):
            continue

        if isinstance(expr.children[0], cpt.ArrayExpression) and isinstance(expr.children[1], cpt.ArrayExpression):
            if cpt.is_relational_operator(expr) and isinstance(expr, cpt.Operator): # Only relational operators supported for now
                new = cpt.Operator.LogicalAnd(
                    expr.loc,
                    [
                        cpt.Operator(
                            expr.loc,
                            expr.operator,
                            [expr.children[0].children[x], expr.children[1].children[x]],
                            types.BoolType(),
                        )
                        for x in range(len(expr.children[0].children))
                    ],
                )

                expr.replace(new)

    log.debug(1, f"Post array unrolling:\n{repr(program)}")
    return command.ReturnCode.SUCCESS

unroll_array_accesses_command = command.Command(
    name="unroll_array_accesses",
    description="Unrolls array operators into equivalent engine-supported operations e.g., array1 == array2 is rewritten into a conjunction.",
    options=[],
    func=unroll_array_accesses,
    guards=[command.WELL_TYPED],
)
command.CommandRegistry.register(unroll_array_accesses_command)

desugar_command = command.CompositeCommand(
    name="desugar",
    description="A list of commands to desugar a program. Only C2PO programs need to be desugared.",
    commands=[
        expand_definitions_command,
        convert_function_calls_to_structs_command,
        resolve_contracts_command,
        resolve_enum_references_command,
        resolve_struct_accesses_command,
        resolve_array_accesses_command,
        cast_bool_ops_in_numerical_set_aggregation_command,
        unroll_set_aggregation_command,
        resolve_struct_accesses_command,
        unroll_array_accesses_command, 
        resolve_struct_accesses_command,
    ],
    guards=[command.WELL_TYPED],
)
command.CommandRegistry.register(desugar_command)
