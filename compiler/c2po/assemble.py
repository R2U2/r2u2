from __future__ import annotations
from dataclasses import dataclass
from enum import Enum
from struct import Struct as CStruct
from typing import Any, Optional, Union, cast
from c2po import cpt, log, types, command, scq, atomics

# See the documentation of the 'struct' package for info:
# https://docs.python.org/3/library/struct.html

ENDIAN = "<" # Little Endian

def check_sizes():
    mem_ref_size = CStruct("I").size
    if mem_ref_size != 4:
        log.warning(
            f"MLTL memory reference is 32-bit by default, but platform specifies {mem_ref_size} bytes",
        )

class EngineTag(Enum):
    NA = 0  # Null instruction tag - acts as ENDSEQ
    SY = 1  # System commands - reserved for monitor control
    CG = 2  # Immediate Configuration Directive
    TL = 4  # MLTL Temporal logic engine
    BZ = 5  # Booleanizer

    def __str__(self) -> str:
        return self.name

class BZOperator(Enum):
    NONE = 0b000000
    ILOAD = 0b000001
    FLOAD = 0b000010
    ICONST = 0b000011
    FCONST = 0b000100
    STORE = 0b000101
    BWNEG = 0b000110
    BWAND = 0b000111
    BWOR = 0b001000
    BWXOR = 0b001001
    IEQ = 0b001010
    FEQ = 0b001011
    INEQ = 0b001100
    FNEQ = 0b001101
    IGT = 0b001110
    FGT = 0b001111
    IGTE = 0b010000
    FGTE = 0b010001
    ILT = 0b010010
    FLT = 0b010011
    ILTE = 0b010100
    FLTE = 0b010101
    INEG = 0b010110
    FNEG = 0b010111
    IADD = 0b011000
    FADD = 0b011001
    ISUB = 0b011010
    FSUB = 0b011011
    IMUL = 0b011100
    FMUL = 0b011101
    IDIV = 0b011110
    FDIV = 0b011111
    MOD = 0b100000
    IPOW  = 0b100001
    FPOW  = 0b100010
    ISQRT = 0b100011
    FSQRT = 0b100100
    IABS = 0b100101
    FABS = 0b100110
    PREV = 0b100111
    TS = 0b101000

    def is_constant(self) -> bool:
        return self is BZOperator.ICONST or self is BZOperator.FCONST

    def is_load(self) -> bool:
        return self is BZOperator.ILOAD or self is BZOperator.FLOAD

    def __str__(self) -> str:
        return self.name.lower()


# (OperatorType, Is integer variant) |-> BZOperator
BZ_OPERATOR_MAP: dict[tuple[cpt.OperatorKind, bool], BZOperator] = {
    (cpt.OperatorKind.BITWISE_NEGATE, True): BZOperator.BWNEG,
    (cpt.OperatorKind.BITWISE_AND, True): BZOperator.BWAND,
    (cpt.OperatorKind.BITWISE_OR, True): BZOperator.BWOR,
    (cpt.OperatorKind.BITWISE_XOR, True): BZOperator.BWXOR,
    (cpt.OperatorKind.ARITHMETIC_ADD, True): BZOperator.IADD,
    (cpt.OperatorKind.ARITHMETIC_ADD, False): BZOperator.FADD,
    (cpt.OperatorKind.ARITHMETIC_SUBTRACT, True): BZOperator.ISUB,
    (cpt.OperatorKind.ARITHMETIC_SUBTRACT, False): BZOperator.FSUB,
    (cpt.OperatorKind.ARITHMETIC_MULTIPLY, True): BZOperator.IMUL,
    (cpt.OperatorKind.ARITHMETIC_MULTIPLY, False): BZOperator.FMUL,
    (cpt.OperatorKind.ARITHMETIC_DIVIDE, True): BZOperator.IDIV,
    (cpt.OperatorKind.ARITHMETIC_DIVIDE, False): BZOperator.FDIV,
    (cpt.OperatorKind.ARITHMETIC_MODULO, True): BZOperator.MOD,
    (cpt.OperatorKind.ARITHMETIC_POWER, True): BZOperator.IPOW,
    (cpt.OperatorKind.ARITHMETIC_POWER, False): BZOperator.FPOW,
    (cpt.OperatorKind.ARITHMETIC_SQRT, True): BZOperator.ISQRT,
    (cpt.OperatorKind.ARITHMETIC_SQRT, False): BZOperator.FSQRT,
    (cpt.OperatorKind.ARITHMETIC_ABS, True): BZOperator.IABS,
    (cpt.OperatorKind.ARITHMETIC_ABS, False): BZOperator.FABS,
    (cpt.OperatorKind.PREVIOUS, True): BZOperator.PREV,
    (cpt.OperatorKind.PREVIOUS, False): BZOperator.PREV,
    (cpt.OperatorKind.EQUAL, True): BZOperator.IEQ,
    (cpt.OperatorKind.EQUAL, False): BZOperator.FEQ,
    (cpt.OperatorKind.NOT_EQUAL, True): BZOperator.INEQ,
    (cpt.OperatorKind.NOT_EQUAL, False): BZOperator.FNEQ,
    (cpt.OperatorKind.GREATER_THAN, True): BZOperator.IGT,
    (cpt.OperatorKind.GREATER_THAN, False): BZOperator.FGT,
    (cpt.OperatorKind.GREATER_THAN_OR_EQUAL, True): BZOperator.IGTE,
    (cpt.OperatorKind.GREATER_THAN_OR_EQUAL, False): BZOperator.FGTE,
    (cpt.OperatorKind.LESS_THAN, True): BZOperator.ILT,
    (cpt.OperatorKind.LESS_THAN, False): BZOperator.FLT,
    (cpt.OperatorKind.LESS_THAN_OR_EQUAL, True): BZOperator.ILTE,
    (cpt.OperatorKind.LESS_THAN_OR_EQUAL, False): BZOperator.FLTE,
}


class ATRelOp(Enum):
    EQ = 0b000
    NEQ = 0b001
    LT = 0b010
    LEQ = 0b011
    GT = 0b100
    GEQ = 0b101
    NONE = 0b111

    def __str__(self) -> str:
        return self.name.lower()

AT_REL_OP_MAP = {
    cpt.OperatorKind.EQUAL: ATRelOp.EQ,
    cpt.OperatorKind.NOT_EQUAL: ATRelOp.NEQ,
    cpt.OperatorKind.LESS_THAN: ATRelOp.LT,
    cpt.OperatorKind.LESS_THAN_OR_EQUAL: ATRelOp.LEQ,
    cpt.OperatorKind.GREATER_THAN: ATRelOp.GT,
    cpt.OperatorKind.GREATER_THAN_OR_EQUAL: ATRelOp.GEQ,
}

class ATFilter(Enum):
    NONE = 0b0000
    BOOL = 0b0001
    INT = 0b0010
    FLOAT = 0b0011
    FORMULA = 0b0100
    # EXACTLY_ONE_OF = 0b1000
    # NONE_OF        = 0b1001
    # ALL_OF         = 0b1010

    def __str__(self) -> str:
        return self.name.lower()

AT_FILTER_MAP = {
    types.BoolType: ATFilter.BOOL,
    types.IntType: ATFilter.INT,
    types.FloatType: ATFilter.FLOAT,
}

class TLOperandType(Enum):
    DIRECT = 0b01
    ATOMIC = 0b00
    SUBFORMULA = 0b10
    NONE = 0b11

class FTOperator(Enum):
    # See monitors/c/src/engines/mltl.h
    NOP = 0b11111
    CONFIG = 0b11110
    LOAD = 0b11101
    RETURN = 0b11100
    EVENTUALLY = 0b11011
    GLOBAL = 0b11010
    UNTIL = 0b11001
    RELEASE = 0b11000
    NOT = 0b10111
    AND = 0b10110
    OR = 0b10101
    IMPLIES = 0b10100
    EQUIV = 0b10000
    XOR = 0b10001

    def is_temporal(self) -> bool:
        return (
            self is FTOperator.GLOBAL or self is FTOperator.UNTIL or
            self is FTOperator.EVENTUALLY or self is FTOperator.RELEASE
        )

    def is_load(self) -> bool:
        return self is FTOperator.LOAD

    def __str__(self) -> str:
        return self.name.lower()

FT_OPERATOR_MAP = {
    cpt.OperatorKind.GLOBAL: FTOperator.GLOBAL,
    cpt.OperatorKind.FUTURE: FTOperator.EVENTUALLY,
    cpt.OperatorKind.UNTIL: FTOperator.UNTIL,
    cpt.OperatorKind.RELEASE: FTOperator.RELEASE,
    cpt.OperatorKind.LOGICAL_NEGATE: FTOperator.NOT,
    cpt.OperatorKind.LOGICAL_AND: FTOperator.AND,
    cpt.OperatorKind.LOGICAL_OR: FTOperator.OR,
    cpt.OperatorKind.LOGICAL_IMPLIES: FTOperator.IMPLIES,
    cpt.OperatorKind.LOGICAL_EQUIV: FTOperator.EQUIV,
    cpt.OperatorKind.LOGICAL_XOR: FTOperator.XOR,
}

class PTOperator(Enum):
    NOP = 0b11111
    CONFIG = 0b11110
    LOAD = 0b11101
    RETURN = 0b11100
    ONCE = 0b01011
    HIST = 0b01010
    SINCE = 0b01001
    TRIGGER = 0b01000
    NOT = 0b10111
    AND = 0b10110
    OR = 0b10101
    IMPLIES = 0b10100
    EQUIV = 0b10000
    XOR = 0b10001

    def is_temporal(self) -> bool:
        return (
            self == PTOperator.ONCE
            or self == PTOperator.HIST
            or self == PTOperator.SINCE
            or self == PTOperator.TRIGGER
        )

    def is_load(self) -> bool:
        return self is PTOperator.LOAD

    def __str__(self) -> str:
        return self.name.lower()

PT_OPERATOR_MAP = {
    cpt.OperatorKind.ONCE: PTOperator.ONCE,
    cpt.OperatorKind.HISTORICAL: PTOperator.HIST,
    cpt.OperatorKind.SINCE: PTOperator.SINCE,
    cpt.OperatorKind.TRIGGER: PTOperator.TRIGGER,
    cpt.OperatorKind.LOGICAL_NEGATE: PTOperator.NOT,
    cpt.OperatorKind.LOGICAL_AND: PTOperator.AND,
    cpt.OperatorKind.LOGICAL_OR: PTOperator.OR,
    cpt.OperatorKind.LOGICAL_IMPLIES: PTOperator.IMPLIES,
    cpt.OperatorKind.LOGICAL_EQUIV: PTOperator.EQUIV,
    cpt.OperatorKind.LOGICAL_XOR: PTOperator.XOR,
    Any: PTOperator.NOP,
}

Operator = Union[FTOperator, PTOperator, BZOperator]
TLOperator = Union[FTOperator, PTOperator]

class CGType(Enum):
    SCQ = 0
    TEMP = 1

    def __str__(self) -> str:
        return self.name

class AliasType(Enum):
    FORMULA = "F"
    CONTRACT = "C"

    def __str__(self) -> str:
        return self.name

class FieldType(Enum):
    ENGINE_TAG = 0
    INSTR_SIZE = 1
    BZ_ID = 2
    BZ_OPERATOR = 3
    BZ_OPERAND_ID = 5
    BZ_OPERAND_INT = 6
    BZ_OPERAND_FLOAT = 7
    AT_VALUE = 8
    AT_SIGNAL = 9
    # AT_VALUE_BOOL    = 8
    # AT_VALUE_SIG     = 9
    # AT_VALUE_INT     = 10
    # AT_VALUE_FLOAT   = 11
    AT_REL_OP = 12
    AT_FILTER = 13
    AT_ID = 14
    AT_COMPARE_VALUE_IS_SIGNAL = 15
    TL_ID = 16
    TL_OPERATOR = 17
    TL_OPERAND_TYPE = 18
    TL_OPERAND_VALUE = 19

field_format_str_map = {
    FieldType.ENGINE_TAG: "B",
    FieldType.INSTR_SIZE: "B",
    FieldType.BZ_ID: "I",
    FieldType.BZ_OPERAND_ID: "Ixxxx", # TODO: These are hand-coded but should be computed from types.IntType.width
    FieldType.BZ_OPERAND_INT: "ixxxx", # TODO: These are hand-coded but should be computed from types.IntType.width   
    FieldType.BZ_OPERAND_FLOAT: "d", # TODO: This is hand-coded but should be computed from types.FloatType.width
    FieldType.BZ_OPERATOR: "B",
    FieldType.AT_VALUE: "8s",
    # FieldType.AT_VALUE_BOOL:    "?xxxxxxx",
    FieldType.AT_SIGNAL: "B",
    # FieldType.AT_VALUE_INT:     "q",
    # FieldType.AT_VALUE_FLOAT:   "d",
    FieldType.AT_REL_OP: "i",
    FieldType.AT_FILTER: "i",
    FieldType.AT_ID: "B",
    FieldType.AT_COMPARE_VALUE_IS_SIGNAL: "B",
    FieldType.TL_ID: "I",
    FieldType.TL_OPERATOR: "B",
    FieldType.TL_OPERAND_TYPE: "B",
    FieldType.TL_OPERAND_VALUE: "I",
}

@dataclass
class BZInstruction:
    engine_tag: EngineTag
    id: int
    operator: BZOperator
    operand1: Union[None, int, float]
    operand2: int

    def __str__(self) -> str:
        field_strs: list[str] = []

        field_strs.append(f"{self.engine_tag.name}")
        field_strs.append(f"b{self.id:<2}")
        field_strs.append(f"{self.operator:6}")
        if self.operand1 is not None:
            field_strs.append(f"{self.operand1}")
        if self.operand2 is not None:
            field_strs.append(f"{self.operand2}")

        return " ".join(field_strs)

@dataclass
class TLInstruction:
    engine_tag: EngineTag
    id: int
    operator: TLOperator
    operand1_type: TLOperandType
    operand1_value: Any
    operand2_type: TLOperandType
    operand2_value: Any

    def __str__(self) -> str:
        field_strs: list[str] = []

        field_strs.append(f"{self.engine_tag.name}")
        field_strs.append(f"n{self.id:<2}")
        field_strs.append(f"{self.operator:6}")

        if self.operand1_type == TLOperandType.DIRECT:
            field_strs.append(f"{self.operand1_value}")
        elif self.operand1_type == TLOperandType.ATOMIC:
            field_strs.append(f"a{self.operand1_value}")
        elif self.operand1_type == TLOperandType.SUBFORMULA:
            field_strs.append(f"n{self.operand1_value}")

        if self.operand2_type == TLOperandType.DIRECT:
            field_strs.append(f"{self.operand2_value}")
        elif self.operand2_type == TLOperandType.ATOMIC:
            field_strs.append(f"a{self.operand2_value}")
        elif self.operand2_type == TLOperandType.SUBFORMULA:
            field_strs.append(f"n{self.operand2_value}")

        return " ".join(field_strs)

@dataclass
class CGInstruction:
    engine_tag: EngineTag
    type: CGType
    instruction: TLInstruction

    def __str__(self) -> str:
        field_strs: list[str] = [f"{self.engine_tag.name}"]
        field_strs.append(f"{self.instruction.engine_tag}")
        field_strs.append(f"{self.type:3}")
        if self.type == CGType.SCQ:
            field_strs.append(f"q{self.instruction.id}")
            field_strs.append(f"|{self.instruction.operand1_value}|")
        elif self.type == CGType.TEMP:
            field_strs.append(f"q{self.instruction.id}")
            field_strs.append(f"[{self.instruction.operand1_value}, "
                              f"{self.instruction.operand2_value}]")
        else:
            field_strs.append(f"n{self.instruction.operand1_value:<2}")
            field_strs.append(f"{self.instruction.id}")
        return " ".join(field_strs)
@dataclass
class AliasInstruction:
    type: AliasType
    symbol: str
    args: list[str]

    def __str__(self) -> str:
        return f"{self.type.value} {self.symbol} {' '.join(self.args)}"

Instruction = Union[BZInstruction, TLInstruction, CGInstruction]

def gen_bz_instruction(
    expr: cpt.Expression,
    context: cpt.Context,
    instructions: dict[cpt.Expression, BZInstruction],
) -> BZInstruction:
    log.debug(1, f"generating bz instruction for {expr}")
    bzid = len(instructions)

    if isinstance(expr, cpt.Signal):
        operand1 = expr.signal_id
        operand2 = 0
        if types.is_integer_type(expr.type):
            operator = BZOperator.ILOAD
        else:
            operator = BZOperator.FLOAD

    elif isinstance(expr, cpt.Constant) and types.is_integer_type(expr.type):
        operand1 = expr.value
        operand2 = 0
        operator = BZOperator.ICONST
    elif isinstance(expr, cpt.Constant):
        operand1 = expr.value
        operand2 = 0
        operator = BZOperator.FCONST
    elif isinstance(expr, cpt.CurrentTimestamp):
        operand1 = 0
        operand2 = 0
        operator = BZOperator.TS
    elif isinstance(expr, cpt.Atomic):
        operand1 = instructions[expr.children[0]].id
        operand2 = 0 if expr not in context.atomic_id_map else context.atomic_id_map[expr]
        operator = BZOperator.STORE
    elif len(expr.children) == 1:
        operand1 = instructions[expr.children[0]].id
        operand2 = 0

        is_int_operator = types.is_integer_type(expr.type)
        expr = cast(cpt.Operator, expr)

        # ARITHMETIC_NEGATE has no entry in BZ_OPERATOR_MAP
        if expr.operator is cpt.OperatorKind.ARITHMETIC_NEGATE:
            operator = BZOperator.INEG if is_int_operator else BZOperator.FNEG
        else:
            operator = BZ_OPERATOR_MAP[(expr.operator, is_int_operator)]
    elif len(expr.children) == 2:
        operand1 = instructions[expr.children[0]].id
        operand2 = instructions[expr.children[1]].id

        if cpt.is_relational_operator(expr):
            is_int_operator = types.is_integer_type(expr.children[0].type)
        else:
            is_int_operator = types.is_integer_type(expr.type)

        expr = cast(cpt.Operator, expr)
        operator = BZ_OPERATOR_MAP[(expr.operator, is_int_operator)]
    else:
        operand1 = 0
        operand2 = 0

        is_int_operator = types.is_integer_type(expr.type)
        expr = cast(cpt.Operator, expr)
        operator = BZ_OPERATOR_MAP[(expr.operator, is_int_operator)]

    bz_instr = BZInstruction(
        EngineTag.BZ,
        bzid,
        operator,
        operand1,
        operand2,
    )

    log.debug(1, str(bz_instr))

    return bz_instr


def gen_tl_operand(
    operand: Optional[cpt.Expression], instructions: dict[cpt.Expression, TLInstruction]
) -> tuple[TLOperandType, Any]:
    if isinstance(operand, cpt.Constant):
        operand_type = TLOperandType.DIRECT
        operand_value = operand.value
    elif operand in instructions:
        operand_type = TLOperandType.SUBFORMULA
        operand_value = instructions[cast(cpt.Expression, operand)].id
    else:
        operand_type = TLOperandType.NONE
        operand_value = 0

    return (operand_type, operand_value)


def gen_ft_instruction(
    expr: cpt.Expression, instructions: dict[cpt.Expression, TLInstruction]
) -> Optional[TLInstruction]:
    log.debug(1, f"generating ft instruction for {expr}")
    ftid = len(instructions)

    if isinstance(expr, cpt.Formula):
        # Special case: if formula is a constant, report error
        if isinstance(expr.get_expr(), cpt.Constant):
            log.error(f"found constant formula '{expr}', this is not supported")
            return None

        operand1_type, operand1_value = (
            TLOperandType.SUBFORMULA,
            instructions[expr.get_expr()].id,
        )
        operand2_type, operand2_value = (TLOperandType.DIRECT, expr.formula_number)
        operator = FTOperator.RETURN
    elif len(expr.children) == 0:
        operand1_type, operand1_value = gen_tl_operand(None, instructions)
        operand2_type, operand2_value = gen_tl_operand(None, instructions)

        expr = cast(cpt.Operator, expr)
        operator = FT_OPERATOR_MAP[expr.operator]
    elif len(expr.children) == 1:
        operand1_type, operand1_value = gen_tl_operand(expr.children[0], instructions)
        operand2_type, operand2_value = gen_tl_operand(None, instructions)

        expr = cast(cpt.Operator, expr)
        operator = FT_OPERATOR_MAP[expr.operator]
    elif len(expr.children) == 2:
        operand1_type, operand1_value = gen_tl_operand(expr.children[0], instructions)
        operand2_type, operand2_value = gen_tl_operand(expr.children[1], instructions)

        expr = cast(cpt.Operator, expr)
        operator = FT_OPERATOR_MAP[expr.operator]
    else:
        log.error(
            "trying to assemble operator with more than 2 arguments, did you run multi_operators_to_binary?\n\t"
            f"{expr}"
        )
        return None

    ft_instr = TLInstruction(
        EngineTag.TL,
        ftid,
        operator,
        operand1_type,
        operand1_value,
        operand2_type,
        operand2_value,
    )

    log.debug(1, str(ft_instr))

    return ft_instr


def gen_pt_instruction(
    expr: cpt.Expression, instructions: dict[cpt.Expression, TLInstruction], offset: int
) -> Optional[TLInstruction]:
    log.debug(1, f"generating pt instruction for {expr}")
    ptid = len(instructions)

    if isinstance(expr, cpt.Formula):
        operand1_type, operand1_value = (
            TLOperandType.SUBFORMULA,
            instructions[expr.get_expr()].id,
        )
        operand2_type, operand2_value = (TLOperandType.DIRECT, expr.formula_number)
        operator = PTOperator.RETURN
    elif len(expr.children) == 0:
        operand1_type, operand1_value = gen_tl_operand(None, instructions)
        operand2_type, operand2_value = gen_tl_operand(None, instructions)

        expr = cast(cpt.Operator, expr)
        operator = PT_OPERATOR_MAP[expr.operator]
    elif len(expr.children) == 1:
        operand1_type, operand1_value = gen_tl_operand(expr.children[0], instructions)
        operand2_type, operand2_value = gen_tl_operand(None, instructions)

        expr = cast(cpt.Operator, expr)
        operator = PT_OPERATOR_MAP[expr.operator]
    elif len(expr.children) == 2:
        operand1_type, operand1_value = gen_tl_operand(expr.children[0], instructions)
        operand2_type, operand2_value = gen_tl_operand(expr.children[1], instructions)

        expr = cast(cpt.Operator, expr)
        operator = PT_OPERATOR_MAP[expr.operator]
    else:
        log.error(
            "trying to assemble operator with more than 2 arguments, did you enable an optimization incompatible with R2U2?\n\t"
            f"{expr}"
        )
        return None

    pt_instr = TLInstruction(
        EngineTag.TL,
        ptid + offset,
        operator,
        operand1_type,
        operand1_value,
        operand2_type,
        operand2_value,
    )

    log.debug(1, str(pt_instr))

    return pt_instr


def gen_ft_scq_instructions(
    expr: cpt.Expression, instructions: dict[cpt.Expression, TLInstruction]
) -> list[CGInstruction]:
    # Propositional operators only need simple queues
    if not isinstance(expr, cpt.TemporalOperator):
        cg_scq = CGInstruction(
            EngineTag.CG,
            CGType.SCQ,
            TLInstruction(
                EngineTag.TL,
                instructions[expr].id,
                FTOperator.CONFIG,
                TLOperandType.ATOMIC,
                expr.scq[1] - expr.scq[0],
                TLOperandType.NONE,
                0,
            ),
        )
        log.debug(1, f"Generating: {expr}\n\t" f"{cg_scq}")
        return [cg_scq]

    # Temporal operators need to reserve queue length for temporal parameter
    # blocks, and emit an additional configuration instruction
    cg_scq = CGInstruction(
        EngineTag.CG,
        CGType.SCQ,
        TLInstruction(
            EngineTag.TL,
            instructions[expr].id,
            FTOperator.CONFIG,
            TLOperandType.ATOMIC,
            (expr.scq[1] - expr.scq[0]),
            TLOperandType.ATOMIC, #signals that its a temporal operator
            0,
        ),
    )

    cg_temp = CGInstruction(
        EngineTag.CG,
        CGType.TEMP,
        TLInstruction(
            EngineTag.TL,
            instructions[expr].id,
            FTOperator.CONFIG,
            TLOperandType.SUBFORMULA,
            expr.interval.lb,
            TLOperandType.SUBFORMULA,
            expr.interval.ub,
        ),
    )

    log.debug(
        1, f"Generating: {expr}\n\t" f"{cg_scq}\n\t" f"{cg_temp}"
    )

    return [cg_scq, cg_temp]


def gen_pt_scq_instructions(
    expr: cpt.Expression, instructions: dict[cpt.Expression, TLInstruction]
) -> list[CGInstruction]:
    # Propositional operators only need simple queues
    if not isinstance(expr, cpt.TemporalOperator):
        cg_scq = CGInstruction(
            EngineTag.CG,
            CGType.SCQ,
            TLInstruction(
                EngineTag.TL,
                instructions[expr].id,
                PTOperator.CONFIG,
                TLOperandType.ATOMIC,
                (expr.scq[1] - expr.scq[0]),
                TLOperandType.NONE,
                0,
            ),
        )
        log.debug(1, f"Generating: {expr}\n\t" f"{cg_scq}")
        return [cg_scq]

    # Temporal operators need to reserve queue length for temporal parameter
    # blocks, and emit an additional configuration instruction
    cg_scq = CGInstruction(
        EngineTag.CG,
        CGType.SCQ,
        TLInstruction(
            EngineTag.TL,
            instructions[expr].id,
            PTOperator.CONFIG,
            TLOperandType.ATOMIC,
            (expr.scq[1] - expr.scq[0]),
            TLOperandType.ATOMIC, #signals that its a temporal operator
            0,
        ),
    )

    cg_temp = CGInstruction(
        EngineTag.CG,
        CGType.TEMP,
        TLInstruction(
            EngineTag.TL,
            instructions[expr].id,
            PTOperator.CONFIG,
            TLOperandType.SUBFORMULA,
            expr.interval.lb,
            TLOperandType.SUBFORMULA,
            expr.interval.ub,
        ),
    )

    log.debug(
        1, f"Generating: {expr}\n\t" f"{cg_scq}\n\t" f"{cg_temp}"
    )

    return [cg_scq, cg_temp]

def gen_assembly(program: cpt.Program, context: cpt.Context) -> Optional[list[Instruction]]:
    bz_instructions: dict[cpt.Expression, BZInstruction] = {}
    ft_instructions: dict[cpt.Expression, TLInstruction] = {}
    pt_instructions: dict[cpt.Expression, TLInstruction] = {}
    cg_instructions: dict[cpt.Expression, list[CGInstruction]] = {}

    # For tracking scq usage across FT and PT
    ft_scqs: int = 0

    # Atomic nodes in the FT and PT sets may share an ID (structurally equal expressions, see
    # `compute_atomics`), but FT and PT never share nodes. Only the first atomic storing each ID gets
    # BZ instructions: skip the BZ nodes reachable only from the others, which would compute (and
    # store) the same values again.
    stored_aids: set[int] = set()
    bz_kept: set[int] = set()
    bz_skipped: set[int] = set()
    for spec_set in (program.ft_spec_set, program.pt_spec_set):
        for expr in cpt.postorder(spec_set, context):
            if not isinstance(expr, cpt.Atomic) or expr not in context.atomic_id_map:
                continue
            aid = context.atomic_id_map[expr]
            subtree = {id(node) for node in cpt.postorder(expr, context)}
            if aid in stored_aids:
                bz_skipped |= subtree
            else:
                stored_aids.add(aid)
                bz_kept |= subtree
    bz_skipped -= bz_kept

    log.debug(1, f"generating assembly for program:\n{program}")

    for expr in cpt.postorder(program.ft_spec_set, context):
        if expr == program.ft_spec_set:
            continue

        if expr in context.atomic_id_map:
            ftid = len(ft_instructions)
            ft_instructions[expr] = TLInstruction(
                EngineTag.TL,
                ftid,
                FTOperator.LOAD,
                TLOperandType.ATOMIC,
                context.atomic_id_map[expr],
                TLOperandType.NONE,
                0,
            )

            cg_instructions[expr] = gen_ft_scq_instructions(expr, ft_instructions)
            ft_scqs += 1

        # Special case for bool -- TL ops directly embed bool literals in their operands,
        # so if this is a bool literal with only TL parents we should skip.
        # TODO: Is there a case where a bool is used by the BZ engine? As in when this is ever not true for a bool?
        if isinstance(expr, cpt.Constant) and expr.has_only_tl_parents():
            continue

        if expr.engine == types.R2U2Engine.BOOLEANIZER:
            if id(expr) in bz_skipped:
                continue
            bz_instructions[expr] = gen_bz_instruction(expr, context, bz_instructions)
        elif expr.engine == types.R2U2Engine.TEMPORAL_LOGIC:
            new_ft_instruction = gen_ft_instruction(expr, ft_instructions)
            if not new_ft_instruction:
                return None
            ft_instructions[expr] = new_ft_instruction
            cg_instructions[expr] = gen_ft_scq_instructions(expr, ft_instructions)
            ft_scqs += 1

    for expr in cpt.postorder(program.pt_spec_set, context):
        if expr == program.pt_spec_set:
            continue

        if expr in context.atomic_id_map:
            ptid = len(pt_instructions)
            pt_instructions[expr] = TLInstruction(
                EngineTag.TL,
                ptid + ft_scqs,
                PTOperator.LOAD,
                TLOperandType.ATOMIC,
                context.atomic_id_map[expr],
                TLOperandType.NONE,
                0,
            )
            log.debug(1, f"Generating: {expr}\n\t" f"{pt_instructions[expr]}")
            cg_instructions[expr] = gen_pt_scq_instructions(expr, pt_instructions)

        # Special case for bool -- TL ops directly embed bool literals in their operands,
        # so if this is a bool literal with only TL parents we should skip.
        # TODO: Is there a case where a bool is used by the BZ engine? As in when this is ever not true for a bool?
        if isinstance(expr, cpt.Constant) and expr.has_only_tl_parents():
            continue

        if expr.engine == types.R2U2Engine.BOOLEANIZER:
            if id(expr) in bz_skipped:
                continue
            bz_instructions[expr] = gen_bz_instruction(expr, context, bz_instructions)
        elif expr.engine == types.R2U2Engine.TEMPORAL_LOGIC:
            new_pt_instruction = gen_pt_instruction(expr, pt_instructions, ft_scqs)
            if not new_pt_instruction:
                return None
            pt_instructions[expr] = new_pt_instruction
            cg_instructions[expr] = gen_pt_scq_instructions(expr, pt_instructions)

    # Move all PREV booleanizer instructions to the end (i.e., always update the 'previous' 
    # value after current iteration)
    for key in list(bz_instructions):
        if bz_instructions[key].operator is BZOperator.PREV:
            bz_instructions[key] = bz_instructions.pop(key)

    # Move all CG TEMP instructions to the end (i.e., always completely configure the SCQ size
    # for all SCQ's before configuring temporal metadata)
    cg_instructions_ordered = [cg_instr for cg_instrs in cg_instructions.values() for cg_instr in cg_instrs]
    idx = 0
    end_of_instructions = len(cg_instructions_ordered)
    while idx < end_of_instructions:
        if cg_instructions_ordered[idx].type is CGType.TEMP:
            cg_instructions_ordered.append(cg_instructions_ordered.pop(idx))
            end_of_instructions -= 1
        else:
            idx += 1

    context.stats.asm_num_instructions = len(bz_instructions) + len(ft_instructions) + len(pt_instructions) + len(cg_instructions_ordered)
    context.stats.asm_num_bz_instructions = len(bz_instructions)
    context.stats.asm_num_tl_instructions = len(ft_instructions) + len(pt_instructions)
    context.stats.asm_num_tl_temporal_instructions = len([i for i in cg_instructions_ordered if isinstance(i, CGInstruction) and i.type == CGType.TEMP])
    context.stats.asm_num_signals = len(context.signals)
    # Count distinct atomic IDs in use: the map may hold several nodes with one ID (e.g., FT and PT
    # copies of a signal) and entries for nodes no longer in the program
    context.stats.asm_num_atomics = len({
        context.atomic_id_map[expr] for expr in program.postorder(context) if expr in context.atomic_id_map
    })
    context.stats.asm_num_cg_instructions = len(cg_instructions_ordered)
    context.stats.asm_num_scq_instructions = len([i for i in cg_instructions_ordered if isinstance(i, CGInstruction) and i.type == CGType.SCQ])

    return (
        list(bz_instructions.values())
        + list(ft_instructions.values())
        + list(pt_instructions.values())
        + cg_instructions_ordered
    )

def pack_bz_instruction(
    instruction: BZInstruction,
    format_strs: dict[FieldType, str],
) -> bytes:
    log.debug(
        1,
        f"packing bz instruction: {instruction}\n\t"
        f"{format_strs[FieldType.ENGINE_TAG]:2} "
        f"{format_strs[FieldType.BZ_OPERAND_FLOAT] if isinstance(instruction.operand1, float) else (format_strs[FieldType.BZ_OPERAND_INT] if (instruction.operator is BZOperator.ICONST) else format_strs[FieldType.BZ_OPERAND_ID])} "
        f"{format_strs[FieldType.BZ_ID]:2} "
        f"{format_strs[FieldType.BZ_ID]:2} "
        f"{format_strs[FieldType.BZ_OPERATOR]:2} "
        f"\n\t"
        f"{instruction.engine_tag.value:<2} "
        f"{instruction.operand1:<5} "
        f"{instruction.operand2:<2} "
        f"{instruction.id:<2} "
        f"{instruction.operator.value:<2} ",
    )

    binary = bytes()

    format_str = ENDIAN
    format_str += (
        format_strs[FieldType.BZ_OPERAND_FLOAT]
        if isinstance(instruction.operand1, float)
        else format_strs[FieldType.BZ_OPERAND_INT]
        if instruction.operator is BZOperator.ICONST
        else format_strs[FieldType.BZ_OPERAND_ID]
    )
    format_str += (
        format_strs[FieldType.BZ_ID]
    )
    format_str += format_strs[FieldType.BZ_ID]
    format_str += format_strs[FieldType.BZ_OPERATOR]

    engine_tag_binary = CStruct(f"{ENDIAN}{format_strs[FieldType.ENGINE_TAG]}").pack(
        instruction.engine_tag.value
    )

    binary = engine_tag_binary + CStruct(format_str).pack(
        instruction.operand1,
        instruction.operand2,
        instruction.id,
        instruction.operator.value,
    )

    return binary


def pack_tl_instruction(
    instruction: TLInstruction,
    format_strs: dict[FieldType, str],
) -> bytes:
    log.debug(
        1,
        f"packing tl instruction: {instruction}\n\t"
        f"{format_strs[FieldType.ENGINE_TAG]:2} "
        f"{format_strs[FieldType.TL_OPERAND_VALUE]:4} "
        f"{format_strs[FieldType.TL_OPERAND_VALUE]:4} "
        f"{format_strs[FieldType.TL_ID]:4} "
        f"{format_strs[FieldType.TL_OPERAND_TYPE]:2} "
        f"{format_strs[FieldType.TL_OPERAND_TYPE]:2} "
        f"{format_strs[FieldType.TL_OPERATOR]:2}"
        f"\n\t"
        f"{instruction.engine_tag.value:<2} "
        f"{instruction.operand1_value:<4} "
        f"{instruction.operand2_value:<4} "
        f"{instruction.id:<4} "
        f"{instruction.operand1_type.value:<2} "
        f"{instruction.operand2_type.value:<2} "
        f"{instruction.operator.value:<2}",
    )

    binary = bytes()

    format_str = ENDIAN
    format_str += format_strs[FieldType.TL_OPERAND_VALUE]
    format_str += format_strs[FieldType.TL_OPERAND_VALUE]
    format_str += format_strs[FieldType.TL_ID]
    format_str += format_strs[FieldType.TL_OPERAND_TYPE]
    format_str += format_strs[FieldType.TL_OPERAND_TYPE]
    format_str += format_strs[FieldType.TL_OPERATOR]

    engine_tag_binary = CStruct(f"{ENDIAN}{format_strs[FieldType.ENGINE_TAG]}").pack(
        instruction.engine_tag.value
    )

    binary = engine_tag_binary + CStruct(format_str).pack(
        instruction.operand1_value,
        instruction.operand2_value,
        instruction.id,
        instruction.operand1_type.value,
        instruction.operand2_type.value,
        instruction.operator.value,
    )

    return binary


def pack_cg_instruction(
    instruction: CGInstruction, 
    format_strs: dict[FieldType, str]
) -> bytes:
    log.debug(
        1,
        f"packing cg instruction: {instruction}\n\t"
        f"{format_strs[FieldType.ENGINE_TAG]:<2}"
        f"\n\t"
        f"{instruction.engine_tag.value:<2}",
    )

    binary = bytes()

    format_str = ENDIAN
    format_str += format_strs[FieldType.ENGINE_TAG]

    binary += CStruct(format_str).pack(instruction.engine_tag.value)

    binary += pack_tl_instruction(instruction.instruction, format_strs)

    return binary


def pack_instruction(
    instruction: Instruction,
    format_strs: dict[FieldType, str],
) -> bytes:
    if isinstance(instruction, BZInstruction):
        binary = pack_bz_instruction(instruction, format_strs)
    elif isinstance(instruction, TLInstruction):
        binary = pack_tl_instruction(instruction, format_strs)
    elif isinstance(instruction, CGInstruction):
        binary = pack_cg_instruction(instruction, format_strs)
    else:
        log.error(f"invalid instruction type ({type(instruction)}).")
        binary = bytes()

    binary_len = CStruct(f"{ENDIAN}B").pack(len(binary) + 1)
    return binary_len + binary


def pack_aliases(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> tuple[list[AliasInstruction], bytes]:
    """
    `options` is a dictionary of options for the assembly.
    - `aux`: Whether to include aux data (e.g., contract status and specification naming)

    Returns a tuple of (list of AliasInstructions, bytes)
    - The list of AliasInstructions to be packed
    - The bytes of the packed AliasInstructions
    """
    aliases: list[AliasInstruction] = []
    binary = bytes()

    for spec in program.get_specs():
        if isinstance(spec, cpt.Contract):
            log.internal(f"contract found during assembly: {spec}")
            return ([], bytes())
        elif not isinstance(spec, cpt.Formula):
            return ([], bytes())

        if options["aux"] and len(spec.symbol) > 50:
            log.error(
                f"specification identifier name '{spec.symbol}' is too long, please choose a shorter name (limit 50 characters)", 
                spec.loc,
            )
            return ([], bytes())

        alias = AliasInstruction(AliasType.FORMULA, spec.symbol, [str(spec.formula_number)])
        aliases.append(alias)
        binary += str(alias).encode("ascii") + b"\x00"

        log.debug(1, f"packing formula alias instruction: {alias}")

    for label, contract in context.contracts.items():
        alias = AliasInstruction(AliasType.CONTRACT, label, [str(f) for f in contract.formula_numbers])
        aliases.append(alias)
        binary += str(alias).encode("ascii") + b"\x00"

        log.debug(1, f"packing contract alias instruction: {alias}")

    return (aliases, binary)

def assemble(
    program: cpt.Program, context: cpt.Context, options: dict[str, Any]
) -> command.ReturnCode:
    """
    Assemble a program into a binary.
    
    `options` is a dictionary of options for the assembly.
    - `binary-filename`: The filename to write the binary to
    - `assembly-filename`: The filename to write the assembly to
    - `print`: Whether to print the assembly to the console
    - `aux`: Whether to include aux data (e.g., contract status and specification naming)
    """
    check_sizes()

    if not cpt.has_no_extended_operators(program, context):
        log.warning(
            "program contains extended operators (xor, ->, F, G, O, H), this may cause issues depending on the target R2U2 version."
            "Try running remove_extended_operators to convert them to binary operators.", 
            program.loc,
        )

    assembly = gen_assembly(program, context)

    if not assembly:
        return command.ReturnCode.ASSEMBLY_ERROR

    binary = bytes()
    binary_header = (
        f"C2PO Version 4.2.4 for R2U2 V4.2.4 - BOM: {ENDIAN}".encode("ascii") + b"\x00"
    )
    binary += CStruct("B").pack(len(binary_header) + 1) + binary_header

    for instr in assembly:
        binary += pack_instruction(instr, field_format_str_map)

    binary += b"\x00"

    if options["aux"]:
        (aliases, binary_aliases) = pack_aliases(program, context, options)
        assembly += aliases
        binary += binary_aliases
    else:
        binary += b"\x00"

    binary += b"\x00"

    if options["assembly_filename"]:
        with open(options["assembly_filename"], "w") as f:
            f.write("\n".join([str(i) for i in assembly]))
    
    if options["print"]:
        print("\n".join([str(i) for i in assembly]))

    with open(options["binary_filename"], "wb") as f:
        f.write(binary)

    context.assembly = assembly
    context.binary = binary

    return command.ReturnCode.SUCCESS

unsafe_assemble_command = command.Command(
    name="unsafe_assemble",
    description="Assemble a program into a binary. Does not compute atomics or SCQ sizes beforehand. Use at your own risk, will fail if atomics or SCQ sizes are not computed or were computed before the program was modified.",
    options=[
        {
            "name": "binary-filename",
            "description": "The filename to write the binary to",
            "required": True,
            "type": str,
            "default": None,
            "choices": None,
        },
        {
            "name": "assembly-filename",
            "description": "The filename to write the assembly to",
            "required": False,
            "type": str,
            "default": None,
            "choices": None,
        },
        {
            "name": "print",
            "description": "Print the assembly to the console",
            "required": False,
            "type": bool,
            "default": False,
            "choices": None,
        },
        {
            "name": "aux",
            "description": "Enable aux data (e.g., contract status and specification naming)",
            "required": False,
            "type": bool,
            "default": True,
            "choices": None,
        }
    ],
    func=assemble,
    guards=[
        command.VALID_PROGRAM,
        command.VALID_SIGNAL_MAPPING,
        command.WELL_TYPED,
        command.DESUGARED,
        command.VALID_SCQ_SIZES,
        command.COMPUTED_ATOMICS,
        command.ONLY_BINARY_OPERATORS,
        # command.NO_EXTENDED_OPERATORS,
        command.ATOMIC_CONSISTENT_SIGNAL_MAPPING,
    ],
)
command.CommandRegistry.register(unsafe_assemble_command)

assemble_command = command.CompositeCommand(
    name="assemble",
    description="Assemble a program into a binary. Computes atomics and SCQ sizes beforehand.",
    commands=[
        atomics.compute_atomics_command,
        scq.compute_scq_sizes_command,
        unsafe_assemble_command,
    ],
    guards=[],
)
command.CommandRegistry.register(assemble_command)

def compute_bounds(program: cpt.Program, context: cpt.Context) -> dict[str, tuple[Union[int, float], str, str]]:
    """
    Computes values for bounds file. Returns a dictionary of bounds, their descriptions, and the language they target. 
    The language targets are "c" for C and "rust" for Rust or "c rust" for both.
    """
    assembly = context.assembly
    num_bz = len([i for i in assembly if isinstance(i, BZInstruction)])
    num_tl = len([i for i in assembly if isinstance(i, TLInstruction)])
    num_temporal_instructions = len([i for i in assembly if isinstance(i, CGInstruction) and i.type == CGType.TEMP])
    num_aliases = len([i for i in assembly if isinstance(i, AliasInstruction)])
    num_aliases_bytes = sum([
        (len(i.symbol)) for i in assembly if isinstance(i, AliasInstruction)
    ])
    max_signal_id = max(context.signal_mapping.values(), default=-1) + 1
    # The monitor indexes its atomic buffer by atomic ID, so the bound is one past the largest ID
    # in use (not the number of IDs, since some IDs may be skipped)
    max_atomic_id = max(
        (context.atomic_id_map[expr] for expr in program.postorder(context) if expr in context.atomic_id_map),
        default=-1,
    ) + 1
    if not context.enable_booleanizer:
        # Without the booleanizer, signals are loaded directly into the atomic buffer at their
        # signal index, including signals the specification does not use
        max_atomic_id = max(max_atomic_id, max_signal_id)
    total_scq_size = sum([
        (i.instruction.operand1_value if i.type == CGType.SCQ else 0) for i in assembly if isinstance(i, CGInstruction)
    ])

    return {
        "R2U2_MAX_AUX_BYTES": (
            num_aliases_bytes + num_aliases, # each alias string + null terminator
            "Size of string arena, in bytes, for auxiliary output. Only reserved if R2U2_AUX_STRING_SPECS feature is enabled.",
            "c"
        ),  
        "R2U2_MAX_OUTPUT_VERDICTS": (
            # TODO: This is currently just an estimate
            2 * len([i for i in program.get_specs() if isinstance(i, cpt.Formula)]), 
            "Maximum number of output verdicts that can be returned at a single timestamp",
            "rust"
        ),  
        "R2U2_MAX_OUTPUT_CONTRACTS": (
            # TODO: This is currently just an estimate
            2 * len([i for i in context.contracts.items()]), 
            "Maximum number of output contract statuses that can be returned at a single timestamp (only utilized when aux_string_specs feature is enabled)",
            "rust"
        ),  
        "R2U2_AUX_MAX_FORMULAS": (
            len([i for i in program.get_specs() if isinstance(i, cpt.Formula)]),
            "Maximum number of formulas being monitored. Only reserved if R2U2_AUX_STRING_SPECS feature is enabled.",
            "c rust"
        ),
        "R2U2_AUX_MAX_CONTRACTS": (
            len([i for i in context.contracts.items()]),
            "Maximum number of assume-guarantee contracts being monitored. Only reserved if R2U2_AUX_STRING_SPECS feature is enabled.",
            "c rust"
        ),
        "R2U2_MAX_SIGNALS": (
            max_signal_id if context.enable_booleanizer else 0,
            "Maximum number of input signals",
            "c rust"
        ),
        "R2U2_MAX_ATOMICS": (
            max_atomic_id,
            "Maximum number of Booleans passed from the frontend (from the booleanizer or directly loaded atomics) to the temporal logic engine",
            "c rust"
        ),
        "R2U2_MAX_BZ_INSTRUCTIONS": (
            num_bz,
            "Maximum number of booleanizer instructions. Reserved for the booleanizer engine.",
            "c rust"
        ),
        "R2U2_MAX_TL_INSTRUCTIONS": (
            num_tl,
            "Maximum number of temporal logic instructions. Reserved for the temporal logic engine.",
            "c rust"
        ),
        "R2U2_MAX_TEMPORAL_OPERATORS": (
            num_temporal_instructions,
            "Maximum number of temporal operators (i.e., F,G,U,R,O,H,T,S)",
            "c"
        ),
        "R2U2_MAX_QUEUE_SLOTS": (
            total_scq_size,
            "Maximum number of SCQ slots for both future-time and past-time reasoning",
            "c rust"
        ),
        "R2U2_FLOAT_EPSILON": (
            0.00001,
            "Error value used for float comparisons",
            "c"
        ),
    }

# C bounds used as array lengths by the C monitor, which must be at least 1
C_ARRAY_LENGTH_BOUNDS = [
    "R2U2_MAX_AUX_BYTES",
    "R2U2_AUX_MAX_FORMULAS",
    "R2U2_AUX_MAX_CONTRACTS",
    "R2U2_MAX_SIGNALS",
    "R2U2_MAX_ATOMICS",
    "R2U2_MAX_BZ_INSTRUCTIONS",
    "R2U2_MAX_TL_INSTRUCTIONS",
    "R2U2_MAX_QUEUE_SLOTS",
]

def write_bounds_c(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Computes values for C `bounds.h` file and writes to file.
    
    `options` is a dictionary of options for the bounds file.
    - `filename`: The filename to write the bounds file to
    - `print`: Whether to print the bounds file to the console
    """
    bounds = compute_bounds(program, context)

    # The C monitor uses these as array lengths (see `R2U2_DEFAULT_MONITOR` in monitor.h). C
    # forbids zero-size arrays, and with GCC a zero here silently breaks the monitor's
    # initialization, so clamp to 1. (Rust allows zero-length arrays; its bounds are not clamped.)
    for key in C_ARRAY_LENGTH_BOUNDS:
        value, description, target = bounds[key]
        bounds[key] = (max(value, 1), description, target)

    contents =  "#ifndef R2U2_BOUNDS_H\n"
    contents += "#define R2U2_BOUNDS_H\n"
    contents += "\n".join(
        [
            f"// {description}\n"
            f"#define {key} {value:{'F' if type(value) is float else ''}}\n"
            for key, (value, description, target) in bounds.items()
            if "c" in target
        ]
    )
    contents += "\n#endif\n"

    with open(options["filename"], "w") as f:
        f.write(contents)
        
    if options["print"]:
        print(contents)

    return command.ReturnCode.SUCCESS

write_bounds_c_command = command.Command(
    name="write_bounds_c",
    description="Write bounds file for C",
    options=[
        {
            "name": "filename",
            "description": "The filename to write the bounds file to",
            "required": True,
            "type": str,
            "default": None,
            "choices": None
        },
        {
            "name": "print",
            "description": "Print the bounds file to the console",
            "required": False,
            "type": bool,
            "default": False,
            "choices": None
        },
    ],
    func=write_bounds_c,
    guards=[command.ASSEMBLED],
)
command.CommandRegistry.register(write_bounds_c_command)

def write_bounds_rust(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> command.ReturnCode:
    """
    Computes values for rust `config.toml` file and writes to file.
    
    `options` is a dictionary of options for the bounds file.
    - `filename`: The filename to write the bounds file to
    - `print`: Whether to print the bounds file to the console
    """
    bounds = compute_bounds(program, context)

    contents =  "[env]\n"
    contents += "\n".join(
        [
            f'# {description}\n'
            f'{key} = {{ value = "{value}", force = true }}\n'
            for key, (value, description, target) in bounds.items()
            if "rust" in target
        ]
    )
    contents += "\n"

    with open(options["filename"], "w") as f:
        f.write(contents)
        
    if options["print"]:
        print(contents)

    return command.ReturnCode.SUCCESS

write_bounds_rust_command = command.Command(
    name="write_bounds_rust",
    description="Write bounds file for rust",
    options=[
        {
            "name": "filename",
            "description": "The filename to write the bounds file to",
            "required": True,
            "type": str,
            "default": None,
            "choices": None
        },
        {
            "name": "print",
            "description": "Print the bounds file to the console",
            "required": False,
            "type": bool,
            "default": False,
            "choices": None
        },
    ],
    func=write_bounds_rust,  
    guards=[command.ASSEMBLED],
)
command.CommandRegistry.register(write_bounds_rust_command)
