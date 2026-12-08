#type: ignore
from __future__ import annotations
from typing import Optional, Any
from c2po import sly
from c2po import types, cpt, log, command, util

class C2POLexer(sly.Lexer):

    tokens = { KW_STRUCT, KW_ENUM, KW_INPUT, KW_DEFINE, KW_FTSPEC, KW_PTSPEC,
               KW_FOREACH, KW_FORSOME, KW_FOREXACTLY, KW_FORATLEAST, KW_FORATMOST, KW_TIMESTAMP,
               TL_GLOBAL, TL_FUTURE, TL_HIST, TL_ONCE, TL_UNTIL, TL_RELEASE, TL_SINCE, TL_TRIGGER, TL_MISSION_TIME, TL_TRUE, TL_FALSE,
               LOG_NEG, LOG_AND, LOG_OR, LOG_IMPL, LOG_IFF, LOG_XOR,
               BW_NEG, BW_AND, BW_OR, BW_XOR, BW_SHIFT_LEFT, BW_SHIFT_RIGHT,
               REL_EQ, REL_NEQ, REL_GTE, REL_LTE, REL_GT, REL_LT,
               ARITH_ADD, ARITH_SUB, ARITH_MUL, ARITH_DIV, ARITH_MOD, ARITH_POW, ARITH_SQRT, ARITH_ABS, PREV, #ARITH_PM,
               ASSIGN, CONTRACT_ASSIGN, SYMBOL, DECIMAL, NUMERAL, SEMI, COLON, DOT, DDOT, COMMA, #QUEST,
               LBRACK, RBRACK, LBRACE, RBRACE, LPAREN, RPAREN }

    # String containing ignored characters between tokens
    ignore = " \t"
    ignore_comment = r"--.*"
    ignore_newline = r"\n+"

    REL_NEQ = r"!=|≠" # longer tokens must come first
    DECIMAL   = r"-?\d*\.\d+"
    NUMERAL     = r"-?[1-9][0-9]*|0"

    # Propositional logic ops/literals
    LOG_NEG  = r"!|¬"
    LOG_AND  = r"&&|∧"
    LOG_OR   = r"\|\||∨"
    LOG_IMPL = r"->|→"
    LOG_IFF  = r"<->|↔"

    # Bitwise ops
    BW_NEG          = r"~"
    BW_AND          = r"&" 
    BW_OR           = r"\|" 
    BW_XOR          = r"\^" 
    BW_SHIFT_LEFT   = r"<<"
    BW_SHIFT_RIGHT  = r">>"

    # Relational ops
    REL_EQ  = r"=="
    REL_GTE = r">=|≥"
    REL_LTE = r"<=|≤" 
    REL_GT  = r">"
    REL_LT  = r"<"

    # Arithmetic ops
    ARITH_ADD   = r"\+"
    ARITH_SUB   = r"-"
    ARITH_MUL   = r"\*|•|⋅"
    ARITH_DIV   = r"/|÷"
    ARITH_MOD   = r"%"
    # ARITH_PM    = r"\+/-|±"

    # Others
    PREV = r'prev'
    CONTRACT_ASSIGN = r"=>"
    ASSIGN  = r":="
    SYMBOL  = r"[a-zA-Z_][a-zA-Z0-9_]*"
    # QUEST   = r"\?"
    SEMI    = r";"
    COLON   = r":"
    DDOT     = r"\.\."
    DOT     = r"\."
    COMMA   = r","
    LBRACK  = r"\["
    RBRACK  = r"\]"
    LBRACE  = r"\{"
    RBRACE  = r"\}"
    LPAREN  = r"\("
    RPAREN  = r"\)"

    # Keywords
    SYMBOL["STRUCT"]     = KW_STRUCT
    SYMBOL["ENUM"]       = KW_ENUM
    SYMBOL["INPUT"]      = KW_INPUT
    SYMBOL["DEFINE"]     = KW_DEFINE
    SYMBOL["FTSPEC"]     = KW_FTSPEC
    SYMBOL["PTSPEC"]     = KW_PTSPEC
    SYMBOL["foreach"]    = KW_FOREACH
    SYMBOL["forsome"]    = KW_FORSOME
    SYMBOL["forexactly"] = KW_FOREXACTLY
    SYMBOL["foratleast"] = KW_FORATLEAST
    SYMBOL["foratmost"]  = KW_FORATMOST
    SYMBOL["TAU"]  = KW_TIMESTAMP
    SYMBOL["pow"]  = ARITH_POW
    SYMBOL["sqrt"] = ARITH_SQRT
    SYMBOL["abs"]  = ARITH_ABS
    SYMBOL["xor"]  = LOG_XOR
    SYMBOL['G'] = TL_GLOBAL
    SYMBOL['F'] = TL_FUTURE
    SYMBOL['H'] = TL_HIST
    SYMBOL['O'] = TL_ONCE
    SYMBOL['U'] = TL_UNTIL
    SYMBOL['R'] = TL_RELEASE
    SYMBOL['S'] = TL_SINCE
    SYMBOL['T'] = TL_TRIGGER
    SYMBOL['M'] = TL_MISSION_TIME
    SYMBOL["true"] = TL_TRUE
    SYMBOL["false"] = TL_FALSE

    def __init__(self, filename: str):
        super().__init__()
        self.filename = filename
        self.status = True

    # Extra action for newlines
    def ignore_newline(self, t):
        self.lineno += t.value.count("\n")

    def error(self, t):
        self.status = False
        log.error(f"illegal character '{t.value[0]}'", log.FileLocation(self.filename, self.lineno))
        self.index += 1


class C2POParser(sly.Parser):
    tokens = C2POLexer.tokens

    # Using C operator precedence as a guide
    precedence = (
        ("left", LOG_IMPL, LOG_XOR, LOG_IFF),
        ("left", LOG_OR),
        ("left", LOG_AND),
        ("left", TL_UNTIL, TL_RELEASE, TL_SINCE, TL_TRIGGER),
        ("left", TL_GLOBAL, TL_FUTURE, TL_HIST, TL_ONCE),
        ("left", BW_OR),
        ("left", BW_XOR),
        ("left", BW_AND),
        ("left", REL_EQ, REL_NEQ),
        ("left", REL_GT, REL_LT, REL_GTE, REL_LTE),
        ("left", BW_SHIFT_LEFT, BW_SHIFT_RIGHT),
        ("left", ARITH_ADD, ARITH_SUB),
        ("left", ARITH_MUL, ARITH_DIV, ARITH_MOD, ARITH_POW),
        ("right", LOG_NEG, BW_NEG, UNARY_ARITH_SUB),
        ("right", LPAREN, DOT, ARITH_SQRT, ARITH_ABS, PREV, LBRACK)
    )

    def __init__(self, filename: str, mission_time: int) :
        super().__init__()
        self.filename = filename
        self.mission_time = mission_time
        self.spec_num: int = 0
        self.literals = {}
        self.status = True

    def error(self, token):
        self.status = False
        lineno = getattr(token, "lineno", 0)
        if token:
            log.error(f"syntax error, unexpected token='{token.value}'", 
                      log.FileLocation(self.filename, lineno)
            )
        else:
            log.error(f"syntax error, token is 'None' (EOF)",
                      log.FileLocation(self.filename, lineno)
            )
        # Abort immediately: SLY panic-mode recovery can loop forever on some
        # inputs (notably malformed ENUM bodies).
        raise SyntaxError("c2po parse aborted after syntax error")

    def fresh_label(self) -> str:
        # TODO: Change this to a more compact name
        return f"__f{self.spec_num}__"

    @_("section ft_spec_section")
    def section(self, p):
        return p[0] + [p[1]]

    @_("section pt_spec_section")
    def section(self, p):
        return p[0] + [p[1]]

    @_("section struct_section")
    def section(self, p):
        return p[0] + [p[1]]
    
    @_("section enum_section")
    def section(self, p):
        return p[0] + [p[1]]

    @_("section input_section")
    def section(self, p):
        return p[0] + [p[1]]

    @_("section define_section")
    def section(self, p):
        return p[0] + [p[1]]

    @_("")
    def section(self, p):
        return []

    @_("KW_STRUCT struct struct_list")
    def struct_section(self, p):
        return cpt.StructSection(log.FileLocation(self.filename, p.lineno), [p[1]] + p[2])

    @_("struct_list struct")
    def struct_list(self, p):
        return p[0] + [p[1]]

    @_("")
    def struct_list(self, p):
        return []

    @_("SYMBOL COLON LBRACE variable_declaration_list RBRACE SEMI")
    def struct(self, p):
        members = []
        for typed_vars in p[3]:
            (ln, variables, type) = typed_vars
            member_decl = cpt.VariableDeclaration(ln, variables, type)
            members.append(member_decl)
            # (ln, variables, type) = typed_vars
            # for v in variables:
            #     members[v] = type

        return cpt.StructDefinition(log.FileLocation(self.filename, p.lineno), p[0], members)
    
    @_("KW_ENUM enum enum_list")
    def enum_section(self, p):
        return cpt.EnumSection(log.FileLocation(self.filename, p.lineno), [p[1]] + p[2])

    @_("enum_list enum")
    def enum_list(self, p):
        return p[0] + [p[1]]

    @_("")
    def enum_list(self, p):
        return []

    @_("SYMBOL COLON LBRACE enum_declaration_list enum_declaration_last RBRACE SEMI")
    def enum(self, p):
        members = []
        index = 0
        for var in p[3]+[p[4]]:
            (ln, variable, value) = var
            if value is None:
                value = cpt.Constant(log.FileLocation(self.filename, p.lineno), int(index))
                index += 1
            member_def = cpt.Definition(ln, variable, value)
            members.append(member_def)

        return cpt.EnumDefinition(log.FileLocation(self.filename, p.lineno), p[0], members)
    
    @_("enum_declaration_list enum_declaration")
    def enum_declaration_list(self, p):
        return p[0] + [p[1]]

    @_("")
    def enum_declaration_list(self, p):
        return []

    @_("SYMBOL COLON expr COMMA")
    def enum_declaration(self, p):
        return (log.FileLocation(self.filename, p.lineno), p[0], p[2])
    
    @_("SYMBOL COLON expr")
    def enum_declaration_last(self, p):
        return (log.FileLocation(self.filename, p.lineno), p[0], p[2])
    
    @_("SYMBOL COMMA")
    def enum_declaration(self, p):
        return (log.FileLocation(self.filename, p.lineno), p[0], None)
    
    @_("SYMBOL")
    def enum_declaration_last(self, p):
        return (log.FileLocation(self.filename, p.lineno), p[0], None)

    @_("KW_INPUT variable_declaration variable_declaration_list")
    def input_section(self, p):
        var_decl_list = [p[1]] + p[2]

        signal_declarations = []
        for typed_vars in var_decl_list:
            (ln, variables, type) = typed_vars
            signal_decl = cpt.VariableDeclaration(ln, variables, type)
            signal_declarations.append(signal_decl)

            if isinstance(type, types.ArrayType):
                continue

            for var in variables:
                self.literals[var] = cpt.Signal

        return cpt.InputSection(log.FileLocation(self.filename, p.lineno), signal_declarations)

    @_("variable_declaration_list variable_declaration")
    def variable_declaration_list(self, p):
        return p[0] + [p[1]]

    @_("")
    def variable_declaration_list(self, p):
        return []

    @_("SYMBOL symbol_list COLON type SEMI")
    def variable_declaration(self, p):
        return (log.FileLocation(self.filename, p.lineno), [p[0]]+p[1], p[3])

    @_("symbol_list COMMA SYMBOL")
    def symbol_list(self, p):
        return p[0] + [p[2]]

    @_("")
    def symbol_list(self, p):
        return []

    # Non-parameterized type
    @_("SYMBOL")
    def type(self, p):
        if p[0] == "bool":
            return types.BoolType()
        elif p[0] == "int":
            return types.IntType()
        elif p[0] == "float":
            return types.FloatType()
        else:
            return types.StructType(p[0])
    
    # Array type
    @_("type LBRACK RBRACK")
    def type(self, p):
        return types.ArrayType(p[0])
    
    # Array type
    @_("type LBRACK NUMERAL RBRACK")
    def type(self, p):
        size = int(p[2])
        if size < 0:
            log.error(
                f"Array sizes must be greater than zero (found '{size}')", 
                log.FileLocation(self.filename, p.lineno)
            )
            self.status = False
        return types.ArrayType(p[0], size=size)

    @_("KW_DEFINE definition definition_list")
    def define_section(self, p):
        return cpt.DefineSection(log.FileLocation(self.filename, p.lineno), [p[1]] + p[2])

    @_("definition_list definition")
    def definition_list(self, p):
        return p[0] + [p[1]]

    @_("")
    def definition_list(self, p):
        return []

    @_("SYMBOL ASSIGN expr SEMI")
    def definition(self, p):
        return cpt.Definition(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    # Future-time specification section
    @_("KW_FTSPEC spec spec_list")
    def ft_spec_section(self, p):
        return cpt.FutureTimeSpecSection(log.FileLocation(self.filename, p.lineno), [p[1]] + p[2])

    # Past-time specification section
    @_("KW_PTSPEC spec spec_list")
    def pt_spec_section(self, p):
        return cpt.PastTimeSpecSection(log.FileLocation(self.filename, p.lineno), [p[1]] + p[2])

    @_("spec_list spec")
    def spec_list(self, p):
        return p[0] + [p[1]]

    @_("")
    def spec_list(self, p):
        return []

    # Basic specification
    @_("expr SEMI")
    def spec(self, p):
        formula = cpt.Formula(log.FileLocation(self.filename, p.lineno), self.fresh_label(), self.spec_num, p[0])
        self.spec_num += 1
        return formula

    # Labeled specification
    @_("SYMBOL COLON expr SEMI")
    def spec(self, p):
        formula =  cpt.Formula(log.FileLocation(self.filename, p.lineno), p[0], self.spec_num, p[2])
        self.spec_num += 1
        return formula

    # Contract
    @_("SYMBOL COLON expr CONTRACT_ASSIGN expr SEMI")
    def spec(self, p):
        contract = cpt.Contract(
            log.FileLocation(self.filename, p.lineno), 
            p[0], 
            self.spec_num, 
            self.spec_num+1, 
            self.spec_num+2, 
            p[2], 
            p[4]
        )
        self.spec_num += 3
        return contract

    @_("expr_list COMMA expr")
    def expr_list(self, p):
        p[0].append(p[2])
        return p[0]

    @_("")
    def expr_list(self, p):
        return []

    # Array expression
    @_("LBRACE expr expr_list RBRACE")
    def expr(self, p):
        return cpt.ArrayExpression(log.FileLocation(self.filename, p.lineno), [p[1]] + p[2])

    # Empty array expression
    @_("LBRACE RBRACE")
    def expr(self, p):
        return cpt.ArrayExpression(log.FileLocation(self.filename, p.lineno), [])

    # Parameterized set aggregation expression
    @_("KW_FOREXACTLY LPAREN SYMBOL COLON expr COMMA expr RPAREN LPAREN expr RPAREN")
    def expr(self, p):
        boundvar = cpt.Variable(log.FileLocation(self.filename, p.lineno), p[2])
        return cpt.SetAggregation.ForExactly(log.FileLocation(self.filename, p.lineno), boundvar, p[4], p[6], p[9])

    @_("KW_FORATLEAST LPAREN SYMBOL COLON expr COMMA expr RPAREN LPAREN expr RPAREN")
    def expr(self, p):
        boundvar = cpt.Variable(log.FileLocation(self.filename, p.lineno), p[2])
        return cpt.SetAggregation.ForAtLeast(log.FileLocation(self.filename, p.lineno), boundvar, p[4], p[6], p[9])

    @_("KW_FORATMOST LPAREN SYMBOL COLON expr COMMA expr RPAREN LPAREN expr RPAREN")
    def expr(self, p):
        boundvar = cpt.Variable(log.FileLocation(self.filename, p.lineno), p[2])
        return cpt.SetAggregation.ForAtMost(log.FileLocation(self.filename, p.lineno), boundvar, p[4], p[6], p[9])

    # Set aggregation expression
    @_("KW_FOREACH LPAREN SYMBOL COLON expr RPAREN LPAREN expr RPAREN")
    def expr(self, p):
        boundvar = cpt.Variable(log.FileLocation(self.filename, p.lineno), p[2])
        return cpt.SetAggregation.ForEach(log.FileLocation(self.filename, p.lineno), boundvar, p[4], p[7])

    @_("KW_FORSOME LPAREN SYMBOL COLON expr RPAREN LPAREN expr RPAREN")
    def expr(self, p):
        boundvar = cpt.Variable(log.FileLocation(self.filename, p.lineno), p[2])
        return cpt.SetAggregation.ForSome(log.FileLocation(self.filename, p.lineno), boundvar, p[4], p[7])

    # Function/struct constructor expression nonempty arguments
    @_("SYMBOL LPAREN expr expr_list RPAREN")
    def expr(self, p):
        p[3].insert(0, p[2])
        return cpt.FunctionCall(log.FileLocation(self.filename, p.lineno), p[0], p[3])

    # Function/struct constructor expression empty arguments
    @_("SYMBOL LPAREN RPAREN")
    def expr(self, p):
        return cpt.FunctionCall(log.FileLocation(self.filename, p.lineno), p[0], [])

    # Struct member access
    @_("expr DOT SYMBOL")
    def expr(self, p):
        return cpt.StructAccess(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    # Array member access
    @_("expr LBRACK NUMERAL RBRACK")
    def expr(self, p):
        return cpt.ArrayIndex(log.FileLocation(self.filename, p.lineno), p[0], int(p[2]))
    
    # Array slice access
    @_("expr LBRACK NUMERAL DDOT NUMERAL RBRACK")
    def expr(self, p):
        return cpt.ArraySlice(log.FileLocation(self.filename, p.lineno), p[0], int(p[2]), int(p[4]))

    # Unary expressions
    @_("LOG_NEG expr")
    def expr(self, p):
        return cpt.Operator.LogicalNegate(log.FileLocation(self.filename, p.lineno), p[1])

    @_("BW_NEG expr")
    def expr(self, p):
        return cpt.Operator.BitwiseNegate(log.FileLocation(self.filename, p.lineno), p[1])

    @_("ARITH_SUB expr %prec UNARY_ARITH_SUB")
    def expr(self, p):
        return cpt.Operator.ArithmeticNegate(log.FileLocation(self.filename, p.lineno), p[1])
    
    @_("ARITH_SQRT LPAREN expr RPAREN")
    def expr(self, p):
        return cpt.Operator.ArithmeticSqrt(log.FileLocation(self.filename, p.lineno), p[2])
    
    @_("ARITH_ABS LPAREN expr RPAREN")
    def expr(self, p):
        return cpt.Operator.ArithmeticAbs(log.FileLocation(self.filename, p.lineno), p[2])
        
    @_("PREV LPAREN expr COMMA expr RPAREN")
    def expr(self, p):
        return cpt.Operator.PreviousFunction(log.FileLocation(self.filename, p.lineno), p[2], p[4])

    # Binary expressions
    @_("expr LOG_XOR expr")
    def expr(self, p):
        return cpt.Operator.LogicalXor(log.FileLocation(self.filename, p.lineno), [p[0], p[2]])
    
    @_("expr LOG_IMPL expr")
    def expr(self, p):
        return cpt.Operator.LogicalImplies(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr LOG_IFF expr")
    def expr(self, p):
        return cpt.Operator.LogicalIff(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr LOG_OR expr")
    def expr(self, p):
        return cpt.Operator.LogicalOr(log.FileLocation(self.filename, p.lineno), [p[0], p[2]])

    @_("expr LOG_AND expr")
    def expr(self, p):
        return cpt.Operator.LogicalAnd(log.FileLocation(self.filename, p.lineno), [p[0], p[2]])

    @_("expr BW_OR expr")
    def expr(self, p):
        return cpt.Operator.BitwiseOr(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr BW_XOR expr")
    def expr(self, p):
        return cpt.Operator.BitwiseXor(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr BW_AND expr")
    def expr(self, p):
        return cpt.Operator.BitwiseAnd(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr REL_EQ expr")
    def expr(self, p):
        return cpt.Operator.Equal(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr REL_NEQ expr")
    def expr(self, p):
        return cpt.Operator.NotEqual(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr REL_GT expr")
    def expr(self, p):
        return cpt.Operator.GreaterThan(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr REL_LT expr")
    def expr(self, p):
        return cpt.Operator.LessThan(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr REL_GTE expr")
    def expr(self, p):
        return cpt.Operator.GreaterThanOrEqual(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr REL_LTE expr")
    def expr(self, p):
        return cpt.Operator.LessThanOrEqual(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr BW_SHIFT_LEFT expr")
    def expr(self, p):
        return cpt.Operator.ShiftLeft(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr BW_SHIFT_RIGHT expr")
    def expr(self, p):
        return cpt.Operator.ShiftRight(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr ARITH_ADD expr")
    def expr(self, p):
        return cpt.Operator.ArithmeticAdd(log.FileLocation(self.filename, p.lineno), [p[0], p[2]])

    @_("expr ARITH_SUB expr")
    def expr(self, p):
        return cpt.Operator.ArithmeticSubtract(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr ARITH_MUL expr")
    def expr(self, p):
        return cpt.Operator.ArithmeticMultiply(log.FileLocation(self.filename, p.lineno), [p[0], p[2]])

    @_("expr ARITH_DIV expr")
    def expr(self, p):
        return cpt.Operator.ArithmeticDivide(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    @_("expr ARITH_MOD expr")
    def expr(self, p):
        return cpt.Operator.ArithmeticModulo(log.FileLocation(self.filename, p.lineno), p[0], p[2])
    
    @_("expr ARITH_POW expr")
    def expr(self, p):
        return cpt.Operator.ArithmeticPower(log.FileLocation(self.filename, p.lineno), p[0], p[2])

    # Unary temporal expressions
    @_("TL_GLOBAL interval expr")
    def expr(self, p):
        return cpt.TemporalOperator.Global(log.FileLocation(self.filename, p.lineno), p[1].lb, p[1].ub, p[2])

    @_("TL_FUTURE interval expr")
    def expr(self, p):
        return cpt.TemporalOperator.Future(log.FileLocation(self.filename, p.lineno), p[1].lb, p[1].ub, p[2])

    @_("TL_HIST interval expr")
    def expr(self, p):
        return cpt.TemporalOperator.Historical(log.FileLocation(self.filename, p.lineno), p[1].lb, p[1].ub, p[2])

    @_("TL_ONCE interval expr")
    def expr(self, p):
        return cpt.TemporalOperator.Once(log.FileLocation(self.filename, p.lineno),  p[1].lb, p[1].ub, p[2])

    # Binary temporal expressions
    @_("expr TL_UNTIL interval expr")
    def expr(self, p):
        return cpt.TemporalOperator.Until(log.FileLocation(self.filename, p.lineno), p[2].lb, p[2].ub, p[0], p[3])

    @_("expr TL_RELEASE interval expr")
    def expr(self, p):
        return cpt.TemporalOperator.Release(log.FileLocation(self.filename, p.lineno), p[2].lb, p[2].ub, p[0], p[3])

    @_("expr TL_SINCE interval expr")
    def expr(self, p):
        return cpt.TemporalOperator.Since(log.FileLocation(self.filename, p.lineno), p[2].lb, p[2].ub, p[0], p[3])
    
    @_("expr TL_TRIGGER interval expr")
    def expr(self, p):
        return cpt.TemporalOperator.Trigger(log.FileLocation(self.filename, p.lineno), p[2].lb, p[2].ub, p[0], p[3])

    # Parentheses
    @_("LPAREN expr RPAREN")
    def expr(self, p):
        return p[1]

    # Symbol
    @_("TL_TRUE")
    def expr(self, p):
        return cpt.Constant(log.FileLocation(self.filename, p.lineno), True)

    # Symbol
    @_("TL_FALSE")
    def expr(self, p):
        return cpt.Constant(log.FileLocation(self.filename, p.lineno), False)

    # Symbol
    @_("SYMBOL")
    def expr(self, p):
        if p[0] in self.literals:
            if self.literals[p[0]] is cpt.Signal:
                return cpt.Signal(log.FileLocation(self.filename, p.lineno), p[0], types.NoType())
        return cpt.Variable(log.FileLocation(self.filename, p.lineno), p[0])

    @_("KW_TIMESTAMP")
    def expr(self, p):
        return cpt.CurrentTimestamp(log.FileLocation(self.filename, p.lineno))

    # Integer
    @_("NUMERAL")
    def expr(self, p):
        return cpt.Constant(log.FileLocation(self.filename, p.lineno), int(p[0]))

    # Float
    @_("DECIMAL")
    def expr(self, p):
        return cpt.Constant(log.FileLocation(self.filename, p.lineno), float(p[0]))
        
    # Shorthand interval
    @_("LBRACK bound RBRACK")
    def interval(self, p):
        return cpt.ConcreteInterval(0, p[1])

    # Standard interval
    @_("LBRACK bound COMMA bound RBRACK")
    def interval(self, p):
        return cpt.ConcreteInterval(p[1], p[3])

    @_("NUMERAL")
    def bound(self, p):
        num = int(p[0])
        if int(p[0]) < 0:
            log.error(
                f"interval bounds must be greater than zero (found '{num}')", 
                log.FileLocation(self.filename, p.lineno)
            )
            self.status = False
        return num

    @_("TL_MISSION_TIME")
    def bound(self, p):
        if self.mission_time < 0:
            log.error(
                f"mission time used but not set. Set using the 'set_mission_time' command or the '--mission-time' option.", 
                log.FileLocation(self.filename, p.lineno)
            )
            self.status = False
        return self.mission_time


def parse_expression(
    expression: str, context: cpt.Context, filename: str = "<constraint>"
) -> Optional[cpt.Expression]:
    """Parse a standalone C2PO expression string using signals from `context`.

    The expression is wrapped in a temporary FTSPEC so the existing grammar can
    be reused. Signal names already present in `context.signals` are registered
    as literals so they parse as `Signal` nodes.
    """
    lexer: C2POLexer = C2POLexer(filename)
    parser: C2POParser = C2POParser(filename, context.mission_time)

    # Only register bare identifiers; array element names like `x[0]` are not
    # valid SYMBOL tokens and are accessed via indexing of the parent signal.
    for sig in context.signals:
        if "[" not in sig:
            parser.literals[sig] = cpt.Signal

    source = f"FTSPEC\n    {expression};\n"
    try:
        sections: list[cpt.C2POSection] = parser.parse(lexer.tokenize(source))
    except SyntaxError:
        return None

    if not parser.status or not lexer.status:
        return None

    if not sections:
        log.error("failed to parse expression", log.FileLocation(filename, 1))
        return None

    program = cpt.Program(0, sections)
    specs = program.get_specs()
    if not specs or not isinstance(specs[0], cpt.Formula):
        log.error("failed to parse expression", log.FileLocation(filename, 1))
        return None

    return specs[0].get_expr()


def parse_c2po(context: cpt.Context, options: dict[str, Any]) -> Optional[cpt.Program]:
    """Parse contents of input and returns corresponding program.
    
    `options` is a dictionary containing the following key:
        - `filename`: The path to the C2PO input file

    Returns:
        A C2PO program on success, else returns None.
    """
    contents = util.read_file(options["filename"])
    if contents is None:
        return None
        
    context.clear() 
    context.set_spec_filename(options["filename"])

    lexer: C2POLexer = C2POLexer(options["filename"])
    parser: C2POParser = C2POParser(options["filename"], context.mission_time)
    try:
        sections: list[cpt.C2POSection] = parser.parse(lexer.tokenize(contents))
    except SyntaxError:
        return None

    if not parser.status or not lexer.status:
        return None

    return cpt.Program(0, sections)

parse_c2po_command = command.Command(
    name="parse_c2po",
    description="Parse a C2PO input file and return a program",
    options=[
        {
            "name": "filename",
            "description": "The path to the C2PO input file",
            "required": True,
            "type": str,
            "default": None,
            "choices": None,
        },
        {
            "name": "mission-time",
            "description": "The mission time",
            "required": False,
            "type": int,
            "default": -1,
            "choices": None,
        }
    ],
    func=lambda program, context, options: parse_c2po(context, options),
    guards=[],
)
command.CommandRegistry.register(parse_c2po_command)
