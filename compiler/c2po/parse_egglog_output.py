#type: ignore
from __future__ import annotations
from typing import Optional

from c2po import sly
from c2po import types, cpt, log

class EgglogOutputLexer(sly.Lexer):
    tokens = { 
        # Operators
        OP_IMPLIES, OP_NOT, OP_AND, OP_OR, OP_EQUIV,
        # Temporal operators (only future-time operators from MLTL datatype)
        OP_FUTURE, OP_GLOBAL, OP_UNTIL, OP_RELEASE,
        # Keywords
        KW_VAR, KW_INTERVAL, KW_BOOL,
        # Literals
        STRING, NUMERAL, BOOL_TRUE, BOOL_FALSE,
        # Punctuation
        LPAREN, RPAREN
    }

    # String containing ignored characters between tokens
    ignore = " \t\n"

    # Operators
    OP_IMPLIES = r"Implies"
    OP_NOT = r"Not"
    OP_EQUIV = r"Equiv"
    OP_AND = r"And\d+"
    OP_OR = r"Or\d+"
    
    # Temporal operators (only future-time from MLTL datatype)
    OP_FUTURE = r"Future"
    OP_GLOBAL = r"Global"
    OP_UNTIL = r"Until"
    OP_RELEASE = r"Release"
    
    # Keywords
    KW_VAR = r"Var"
    KW_INTERVAL = r"Interval"
    KW_BOOL = r"Bool"
    
    # Literals
    STRING = r'"[^"]*"'
    NUMERAL = r"[0-9]+"
    BOOL_TRUE = r"true"
    BOOL_FALSE = r"false"
    
    # Punctuation
    LPAREN = r"\("
    RPAREN = r"\)"

    def __init__(self, filename: str):
        super().__init__()
        self.filename = filename

    def error(self, t):
        log.error(f"illegal character '{t.value[0]}'", log.FileLocation(self.filename, t.lineno))
        self.index += 1


class EgglogOutputParser(sly.Parser):
    tokens = EgglogOutputLexer.tokens

    def __init__(self, filename: str):
        super().__init__()
        self.filename = filename
        self.status = True
        self.atomics = set()

    def error(self, token):
        self.status = False
        lineno = getattr(token, "lineno", 0)
        if token:
            log.error(f"syntax error, unexpected token='{token.value}'", 
                      log.FileLocation(self.filename, lineno)
            )
        else:
            log.error(f"syntax error, token is 'None' (EOF)"
                      "\n\tDid you forget to end the expression?", 
                      log.FileLocation(self.filename, lineno)
            )

    @_("expr")
    def program(self, p):
        return p[0]

    # Logical operators - S-expression format: (Operator args...)
    @_("LPAREN OP_IMPLIES expr expr RPAREN")
    def expr(self, p):
        return cpt.Operator.LogicalImplies(log.FileLocation(self.filename, p.lineno), p[2], p[3])

    @_("LPAREN OP_EQUIV expr expr RPAREN")
    def expr(self, p):
        return cpt.Operator.LogicalIff(log.FileLocation(self.filename, p.lineno), p[2], p[3])

    @_("LPAREN OP_NOT expr RPAREN")
    def expr(self, p):
        return cpt.Operator.LogicalNegate(log.FileLocation(self.filename, p.lineno), p[2])

    @_("LPAREN OP_AND expr_list RPAREN")
    def expr(self, p):
        return cpt.Operator.LogicalAnd(log.FileLocation(self.filename, p.lineno), p[2])

    @_("LPAREN OP_OR expr_list RPAREN")
    def expr(self, p):
        return cpt.Operator.LogicalOr(log.FileLocation(self.filename, p.lineno), p[2])

    # Temporal operators (unary) - S-expression format: (Operator interval expr)
    @_("LPAREN OP_FUTURE interval expr RPAREN")
    def expr(self, p):
        return cpt.TemporalOperator.Future(log.FileLocation(self.filename, p.lineno), p[2].lb, p[2].ub, p[3])

    @_("LPAREN OP_GLOBAL interval expr RPAREN")
    def expr(self, p):
        return cpt.TemporalOperator.Global(log.FileLocation(self.filename, p.lineno), p[2].lb, p[2].ub, p[3])

    # Temporal operators (binary) - S-expression format: (Operator interval expr expr)
    @_("LPAREN OP_UNTIL interval expr expr RPAREN")
    def expr(self, p):
        return cpt.TemporalOperator.Until(log.FileLocation(self.filename, p.lineno), p[2].lb, p[2].ub, p[3], p[4])

    @_("LPAREN OP_RELEASE interval expr expr RPAREN")
    def expr(self, p):
        return cpt.TemporalOperator.Release(log.FileLocation(self.filename, p.lineno), p[2].lb, p[2].ub, p[3], p[4])

    # Boolean constants - S-expression format: (Bool true) or (Bool false)
    @_("LPAREN KW_BOOL BOOL_TRUE RPAREN")
    def expr(self, p):
        return cpt.Constant(log.FileLocation(self.filename, p.lineno), True)

    @_("LPAREN KW_BOOL BOOL_FALSE RPAREN")
    def expr(self, p):
        return cpt.Constant(log.FileLocation(self.filename, p.lineno), False)

    # Variable - in S-expression format: (Var "name")
    @_("LPAREN KW_VAR STRING RPAREN")
    def expr(self, p):
        # Remove quotes from string
        var_name = p[2][1:-1]
        self.atomics.add(var_name)
        return cpt.Signal(log.FileLocation(self.filename, p.lineno), var_name, types.NoType())

    # Interval - in S-expression format: (Interval lb ub)
    @_("LPAREN KW_INTERVAL NUMERAL NUMERAL RPAREN")
    def interval(self, p):
        lb = int(p[2])
        ub = int(p[3])
        return cpt.ConcreteInterval(lb, ub)

    # Expression list (space-separated)
    @_("expr_list expr")
    def expr_list(self, p):
        return p[0] + [p[1]]

    @_("expr")
    def expr_list(self, p):
        return [p[0]]


def split_output(egglog_output: str) -> list[str]:
    """Returns each top-level S-expression in `egglog_output`, one for each `extract` command."""
    exprs: list[str] = []
    depth = start = 0
    for i, char in enumerate(egglog_output):
        if char == "(":
            if depth == 0:
                start = i
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                exprs.append(egglog_output[start : i + 1])
    return exprs


def parse(
    egglog_output: str,
    context: cpt.Context,
    atomic_exprs: dict[int, cpt.Expression],
) -> Optional[list[cpt.Expression]]:
    """Parse egglog output string and returns the expression of each `extract` command on success, else
    returns None.

    Atomics are resolved via `atomic_exprs`. (Not via `context.atomic_expr_map`, which may hold a node
    from the other spec set, e.g., the PT copy of a signal also used in FT.) The expressions only share
    atomics, and the atomics keep their current parents.
    """
    log.debug(1, "parsing egglog output")

    outputs: list[cpt.Expression] = []
    for contents in split_output(egglog_output):
        output = parse_expr(contents, context, atomic_exprs)
        if output is None:
            return None
        outputs.append(output)
    return outputs


def parse_expr(
    contents: str,
    context: cpt.Context,
    atomic_exprs: dict[int, cpt.Expression],
) -> Optional[cpt.Expression]:
    """Parses a single S-expression, see `parse`."""
    lexer: EgglogOutputLexer = EgglogOutputLexer("")
    parser: EgglogOutputParser = EgglogOutputParser("")
    output: cpt.Expression = parser.parse(lexer.tokenize(contents))

    if not parser.status:
        return None

    # Replace atomics with their corresponding expressions
    for expr in cpt.postorder(output, context):
        if not isinstance(expr, cpt.Signal):
            continue

        aid = int(str(expr)[1:]) # atomics are of the form 'a<id>'
        if aid not in atomic_exprs:
            log.error(f"no expression found for atomic 'a{aid}' in egglog output")
            return None
        new_expr = atomic_exprs[aid]
        # `replace` sets the type of `new_expr` to that of `expr`, which has none
        expr.type = new_expr.type
        expr.replace(new_expr)
        if expr is output:
            # The whole output is a single atomic, which has no parent to update
            output = new_expr

    return output
