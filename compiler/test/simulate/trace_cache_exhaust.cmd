enable_booleanizer
parse_c2po constraint_eq.c2po
type_check
desugar
add_constraint "x == 7"
simulate satisfy --len 3
simulate satisfy --len 3
