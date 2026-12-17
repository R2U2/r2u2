enable_booleanizer
parse_c2po constraint_temporal_after_pt.c2po
type_check
desugar
# Constraints use future-time semantics regardless of the last spec section type checked
add_constraint "G[0,1] (x == 7)"
add_constraint "H[0,1] (x == 7)"
