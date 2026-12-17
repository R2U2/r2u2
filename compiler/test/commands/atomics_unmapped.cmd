# No signal mapping: each signal gets one temporary atomic ID
parse_c2po atomics_unmapped.c2po
type_check
desugar
compute_atomics
print_mltl
# Partial mapping: temporary IDs must not collide with mapped signal IDs
parse_c2po atomics_unmapped.c2po
parse_map ../default.map
type_check
desugar
compute_atomics
print_mltl
