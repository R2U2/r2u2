parse_c2po array_eq.c2po
parse_map ../default.map
enable_booleanizer
type_check
desugar
check_sat qf_uflia --strict --print
