parse_c2po unsupported_type.c2po
parse_map ../default.map
enable_booleanizer
type_check
desugar
check_sat unrolled --print
