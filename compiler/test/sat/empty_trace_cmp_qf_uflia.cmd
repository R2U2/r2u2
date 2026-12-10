parse_c2po empty_trace_cmp.c2po
enable_booleanizer
type_check
desugar
check_sat qf_uflia --strict --print
