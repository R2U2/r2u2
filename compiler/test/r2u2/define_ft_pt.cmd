parse_c2po define_ft_pt.c2po
enable_booleanizer
type_check
desugar
generate_map
assemble define_ft_pt.bin
run_r2u2 define_ft_pt.bin define_ft_pt.csv --print
