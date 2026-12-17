enable_booleanizer
parse_c2po atomics_structural.c2po
parse_map ../default.map
type_check
desugar
compute_atomics
multi_operators_to_binary
remove_extended_operators
assemble atomics_structural.bin --print
print_stats "%asmatomics\n"
