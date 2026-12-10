enable_booleanizer
parse_c2po atomics_rerun.c2po
parse_map ../default.map
type_check
desugar
compute_atomics
compute_atomics
compute_atomics
multi_operators_to_binary
remove_extended_operators
assemble atomics_rerun.bin
print_stats "%asmatomics\n"
