# With the booleanizer, R2U2_MAX_ATOMICS is not raised to the number of signals, so this checks
# only that it covers the largest atomic ID when IDs are sparse.
enable_booleanizer
parse_c2po atomics_sparse_bounds.c2po
parse_map ../default.map
type_check
desugar
compute_atomics
optimize_eqsat
remove_extended_operators
multi_operators_to_binary
assemble atomics_sparse_bounds.bin --print
print_stats "%asmatomics\n"
write_bounds_c atomics_sparse_bounds.h --print
