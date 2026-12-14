parse_c2po global.c2po
parse_map ../default.map
type_check
optimize_rewrites --disable-rewrite global_point_future --disable-rewrite global_zero
print_prefix
