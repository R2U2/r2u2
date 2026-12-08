parse_c2po global.c2po
parse_map ../default.map
type_check
optimize_rewrites --disable-rewrite no_such_rewrite
