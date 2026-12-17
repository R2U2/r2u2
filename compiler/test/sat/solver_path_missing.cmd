set_smt_solver_path ./no_such_solver
parse_mltl sat_1.mltl
type_check
check_sat bitvector --print
