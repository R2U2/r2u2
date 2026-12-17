# sat_1.mltl is satisfiable, so unsat shows that the chosen solver was run
set_smt_solver_path ./fake_solver.sh
parse_mltl sat_1.mltl
type_check
check_sat bitvector --print
print_stats "%satres %satnc\n"
