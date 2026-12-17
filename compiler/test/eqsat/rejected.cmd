# sat_solver.sh rejects the optimized formula, so the original and its size must not change
parse_mltl rejected.mltl
type_check
compute_atomics 

optimize_cse
compute_scq_sizes
print_stats "%scq "

set_smt_solver_path ./sat_solver.sh
optimize_eqsat --check-equiv
print_stats "%eqsateqres "

optimize_cse
compute_scq_sizes
print_stats "%scq\n"
