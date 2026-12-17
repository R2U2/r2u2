parse_mltl shared_subformula.mltl
type_check
compute_atomics 

optimize_cse
compute_scq_sizes
print_stats "%scq "

optimize_eqsat --extraction-method greedy

optimize_cse
compute_scq_sizes
print_stats "%scq\n"
