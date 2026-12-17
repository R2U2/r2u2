parse_mltl joint.mltl
type_check
compute_atomics 

optimize_cse
compute_scq_sizes
print_stats "%scq "

optimize_eqsat --check-equiv --extraction-method ilp
print_stats "%eqsateqres "

optimize_cse
compute_scq_sizes
print_stats "%scq\n"
