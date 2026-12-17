# The memory limit stops ILP extraction before Gurobi starts
parse_mltl and_global_01.mltl
type_check
compute_atomics 

optimize_cse
compute_scq_sizes
print_stats "%scq "

push
optimize_eqsat --extraction-method ilp --gurobi-max-memory 1 --no-greedy-start
optimize_cse
compute_scq_sizes
print_stats "%eqsatgurstatus %scq "
pop

optimize_eqsat --extraction-method ilp --gurobi-max-memory 1
optimize_cse
compute_scq_sizes
print_stats "%eqsatgurstatus %scq\n"
