parse_c2po pt_skipped.c2po
type_check
desugar
check_equiv uflia
write_smt_encoding pt_skipped.smt2 uflia --formula ptl
