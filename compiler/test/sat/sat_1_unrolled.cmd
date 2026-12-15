parse_mltl sat_1.mltl
type_check
check_sat unrolled --print
write_smt_encoding sat_1.smt2 unrolled
