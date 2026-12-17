import argparse
import sys
import tempfile
import c2po.main
import c2po.command
import c2po.log
import c2po.sat
import c2po.rewrite

parser = argparse.ArgumentParser(description="C2PO - Configuration Compiler for Property Organization")
parser.add_argument(
    "--version",
    action="version",
    version=f"C2PO v{c2po.log.VERSION}",
    help="print version and exit",
)
parser.add_argument(
    "--plugin",
    action="append",
    default=[],
    metavar="PLUGIN",
    help="load a plugin (module name, .py file, or package directory) before running; may be repeated",
)
parser.add_argument(
    "-s",
    "--script",
    type=str,
    help="script file to execute, ignores all other arguments",
)
parser.add_argument(
    "-i",
    "--interactive",
    action="store_const",
    const=True,
    help="run in interactive mode, ignores all other arguments",
)
spec_group = parser.add_mutually_exclusive_group()
spec_group.add_argument(
    "--spec", 
    help="specification file (either .c2po, .mltl, or .equiv)"
)
spec_group.add_argument(
    "--formula",
    type=str,
    help="MLTL formula string, equivalent to a single-formula .mltl file passed to --spec",
)
parser.add_argument(
    "--trace",
    type=str,
    help="csv file where variable names are mapped to signal order using file header",
)
parser.add_argument(
    "--map",
    type=str,
    help="map file where variable names are mapped to signal order",
)
parser.add_argument(
    "-o",
    "--output",
    type=str,
    default="spec.bin",
    help="location where specification binary will be written (default: %(default)s)",
)
parser.add_argument(
    "--write-bounds",
    type=str,
    help="location where bounds file will be written, must have .h or .toml extension (default: none)",
)
parser.add_argument(
    "-q",
    "--quiet",
    action="store_const",
    const=True,
    help="disable output",
)
parser.add_argument(
    "-v",
    "--verbose",
    dest="log_level",
    action="count",
    help="logging verbosity, pass twice for trace logging",
)
parser.add_argument(
    "--debug",
    action="store_const",
    const=True,
    help="set debug mode, implies trace logging",
)
parser.add_argument(
    "-p", 
    "--parse", 
    action="store_const",
    const=True,
    default=False,
    help="run only the parser"
)
parser.add_argument(
    "-tc",
    "--type-check",
    action="store_const",
    const=True,
    default=False,
    help="run only the parser and type checker",
)
parser.add_argument(
    "-c",
    "--compile",
    action="store_const",
    const=True,
    default=False,
    help="run only the parser, type checker, and passes",
)
parser.add_argument(
    "--mission-time",
    type=int,
    default=-1,
    help="mission time, overriding inference from a trace file if present",
)
parser.add_argument(
    "--scq-constant",
    type=int,
    default=0,
    help="increase the SCQ sizes of all nodes by this constant",
)
parser.add_argument(
    "-bz", 
    "--booleanizer", 
    action="store_const",
    const=True,
    default=False,
    help="enable booleanizer"
)
parser.add_argument(
    "--aux",
    action=argparse.BooleanOptionalAction,
    default=True,
    help="enable aux data (e.g., contract status and specification naming)",
)
parser.add_argument(
    "--cse", 
    action=argparse.BooleanOptionalAction, 
    default=True,
    help="enable CSE optimization"
)
parser.add_argument(
    "--rewrite",
    action=argparse.BooleanOptionalAction, 
    default=True,
    help="enable MLTL rewrite rule optimizations",
)
parser.add_argument(
    "--disable-rewrite",
    action="append",
    default=[],
    metavar="NAME",
    choices=list(c2po.rewrite.REWRITES),
    help="do not apply the named MLTL rewrite rule; may be repeated (see --list-rewrites)",
)
parser.add_argument(
    "--extops", 
    action=argparse.BooleanOptionalAction, 
    default=False,
    help="enable extended operations"
)
parser.add_argument(
    "--eqsat", 
    action=argparse.BooleanOptionalAction, 
    default=False,
    help="enable equality saturation"
)
parser.add_argument(
    "--eqsat-check-equiv",  
    action=argparse.BooleanOptionalAction, 
    default=False,
    help="enable equivalence checking of equality saturation results"
)
parser.add_argument(
    "--eqsat-const-folding",
    action=argparse.BooleanOptionalAction,
    default=True,
    help="enable const folding rewrite rule for equality saturation"
)
parser.add_argument(
    "--eqsat-associative",
    action=argparse.BooleanOptionalAction,
    default=True,
    help="enable associative rewrite rule for equality saturation"
)
parser.add_argument(
    "--eqsat-commutative",
    action=argparse.BooleanOptionalAction,
    default=True,
    help="enable commutative rewrite rule for equality saturation"
)
parser.add_argument(
    "--eqsat-multi-arity",
    action=argparse.BooleanOptionalAction,
    default=True,
    help="enable multi-arity rewrite rule for equality saturation"
)
parser.add_argument(
    "--eqsat-temporal",
    action=argparse.BooleanOptionalAction,
    default=True,
    help="enable temporal rewrite rule for equality saturation"
)
parser.add_argument(
    "--eqsat-multi-formula",
    action=argparse.BooleanOptionalAction,
    default=True,
    help="optimize all formulas together for their total size in equality saturation, instead of each individually"
)
parser.add_argument(
    "--eqsat-max-time", 
    type=int, 
    default=5, 
    help="set the maximum time to allow for egglog in seconds (default: %(default)s)"
)
parser.add_argument(
    "--eqsat-max-memory", 
    type=int, 
    default=0, 
    help="set the maximum memory to allow for egglog in MB, use 0 for no maximum (default: %(default)s)"
)
parser.add_argument(
    "--num-gurobi-threads",
    type=int,
    default=0,
    help="set number of Gurobi threads for EQSat ILP extraction, use 0 for Gurobi default (default: %(default)s)"
)
parser.add_argument(
    "--egglog-path", 
    default=None,
    help="path to egglog executable, if not set will search PATH"
)
parser.add_argument(
    "--check-sat", 
    action=argparse.BooleanOptionalAction, 
    default=False,
    help="enable satisfiability checking of future-time formulas"
)
parser.add_argument(
    "--smt-encoding", 
    type=str,
    default=c2po.sat.SMTEncoding.QUANTIFIED.value, 
    choices=[v.value for v in c2po.sat.SMTEncoding],
    help="specify the SMT encoding to use for satisfiability checking (default: %(default)s)"
)
parser.add_argument(
    "--smt-max-time", 
    type=int, 
    default=5, 
    help="set the total maximum time to allow for SMT calls in seconds (default: %(default)s)"
)
parser.add_argument(
    "--smt-max-memory", 
    type=int, 
    default=0, 
    help="set the total maximum memory to allow for SMT calls in MB, use 0 for no maximum (default: %(default)s)"
)
parser.add_argument(
    "--smt-solver", 
    type=str,
    help="path to SMTLIB2-compliant executable (or its name if it is in PATH), if not set will search for one in PATH"
)

args = parser.parse_args()

for plugin in args.plugin:
    plugin_return_code = c2po.command.load_plugin(plugin)
    if plugin_return_code.is_error():
        sys.exit(plugin_return_code.value)

if args.script:
    return_code = c2po.main.script(args.script)
    sys.exit(return_code.value)
elif args.interactive:
    return_code = c2po.main.interactive()
    sys.exit(return_code.value)
elif args.spec or args.formula:
    spec_filename = args.spec
    formula_file = None
    if args.formula:
        # parse_mltl requires each formula to end with a newline
        formula = args.formula if args.formula.endswith("\n") else args.formula + "\n"
        formula_file = tempfile.NamedTemporaryFile(suffix=".mltl")
        formula_file.write(formula.encode("utf-8"))
        formula_file.flush()
        spec_filename = formula_file.name
    try:
        return_code = c2po.main.cli(
            spec_filename=spec_filename,
            trace_filename=args.trace,
            map_filename=args.map,
            output_filename=args.output,
            write_bounds_filename=args.write_bounds,
            quiet=args.quiet,
            debug=args.debug,
            only_parse=args.parse,
            only_type_check=args.type_check,
            only_compile=args.compile,
            mission_time=args.mission_time,
            scq_constant=args.scq_constant,
            enable_booleanizer=args.booleanizer,
            enable_aux=args.aux,
            enable_cse=args.cse,
            enable_rewrite=args.rewrite,
            enable_extops=args.extops,
            enable_eqsat=args.eqsat,
            enable_eqsat_equiv_check=args.eqsat_check_equiv,
            enable_eqsat_const_folding=args.eqsat_const_folding,
            enable_eqsat_associative=args.eqsat_associative,
            enable_eqsat_commutative=args.eqsat_commutative,
            enable_eqsat_multi_arity=args.eqsat_multi_arity,
            enable_eqsat_temporal=args.eqsat_temporal,
            enable_eqsat_multi_formula=args.eqsat_multi_formula,
            eqsat_max_time=args.eqsat_max_time,
            eqsat_max_memory=args.eqsat_max_memory,
            num_gurobi_threads=args.num_gurobi_threads,
            egglog_path=args.egglog_path,
            check_sat=args.check_sat,
            smt_encoding=args.smt_encoding,
            smt_max_time=args.smt_max_time,
            smt_max_memory=args.smt_max_memory,
            smt_solver_path=args.smt_solver,
            disabled_rewrites=args.disable_rewrite,
        )
    finally:
        if formula_file is not None:
            formula_file.close()
    sys.exit(return_code.value)
else:
    parser.print_help()
    sys.exit(1)
