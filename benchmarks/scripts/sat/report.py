"""Checks the results in results/ (or the given directory) for errors, failures, missing formulas and
disagreements.

Result files must be named [SOLVER].[ENCODING].[BENCHMARK].csv, in the format that `benchmark.sh` prints:
    filename,status,encoding_time,solver_result,solver_time,num_calls

Virtual best files (`vb.*.csv`, from `vb.py`) are skipped. Results are only compared between files of
the same benchmark, and formulas are identified by their full path.
"""
import argparse
import collections
import csv
import pathlib

CURDIR = pathlib.Path(__file__).parent

parser = argparse.ArgumentParser(description="check benchmark results for errors and disagreements")
parser.add_argument(
    "results", nargs="?", type=pathlib.Path, default=CURDIR / "results",
    help="directory of result files (default: results/ next to this script)",
)
args = parser.parse_args()

# results[benchmark][config][formula] = (status, solver_result), where config is SOLVER.ENCODING
results: dict[str, dict[str, dict[str, tuple[str, str]]]] = collections.defaultdict(dict)

for file in sorted(args.results.glob("*.csv")):
    parts = file.stem.split(".", 2)
    if parts[0] == "vb":
        continue
    if len(parts) != 3:
        print(f"Skipping {file.name}: not named [SOLVER].[ENCODING].[BENCHMARK].csv")
        continue
    solver, encoding, benchmark = parts
    config = f"{solver}.{encoding}"
    rows: dict[str, tuple[str, str]] = {}
    with open(file, newline="") as csvfile:
        for row in csv.reader(csvfile):
            if not row:
                continue
            if row[0] in rows:
                print(f"Warning: {row[0]} appears more than once in {file.name}")
            rows[row[0]] = (row[1], row[3])
    results[benchmark][config] = rows

if not results:
    parser.error(f"no result files in {args.results}")

found_problem = False

for benchmark in sorted(results):
    configs = results[benchmark]
    formulas = set().union(*(rows.keys() for rows in configs.values()))
    print(f"== {benchmark} ({len(formulas)} formulas)")

    # Count each solver result per configuration
    outcomes = ["sat", "unsat", "unknown", "timeout", "memout", "fail", "err"]
    width = max(len(c) for c in configs)
    print(f"  {'':{width}}  " + " ".join(f"{o:>7}" for o in outcomes) + "  missing")
    for config in sorted(configs):
        rows = configs[config]
        counts = collections.Counter("err" if status == "err" else result for status, result in rows.values())
        missing = len(formulas) - len(rows)
        print(
            f"  {config:{width}}  " + " ".join(f"{counts[o]:>7}" for o in outcomes) + f"  {missing:>7}"
        )
        if counts["err"] or counts["fail"] or missing:
            found_problem = True

    # A formula's answers disagree if one configuration says sat and another unsat
    disagreements = []
    for formula in sorted(formulas):
        answers = {
            config: rows[formula][1]
            for config, rows in configs.items()
            if formula in rows and rows[formula][1] in ("sat", "unsat")
        }
        if len(set(answers.values())) > 1:
            disagreements.append((formula, answers))

    if disagreements:
        found_problem = True
        print(f"  Disagreements ({len(disagreements)}):")
        for formula, answers in disagreements:
            print(f"    {formula}")
            for config, answer in sorted(answers.items()):
                print(f"      {config}: {answer}")
    else:
        print("  No disagreements")
    print()

if not found_problem:
    print("No errors, failures, missing formulas or disagreements")
