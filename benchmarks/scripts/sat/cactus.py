"""Generates a cactus plot: number of formulas solved (y) within a cumulative solving time (x).

Result files must be named [SOLVER].[ENCODING].[BENCHMARK].csv, where the solver is `vb` for a virtual
best from `vb.py`. Lines are named and styled by the parts of the name that differ between the files.
"""
import argparse
import csv
import itertools
import pathlib

import matplotlib.pyplot as plt

plt.rcParams.update({"font.family": "serif", "font.size": 10})

VIRTUAL_BEST = "__virtual_best__"
INK, MUTED_INK, GRID = "#191919", "#666666", "#e7e7e7"

# Fixed colors, so that an encoding or solver has the same color in every plot. Names that are not
# listed here take the remaining colors.
PALETTE = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17", "#6a4ce2", "#ec4647"]
COLORS = {
    "encoding": {"quantified": PALETTE[0], "bitvector": PALETTE[1], "unrolled": PALETTE[2]},
    "solver": {"z3": PALETTE[0], "cvc5": PALETTE[1], "bitwuzla": PALETTE[2], "yices-smt2": PALETTE[3]},
}
SIZE_RAMP = ["#84b9f3", "#338ced", "#1b64be", "#0e3d7e"] # light to dark, for when only the size differs
LINESTYLES = ["solid", "dashed", "dashdot", "dotted"]
MARKERS = ["o", "s", "^", "D", "v", "P", "X", "*"]

parser = argparse.ArgumentParser(description="plot results from a set of benchmarks")
parser.add_argument("benchmarks", type=str, help="file containing list of result files")
parser.add_argument("output", type=str, help="file to save the plot")
parser.add_argument("-vb", action="store_true", help="include virtual best")
parser.add_argument("-log", action="store_true", help="use logarithmic scale for the number solved")
parser.add_argument("-mark", action="store_true", help="use markers")
args = parser.parse_args()

with open(args.benchmarks, "r") as f:
    benchmarks = [b.strip() for b in f if b.strip()]

# this dict will be of the form:
# results["benchmarkname"]["testname"] = time
results: dict[str, dict[str, float]] = {}

if args.vb:
    results[VIRTUAL_BEST] = {}

# CSV files are of the form:
# "filename", "status", "encoding-time", "sat-result", "sat-time", "calls"
for benchmark in benchmarks:
    results[benchmark] = {}
    with open(benchmark, newline="") as csvfile:
        reader = csv.reader(csvfile)
        for row in reader:
            testname = row[0]
            if row[3] == "sat" or row[3] == "unsat":
                results[benchmark][testname] = float(row[4])
                if args.vb:
                    if testname in results[VIRTUAL_BEST]:
                        results[VIRTUAL_BEST][testname] = min(
                            results[VIRTUAL_BEST][testname], float(row[4])
                        )
                    else:
                        results[VIRTUAL_BEST][testname] = float(row[4])


def parse_name(filename: str) -> dict[str, str]:
    """Returns the solver, encoding and benchmark that a result file is named after."""
    parts = pathlib.Path(filename).name.removesuffix(".csv").split(".", 2)
    if len(parts) != 3:
        parser.error(f"'{filename}' is not named [SOLVER].[ENCODING].[BENCHMARK].csv")
    return dict(zip(("solver", "encoding", "benchmark"), parts))


def size_key(benchmark: str) -> tuple[str, int]:
    """Sorts benchmarks by the number at the end of the name, e.g., random-100 before random-1000."""
    name, _, size = benchmark.rpartition("-")
    return (name, int(size)) if size.isdigit() else (benchmark, 0)


names = {b: parse_name(b) for b in benchmarks}
values = {
    part: sorted({n[part] for n in names.values()}, key=size_key)
    for part in ("encoding", "solver", "benchmark")
}
# The first part that differs sets the color, the second the line style
varying = [part for part in values if len(values[part]) > 1] or ["encoding"]

color_part = varying[0]
if color_part == "benchmark":
    if len(values[color_part]) > len(SIZE_RAMP):
        parser.error(f"cannot distinguish more than {len(SIZE_RAMP)} benchmarks")
    step = (len(SIZE_RAMP) - 1) / max(len(values[color_part]) - 1, 1)
    colors = {b: SIZE_RAMP[round(i * step)] for i, b in enumerate(values[color_part])}
else:
    colors = {v: c for v, c in COLORS[color_part].items() if v in values[color_part]}
    unused = [c for c in PALETTE if c not in COLORS[color_part].values()]
    unknown = [v for v in values[color_part] if v not in colors]
    if len(unknown) > len(unused):
        parser.error(f"cannot distinguish more than {len(unused)} unknown {color_part}s")
    colors.update(zip(unknown, unused))

linestyles = {}
if len(varying) > 1:
    if len(values[varying[1]]) > len(LINESTYLES):
        parser.error(f"cannot distinguish more than {len(LINESTYLES)} {varying[1]}s by line style")
    linestyles = dict(zip(values[varying[1]], LINESTYLES))

fig, ax = plt.subplots(layout="tight", figsize=(6, 3))

# Sort so that the order of the legend does not depend on the order of the files
order = sorted(benchmarks, key=lambda b: [values[part].index(names[b][part]) for part in values])
for i, benchmark in enumerate(([VIRTUAL_BEST] if args.vb else []) + order):
    # Start at the origin so that a line is visible even if only one formula was solved
    times = [0.0] + [t / 60 for t in itertools.accumulate(sorted(results[benchmark].values()))]

    if benchmark == VIRTUAL_BEST:
        label, color, linestyle = "virtual best", INK, "solid"
    else:
        name = names[benchmark]
        label = " ".join("virtual best" if name[part] == "vb" else name[part] for part in varying)
        color = colors[name[color_part]]
        linestyle = linestyles[name[varying[1]]] if linestyles else "solid"

    ax.plot(
        times, range(len(times)), label=label, color=color, linewidth=2, linestyle=linestyle,
        marker=MARKERS[i % len(MARKERS)] if args.mark else None,
        markevery=max(len(times) // 10, 1),
    )

if args.log:
    ax.set_yscale("log")

ax.grid(color=GRID, linewidth=0.8)
ax.set_axisbelow(True)
ax.spines[["top", "right"]].set_visible(False)
ax.spines[["left", "bottom"]].set_color(GRID)
ax.tick_params(colors=MUTED_INK)
ax.legend(loc="lower right", labelcolor=INK)
ax.set_xlabel("Cumulative Time (min)", color=MUTED_INK)
ax.set_ylabel("Number solved", color=MUTED_INK)
fig.savefig(args.output, dpi=300)
