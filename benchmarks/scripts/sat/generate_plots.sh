#!/bin/bash
#
# Generates cactus plots from results/SOLVER.ENCODING.BENCHMARK.csv (see README.md):
#   - BENCHMARK.png compares the encodings on a benchmark
#   - ENCODING.png compares the benchmarks for an encoding
#
# Each line is the virtual best of all solvers, which is written to results/vb.ENCODING.BENCHMARK.csv.
# Each plot has cumulative time on the x axis and number of formulas solved on the y axis.

set -euo pipefail
shopt -s nullglob

cd "$(dirname "${BASH_SOURCE[0]}")"

LISTS="$(mktemp -d)"
trap 'rm -rf "$LISTS"' EXIT

# List the result files for each encoding/benchmark pair
for file in results/*.csv; do
    IFS=. read -r solver encoding benchmark <<< "$(basename "$file" .csv)"
    [ "$solver" = "vb" ] && continue
    if [ -z "$benchmark" ]; then
        echo "Skipping $file: not named SOLVER.ENCODING.BENCHMARK.csv" >&2
        continue
    fi
    echo "$file" >> "$LISTS/$encoding.$benchmark.vb"
done

pairs=("$LISTS"/*.vb)
if [ "${#pairs[@]}" -eq 0 ]; then
    echo "Error: no results in $PWD/results" >&2
    exit 1
fi

# First generate the virtual best for each encoding/benchmark pair
for list in "${pairs[@]}"; do
    pair="$(basename "$list" .vb)"
    python3 vb.py "$list" "results/vb.$pair.csv"
    echo "results/vb.$pair.csv" >> "$LISTS/${pair#*.}.plot"
    echo "results/vb.$pair.csv" >> "$LISTS/${pair%%.*}.plot"
done

# Then plot
for list in "$LISTS"/*.plot; do
    output="$(basename "$list" .plot).png"
    python3 cactus.py "$list" "$output"
    echo "Wrote $output"
done
