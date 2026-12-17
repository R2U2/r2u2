#!/bin/bash
#
# Checks the satisfiability of each MLTL file in a list using C2PO, in parallel.
#
# Prints one CSV line per file, in the format that report.py, vb.py and cactus.py read (no header):
#   filename,status,encoding_time,solver_result,solver_time,num_calls
#
# `status` is "err" if C2PO failed before the solver could run and "ok" otherwise. `solver_result` is
# one of sat, unsat, unknown, timeout, memout, fail, or none (if the solver did not run).

set -euo pipefail

if [ "$#" -lt 4 ] || [ "$#" -gt 6 ]; then
    echo "Usage: $0 <file_list> <num_jobs> <encoding> <solver> [timeout (s)] [memout (MB)]" >&2
    echo "  <encoding>  quantified, unrolled or bitvector" >&2
    echo "  <solver>    path to an SMT solver, or its name if it is in PATH" >&2
    exit 1
fi

FILE_LIST="$1"
NUM_JOBS="$2"
export ENCODING="$3"
SOLVER="$4"
export TIMEOUT="${5:-1200}"
export MEMOUT="${6:-16000}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export C2PO_PATH="${C2PO_PATH:-$SCRIPT_DIR/../../../compiler/c2po.py}"

case "$ENCODING" in
    quantified|unrolled|bitvector) ;;
    *) echo "Error: unknown encoding '$ENCODING'" >&2; exit 1 ;;
esac

# C2PO runs each script from the script's directory, so all paths must be absolute
if ! SOLVER_PATH="$(command -v "$SOLVER")"; then
    echo "Error: solver '$SOLVER' not found" >&2
    exit 1
fi
SOLVER_PATH="$(cd "$(dirname "$SOLVER_PATH")" && pwd)/$(basename "$SOLVER_PATH")"
export SOLVER_PATH

if [ ! -f "$FILE_LIST" ] || [ ! -f "$C2PO_PATH" ]; then
    echo "Error: file list '$FILE_LIST' or C2PO '$C2PO_PATH' not found" >&2
    exit 1
fi

WORK_DIR="$(mktemp -d)"
export WORK_DIR
trap 'rm -rf "$WORK_DIR"' EXIT

check_file() {
    local file="$1" script stats
    script="$(mktemp "$WORK_DIR/XXXXXX")"
    cat > "$script" <<EOF
set_smt_solver_path "$SOLVER_PATH"
parse_mltl "$(realpath "$file")"
type_check
desugar
optimize_rewrites
optimize_cse
check_sat $ENCODING --smt-max-time $TIMEOUT --smt-max-memory $MEMOUT
print_stats "STATS,%satenc,%satres,%sattime,%satnc\n"
EOF
    # C2PO returns an error on timeouts, so the status is based on the result instead
    stats="$(python3 "$C2PO_PATH" -s "$script" < /dev/null | sed -n 's/^STATS,//p')" || true
    rm -f "$script"
    case "$stats" in
        ""|*,none,*) echo "$file,err,${stats:-0.0,none,0.0,0}" ;;
        *) echo "$file,ok,$stats" ;;
    esac
}
export -f check_file

grep -v '^[[:space:]]*$' "$FILE_LIST" | SHELL=/bin/bash parallel --line-buffer -j "$NUM_JOBS" check_file {}
