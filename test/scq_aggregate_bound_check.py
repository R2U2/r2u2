"""Check the nested formula's sizing and refute every correction below two slots.

Uses two fixed fixtures; generates no traces. This establishes the lower bound
on total added capacity. The corresponding sufficiency argument is documented
in compiler/c2po/scq-sizing.md and is not replaced by these finite test cases.
"""
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def normalize(output):
    formulas = {}
    for line in output.splitlines():
        match = re.fullmatch(r"(\d+):(\d+),([TF])", line)
        if match is None:
            if re.match(r"\d+:", line):
                raise ValueError(f"Malformed verdict: {line}")
            continue
        formula, endpoint, truth = int(match[1]), int(match[2]), match[3]
        records = formulas.setdefault(formula, [])
        if records and endpoint <= records[-1][0]:
            raise ValueError(f"Non-increasing timestamp: {line}")
        if records and records[-1][1] == truth:
            records[-1] = (endpoint, truth)
        else:
            records.append((endpoint, truth))
    return formulas


def queue_positions(data):
    positions = {}
    offset = 0
    while offset < len(data) and data[offset]:
        length = data[offset]
        if (offset and length == 18 and data[offset + 1:offset + 3] == b"\x02\x04"
                and data[offset + 15] == 0):
            positions[struct.unpack_from("<I", data, offset + 11)[0]] = offset + 3
        offset += length
    return positions


def main():
    fixtures = ["ft_scq_nested_eventually", "ft_scq_three_runs"]
    expected = {name: normalize((ROOT / "test/oracle" / f"{name}.log").read_text())
                for name in fixtures}
    with tempfile.TemporaryDirectory(prefix="scq-aggregate-bound-") as temporary:
        work = Path(temporary)
        path = work / "spec.bin"
        subprocess.run(
            [sys.executable, str(ROOT / "compiler/c2po.py"), "--booleanizer",
             "--no-cse", "--no-rewrite", 
             "--spec", str(ROOT / "test/c2po/ft_scq_nested_eventually.c2po"),
             "--trace", str(ROOT / "test/trace/ft_scq_nested_eventually.csv"),
             "--output", str(path)], capture_output=True, text=True, check=True,
        )
        compiled = path.read_bytes()
        positions = queue_positions(compiled)
        sizes = [struct.unpack_from("<I", compiled, positions[q])[0] for q in sorted(positions)]
        expected_sizes = [16, 11, 6] + [1] * 9
        expected_sizes[8] = 3
        assert sizes == expected_sizes, sizes

        def failures(data):
            binary = work / "candidate.bin"
            binary.write_bytes(data)
            wrong = []
            for name in fixtures:
                result = subprocess.run(
                    [str(ROOT / "monitors/c/build/r2u2"), str(binary),
                     str(ROOT / "test/trace" / f"{name}.csv")],
                    capture_output=True, text=True, check=True, timeout=10,
                )
                if normalize(result.stdout) != expected[name]:
                    wrong.append(name)
            return wrong

        assert not failures(compiled)
        baseline = bytearray(compiled)
        struct.pack_into("<I", baseline, positions[8], 1)
        for queue in [None] + sorted(positions):
            data = bytearray(baseline)
            if queue is not None:
                position = positions[queue]
                struct.pack_into("<I", data, position,
                                 struct.unpack_from("<I", data, position)[0] + 1)
            wrong = failures(data)
            assert wrong, f"An allocation below the proposed minimum survived: {queue}"
            print(f"Extra slot at {queue}: refuted by {', '.join(wrong)}")
        print("All 13 allocations adding fewer than two slots fail a fixed witness.")
        print("Only q8 changes, 1 -> 3; total 42 -> 44. Both witnesses pass.")


if __name__ == "__main__":
    main()
