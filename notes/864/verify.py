"""Cross-check the finite witnesses for Erdős problem 864 with Python 3.

Run from the repository root, optionally passing a path to the certificate
source file. The script independently counts unordered pairs including the
diagonal from the explicit list literals. Run Lean separately to verify
the proof terms and statements.
"""

import argparse
import re
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path


def check(limit, size, exception, entries):
    if any(type(x) is not int or not 1 <= x <= limit for x in entries):
        raise ValueError("outside the prescribed integer interval")
    if len(entries) != size or len(set(entries)) != size:
        raise ValueError("wrong number of distinct entries")

    counts = Counter(a + b for a, b in combinations_with_replacement(entries, 2))
    if sum(counts.values()) != size * (size + 1) // 2:
        raise ValueError("incomplete pair count")
    for total, multiplicity in counts.items():
        if total != exception and multiplicity > 1:
            raise ValueError(f"{total} has {multiplicity} representations")
    return counts


def controls():
    if check(3, 3, 4, [1, 2, 3])[4] != 2:
        raise RuntimeError("missed the collision of 1+3 and 2+2")
    if check(4, 3, 9, [4, 2, 1])[9] != 0:
        raise RuntimeError("a Sidon set must pass with an unused exception")
    for trial in [
        (3, 3, 5, [1, 2, 3]),       # different exception
        (4, 4, 4, [1, 2, 3, 4]),    # multiple repeated sums
        (2, 2, 2, [1, 1]),          # repeated element
        (2, 1, 3, [1, 2]),          # wrong size
        (3, 2, 3, [0, 3]),          # too small
        (3, 2, 5, [1, 4]),          # too large
    ]:
        try:
            check(*trial)
        except ValueError:
            continue
        raise RuntimeError(f"accepted invalid control {trial}")


def read_literals(source):
    pattern = re.compile(
        r"\bdef\s+marks_(\d+)_(\d+)\s*:\s*List\s+Nat\s*:=\s*\[\s*"
        r"(\d+(?:\s*,\s*\d+)*)\s*,?\s*\]"
    )
    matches = pattern.findall(source)
    if len(matches) != 2 or len(matches) != len(re.findall(r"\bdef\s+marks_", source)):
        raise ValueError("expected two readable certificate literals")
    for n, k, body in matches:
        yield int(n), int(k), [int(item) for item in body.split(",")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?", default=Path("ErdosNotes/P864.lean"))
    source = parser.parse_args().source.read_text(encoding="utf-8")
    controls()
    print("Controls passed")
    print("N  k  pairs  distinct_sums  exception  multiplicity")
    expected = {(313, 27): (314, 14), (410, 30): (411, 15)}
    for n, k, entries in read_literals(source):
        if (n, k) not in expected:
            raise ValueError("duplicate or unknown parameters")
        e, r = expected.pop((n, k))
        counts = check(n, k, e, entries)
        if counts[e] != r:
            raise ValueError(f"{e} should have multiplicity {r}")
        print(n, k, sum(counts.values()), len(counts), e, counts[e])


if __name__ == "__main__":
    main()
