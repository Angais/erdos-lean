"""Recompute the nine finite height inequalities using Python 3.9+.

This independent arithmetic check reads the table and Lean prime lists.
The general proof and all certificate checks are also contained in Lean.
"""

from fractions import Fraction
from math import isqrt, lcm
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "ErdosNotes" / "P295Height.lean"
W = 10**7
EXPECTED = {
    (100, 10_000): 185,
    (100, 1_000_000): 183,
    (100, 60_000_000): 181,
    (300, 90_000): 552,
    (300, 27_000_000): 545,
    (300, 5_000_000_000): 539,
    (1000, 1_000_000): 1823,
    (1000, 1_000_000_000): 1802,
    (1000, 100_000_000_000_000): 1780,
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def primes(lo, hi):
    sieve = bytearray([1]) * (hi+1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(hi)+1):
        if sieve[p]:
            for i in range(p*p, hi+1, p):
                sieve[i] = 0
    return [p for p in range(lo, hi+1) if sieve[p]]


def check(row, source):
    n, h, b, m, r, a, d, c, size, total, lower = row
    tag = f"{n}_{h}"
    require(EXPECTED.get((n, h)) == lower, f"Unexpected claim at {tag}")
    require(0 < n <= b <= h and 0 < m <= b < m*m and 1 <= r, "Invalid interval")
    require(h < m**(r+1), "Too many primes may share a denominator")
    require(a > 0 and d == lcm(*range(1, a+1)), "Invalid common denominator")
    require(0 <= r*c <= W - (b*W//(m*m) + 1), "Invalid shared charge")
    test = sum(d//i for i in range(1, a+1))
    band = primes(m, b)
    require(len(band) == size, "Incorrect prime count")
    lists = re.findall(rf"private def band_{tag} : Finset ℕ :=\s*\{{([^}}]*)\}}", source)
    require(len(lists) == 1, f"Missing or repeated prime list at {tag}")
    require([int(p) for p in lists[0].split(",")] == band, f"Prime list mismatch at {tag}")
    call = f"capped_lower {n} {h} {b} {W} {m} {r} {c} {a} {d} {lower-1} band_{tag}"
    require(source.count(call) == 1, f"Certificate mismatch at {tag}")
    cost = 0
    for p in band:
        x = p * (1 + (n-1)//p)
        y = p * (a+1)
        require(n <= x <= b < y and test < p, f"Prime test failed at {p}")
        charge = min(b*W//x-W, W-(b*W//y+1), c)
        require(0 <= charge <= min(Fraction(b*W, x)-W, W-Fraction(b*W, y)),
                f"Incorrect rounding at {p}")
        cost += charge
    rounded = sum(b*W//i + 1 for i in range(n, b+1))
    exact = sum(Fraction(b*W, i) for i in range(n, b+1))
    require(exact <= rounded <= exact + (b+1-n), "Incorrect interval rounding")
    require(total == b*W + (b+1-n)*W + cost - rounded, f"Incorrect total at {tag}")
    require((lower-1)*W < total <= lower*W, f"Incorrect lower bound at {tag}")
    print(f"N={n:4} H={h:15} primes={size:3} T={total:11} lower={lower:4}")


def main():
    source = LEAN.read_text(encoding="utf-8")
    note = (HERE / "height.md").read_text(encoding="utf-8")
    rows = []
    for line in note.splitlines():
        if line.startswith("| ") and line.count("|") == 12 and line[2].isdigit():
            rows.append(tuple(map(int, line.strip("|").split("|"))))
    require(len(rows) == len(EXPECTED), "Wrong number of rows")
    require({row[:2] for row in rows} == set(EXPECTED), "Missing or unexpected row")
    for row in rows:
        check(row, source)
    print(f"Verified {len(rows)} height certificates.")


if __name__ == "__main__":
    main()
