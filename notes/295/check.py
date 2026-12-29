"""Verify the finite upper bounds, the 100 gap and the 1000 recipe.

Run with Python 3.9 or later. No external packages or files outside this folder.
"""

import argparse
import json
from fractions import Fraction
from math import gcd, lcm, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent
SAMPLES = {125: 225, 150: 270, 175: 315, 200: 360, 225: 405, 250: 450,
           275: 494, 300: 538, 1000: 1777}
BRADY = {100: 191, 300: 556, 1000: 1783}
TABLE = {100: (171, 180, 311), 300: (515, 538, 966), 1000: (1718, 1777, 3477)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_keys(items):
    result = {}
    for k, v in items:
        require(k not in result, f"Duplicate key {k}")
        result[k] = v
    return result


def read(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"),
                      object_pairs_hook=unique_keys)


def check_expansion(n, ds):
    require(type(ds) is list and ds, f"Empty or invalid row at {n}")
    require(all(type(d) is int for d in ds), f"Invalid denominator type at {n}")
    require(ds[0] == n, f"Incorrect first denominator at {n}")
    require(all(a < b for a, b in zip(ds, ds[1:])), f"Invalid order at {n}")
    common = lcm(*ds)
    require(sum(common // d for d in ds) == common, f"Incorrect sum at {n}")
    require(sum(Fraction(1, d) for d in ds) == 1, f"Rational check failed at {n}")


def crossing(n, cap):
    """First t with sum(1/d for d in range(n, n+t)) >= 1."""
    den = lcm(*range(n, n + cap))
    num = 0
    for t in range(1, cap + 1):
        num += den // (n + t - 1)
        if num >= den:
            return t
    raise ValueError(f"No crossing by {cap} terms at {n}")


def small_partitions(total, largest):
    """Positive parts in descending order, allowing an unused budget."""
    yield ()
    for part in range(1, min(total, largest) + 1):
        for suffix in small_partitions(total - part, part):
            yield (part,) + suffix


def check_100_gap():
    """Find the largest reciprocal sum strictly below 1 with at most 171 terms.

    The README proves that any contender must use 171 terms and have a
    total offset at most 8 from the consecutive list. This enumeration is
    independent of the recursive interval cuts in the Lean proof.
    """
    base = sum(Fraction(1, d) for d in range(100, 271))
    target = sum(Fraction(1, d) for d in range(100, 273) if d not in (264, 271))
    scale = 10**14
    require(sum(scale // d for d in range(100, 271)) == scale + 11_081_499_447,
            "Incorrect harmonic comparison")
    require(Fraction(110814, 10**9) < base - 1 < Fraction(110815, 10**9),
            "Incorrect harmonic enclosure")
    require(base - target == Fraction(8, 264 * 272), "Incorrect target")
    require(Fraction(7, 264 * 265) < base - 1, "Invalid seven-step bound")
    require(Fraction(1, 263) - Fraction(1, 271) > base - target, "Invalid eight-step bound")
    balanced = Fraction(1, 265) + Fraction(1, 270) - Fraction(1, 271) - Fraction(1, 272)
    require(balanced < base - 1, "Invalid balanced bound")
    require(base - Fraction(1, 270) < target < 1, "Invalid 170-term bound")
    require(base - Fraction(9, 270 * 279) < target, "Invalid offset cutoff")
    candidates = []
    for offsets in small_partitions(8, 8):
        loss = sum(Fraction(x, (270 - i) * (270 - i + x))
                   for i, x in enumerate(offsets))
        candidates.append(base - loss)
    require(len(candidates) == 67, "Wrong number of partitions")
    require(max(s for s in candidates if s < 1) == target, "Incorrect maximum")
    require(target + Fraction(1, 1_700_000) < 1, "Insufficient gap at 100")
    print("Verified the exact maximum at 100 over 67 small partitions.")


def replay(data):
    """Rebuild the largest witness from its short recipe, without bounds.json."""
    n = data["cutoff"]
    require(n == 1000, "Incorrect recipe cutoff")
    base = lcm(*range(1, data["grid"] + 1))
    omit = set(data["omit"])
    ds = [d for d in range(n, data["head_end"] + 1) if base % d == 0 and d not in omit]
    require(len(ds) == 1721 and len(omit) == 20, "Unexpected initial block")
    pairs = data["pairs"]
    require(len(pairs) == 22 and len(data["steps"]) == 54, "Unexpected recipe length")
    require(all(0 < x < y and y - x <= 2 for x, y in pairs), "Invalid pair")
    grid = lcm(base, (1 << data["twos"]) * prod(x * y for x, y in pairs))
    r = grid - sum(grid // d for d in ds)
    require(0 < r * ds[-1] < grid, "Invalid head deficit")
    require((r << 52) < grid < (r << 53), "Unexpected initial block accuracy")
    for j, z in data["steps"]:
        require(0 <= j <= len(pairs) and z > 0, "Invalid step")
        used = pairs[:j]
        lo = prod(x for x, y in used)
        hi = prod(y for x, y in used)
        require(grid % (z * lo * hi) == 0, "Invalid base divisor")
        if r * r > grid:
            # Search on the denominator side, always keeping 1/d <= r/grid.
            d = z * hi
            for x, y in used:
                candidate = d // y * x
                if candidate * r >= grid:
                    d = candidate
        else:
            # Search on the numerator side, keeping v <= r.
            v = z * lo
            for x, y in used:
                candidate = v // x * y
                if candidate <= r:
                    v = candidate
            require(grid % v == 0, "Invalid numerator")
            d = grid // v
        require(d > ds[-1] and grid % d == 0, "Invalid next denominator")
        ds.append(d)
        r -= grid // d
        require(r > 0, "Expected a positive residual")
    g = gcd(r, grid)
    a, b = r // g, grid // g
    u, v = data["finish"]
    require(u > v > 0 and b % u == b % v == 0 and u + v == a, "Invalid final pair")
    require(grid.bit_length() == 3565, "Incorrect grid size")
    return ds + [b // u, b // v]


def negative_tests(n, ds):
    """A malformed certificate must fail even when Python runs with -O."""
    for bad in ([n - 1] + ds[1:], [ds[1], ds[0]] + ds[2:], ds + [ds[-1]],
                ds[:-1], ds[:-1] + [ds[-1] + 1]):
        try:
            check_expansion(n, bad)
        except ValueError:
            continue
        raise RuntimeError(f"Accepted a corrupted row at {n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="print every cutoff")
    args = parser.parse_args()
    check_100_gap()
    rows = read("bounds.json")
    ns = list(range(32, 101)) + sorted(SAMPLES)
    require(set(rows) == {str(n) for n in ns}, "Unexpected set of cutoffs")
    print("   N   h(N)  terms   gap   bits in largest denominator")
    for n in ns:
        ds = rows[str(n)]
        check_expansion(n, ds)
        negative_tests(n, ds)
        m = len(ds)
        h = crossing(n, m)
        if n <= 100:
            require(m <= min(h + 9, 2 * n - 5), f"Range bound failed at {n}")
        else:
            require(m == SAMPLES[n], f"Unexpected sample length at {n}")
        if n >= 100:
            require(5 * m <= 9 * n, f"Sample bound failed at {n}")
        if n in BRADY:
            require((h, m, ds[-1].bit_length()) == TABLE[n], f"Table mismatch at {n}")
            require(m < BRADY[n], f"Comparison failed at {n}")
        if args.all or n >= 100 or n in (32, 60):
            print(f"{n:4} {h:6} {m:6} {m-h:5} {ds[-1].bit_length():8}")
    subtotal = sum(len(rows[str(n)]) for n in range(32, 61))
    earlier_cap = sum(2 * n - 3 for n in range(23, 32))
    require(subtotal == 2452 and 2973 - earlier_cap - subtotal == 62,
            "Aggregate comparison mismatch")
    require(replay(read("recipe.json")) == rows["1000"], "Recipe mismatch")
    print(f"Verified {len(ns)} expansions, {5 * len(ns)} negative tests and the 1000 recipe.")


if __name__ == "__main__":
    main()
