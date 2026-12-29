#!/usr/bin/env python3
"""Exact supplementary tests for Unit distances in high even dimensions.

Run with Python 3.9 or newer. This sample check has no proof authority.
All directions use primitive integer coordinates, so orthogonality and
distinctness of the normalized, scaled points require no floating point.
"""

from fractions import Fraction
from itertools import combinations
from math import comb, gcd

MIN_EVEN = 28


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def orbit(k):
    """The quarter-turn orbit of (1,k) in a coordinate plane."""
    return ((1, k), (-k, 1), (-1, -k), (k, -1))


def construction(d, n):
    """Return mutually orthogonal blocks, one per plane plus an optional axis."""
    odd = d % 2
    even = d - odd
    h, extra = divmod(n - 2 * odd, 2 * even)
    require(d >= 2 and h >= 0, (d, n))
    base = tuple(v for k in range(h) for v in orbit(k))
    blocks = []
    for i in range(even // 2):
        take = sum(max(0, min(2, extra - offset - 2 * i)) for offset in (0, even))
        blocks.append(base + orbit(h)[:take])
    if odd:
        blocks.append(((1, 0), (-1, 0)))
    return blocks


def count_exceptions(blocks, n):
    """At radius 1/sqrt(2), distance one is equivalent to zero dot product."""
    require(sum(map(len, blocks)) == n, "incorrect cardinality")
    result = 0
    for block in blocks:
        require(all(gcd(x, y) == 1 for x, y in block), "nonprimitive direction")
        require(len(set(block)) == len(block), "repeated point")
        result += sum(a * x + b * y != 0
                      for (a, b), (x, y) in combinations(block, 2))
    return result


def even_loss(d, n):
    """Spherical formula including the h=0 layer."""
    h = n // (2 * d)
    return max(4 * h * n - h * (4 * h + 3) * d,
               (4 * h + 1) * (n - (h + 1) * d))


def lenz_unit_count(d, n):
    """The balanced multipartite expression of Swanepoel, Proposition 9."""
    p = d // 2
    size, larger = divmod(n, p)
    turan = comb(n, 2) - (p - larger) * comb(size, 2) - larger * comb(size + 1, 2)
    residual = n % (2 * d)
    return turan + n - min(residual, p, 2 * d - residual)


def four_slopes(d, n):
    """Maximum of the four supporting lines in Theorems 2 and 4."""
    odd = d % 2
    return max(4 * n - 7 * d, 5 * n - 10 * d + odd,
               8 * n - 22 * d + 7 * odd, 9 * n - 27 * d + 10 * odd)


def check_examples():
    cases = (
        (5, 14, 70), (6, 18, 123), (11, 42, 760), (14, 84, 3108),
        (15, 72, 2303), (17, 82, 3032), (17, 98, 4320),
        (50, 130, 8215), (100, 3700, 6711750),
    )
    for d, n, unit_pairs in cases:
        got = comb(n, 2) - count_exceptions(construction(d, n), n)
        require(got == unit_pairs, ("example", d, n, got, unit_pairs))
    for block in [((1, 0), (1, 0)), ((2, 0), (0, 1)), ((0, 0), (1, 1))]:
        try:
            count_exceptions([block], 2)
        except AssertionError:
            continue
        raise AssertionError(("control was accepted", block))
    print(f"{len(cases)} numerical examples and 3 rejection controls passed")


def check_constructions():
    checked = 0
    for d in range(2, 41):
        lo, hi = (2 * d, 6 * d - 4) if d % 2 else (0, 8 * d + 1)
        for n in range(lo, hi + 1):
            got = count_exceptions(construction(d, n), n)
            if d % 2 == 0:
                require(got == even_loss(d, n), ("even", d, n, got))
            if 2 * d <= n <= 6 * d - 4 * (d % 2):
                require(got == four_slopes(d, n), ("intervals", d, n, got))
            checked += 1
    print(f"{checked} exact constructions passed")

    checked = 0
    for d in range(6, 161, 2):
        for h in (1, 2, 3, 5, 10, 1000000):
            for residual in range(2 * d):
                n = 2 * h * d + residual
                require(comb(n, 2) - even_loss(d, n) == lenz_unit_count(d, n),
                        ("Lenz formula", d, n))
                checked += 1
    print(f"{checked} comparisons with the Lenz formula passed")


def check_distribution():
    for slope in range(21, 81):
        def cdf(t):
            return min(1, Fraction(2 * t, slope + t - 2))

        distribution = [((slope + k + 2) // 2, cdf(k + 1) - cdf(k))
                        for k in range(slope - 2)]
        require(sum(p for s, p in distribution) == 1, ("mass", slope))
        require(all(p >= 0 and slope + 1 <= 2 * s < 2 * slope
                    for s, p in distribution), ("support", slope))
        for a in range(slope + 1):
            cost = max(a - 2, 0) * sum(p for s, p in distribution if a <= s)
            require(cost <= slope - a, ("position", slope, a))
        for u in range(slope + 1):
            cost = sum(p for s, p in distribution if 2 * s < slope + u + 1)
            require(cost * (slope - 1) <= 2 * u, ("discard", slope, u))
    print("60 threshold distributions passed")


def check_bridge():
    checked = 0
    for d in range(MIN_EVEN, 301):
        for slope in range(4, 3 * d + 2):
            if slope % 4 > 1:
                continue
            c = slope * (slope + 3) // 4
            parity = (d % 2) * (slope - 4 if d >= 60 else min(1, slope - 4))
            low = 4 * slope + 7 <= 3 * d if d < 60 else 3 * slope < 2 * (d + 2)
            if low:
                num = (slope ** 2 - slope - 1) * (slope + 1) * (d + 2)
                require(num // (4 * slope - 6) <= c * d - parity,
                        ("low", d, slope))
            elif (d, slope) == (28, 20):
                require(4 * slope * (slope + 1) * (d + 2) + (d + 4) ** 2
                        <= 16 * c * d, "boundary")
            else:
                extra = d if slope == 21 else 0
                require((slope == 21 and d <= 30)
                        or (slope >= 24 and 3 * slope >= 2 * (d + 2)),
                        ("cases", d, slope))
                require(2 * (d + 2) <= 3 * slope + 4
                        and 2 * (d + 2) + 20 < 4 * slope + 3 * extra,
                        ("high start", d, slope))
                if d >= 30 or extra:
                    require(16 * slope + 9 * d + 63 < slope * d + 9 * extra,
                            ("high end", d, slope))
                else:
                    require(slope * (d - 16) > 6 * d + 118, ("small high", d, slope))
                    require(all(p * (slope - 1 + 40 - 2 * p) <= 22 * (slope - 1)
                                for p in range(21)), ("auxiliary", d, slope))
                k = slope - (1 if slope % 4 else 3)
                ck = k * (k + 3) // 4
                n_max = (slope * d + extra - 1) // 2
                require((slope - k) * (n_max + 1) <= (c - ck) * d,
                        ("induction", d, slope))
            checked += 1
    print(f"{checked} dimension and slope comparisons passed")


if __name__ == "__main__":
    check_examples()
    check_constructions()
    check_distribution()
    check_bridge()
