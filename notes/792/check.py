"""Verify the finite sum-free certificates and disjoint block arithmetic.

Run with Python 3.10+ and the standard library. The literal search below
does not use a solver, the Lean bitsets, or the suffix method in enumerate.py.
"""
from fractions import Fraction
from itertools import combinations


# The five signed examples.
A31 = (-22, -20, -16, -14, -11, -10, -8, -7, -6, -5, -4, -3, -2, 1, 2,
       4, 6, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 28, 30, 32, 34)
A34 = (-20, -16, -12, -10, -8, -6, -4, -2, 1, 2, 3, 4, 5, 6, 7, 8, 9,
       10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 28, 30, 34, 40)
A39 = (-25, -20, -18, -16, -14, -12, -10, -9, -8, -6, -5, -4, -3, 1, 2,
       3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22,
       24, 27, 30, 32, 36, 40)
A42 = (-25, -21, -20, -18, -16, -14, -12, -10, -9, -8, -6, -5, -4, -3,
       1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20,
       21, 22, 24, 26, 27, 30, 32, 36, 40, 42)
A45 = (-30, -26, -24, -22, -20, -16, -15, -14, -13, -12, -11, -10,
       -8, -6, -5, -4, -3, -2, -1, 2, 4, 6, 8, 10, 11, 12, 14, 16,
       17, 18, 19, 20, 22, 24, 25, 28, 30, 32, 34, 36, 38, 40, 48, 50, 60)

# Earlier small examples used for the uniform bound. See the accompanying note.
A2 = (1, 2)
A7 = (2, 3, 4, 5, 6, 8, 10)
A10 = (1, 2, 3, 4, 5, 6, 8, 9, 10, 18)
A23 = (-16, -14, -12, -10, -8, -7, -6, -5, -4, -3, -2, -1,
       2, 4, 8, 9, 10, 11, 15, 18, 20, 22, 30)
A26 = (-30, -24, -22, -20, -18, -15, -14, -12, -11, -10, -9, -8, -7,
       -6, -4, -3, -2, 1, 2, 4, 5, 6, 8, 10, 12, 16)

BLOCKS = {
    2: (A2, 1), 7: (A7, 3), 10: (A10, 4), 23: (A23, 9), 26: (A26, 10),
    31: (A31, 12), 34: (A34, 13), 39: (A39, 15), 42: (A42, 16), 45: (A45, 17),
}

# Each new nonzero integer extends at least one of these four maximum sets.
EXTENSIONS = {
    31: (
        (-22, -14, -10, -6, -2, 2, 6, 10, 14, 18, 30, 34),
        (-16, -7, -6, -5, -4, 4, 6, 15, 16, 17, 18, 28),
        (-16, -14, -11, -6, -4, 1, 4, 6, 9, 14, 16, 34),
        (-22, -8, -7, -3, -2, 2, 8, 12, 17, 18, 28, 32),
    ),
    34: (
        (-12, -8, -2, 2, 3, 7, 8, 12, 13, 17, 18, 22, 28),
        (-16, -6, -4, 1, 4, 6, 9, 11, 14, 19, 21, 24, 34),
        (-8, -2, 2, 3, 8, 13, 14, 18, 19, 24, 30, 34, 40),
        (-16, -6, -4, 5, 6, 7, 8, 17, 18, 19, 28, 30, 40),
    ),
    39: (
        (-25, -9, -5, -3, 1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 27),
        (-20, -9, -5, -3, 1, 3, 5, 7, 9, 20, 22, 24, 30, 32, 36),
        (-20, -18, -16, -14, -12, -5, -3, 1, 3, 5, 12, 16, 18, 20, 27),
        (-25, -10, -9, -6, 2, 5, 6, 9, 13, 17, 20, 21, 24, 32, 36),
    ),
    42: (
        (-25, -21, -9, -5, -3, 1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 27),
        (-9, -5, -3, 1, 3, 5, 7, 9, 11, 24, 26, 30, 32, 36, 40, 42),
        (-25, -21, -20, -14, -9, -8, -3, 2, 3, 8, 9, 15, 20, 21, 26, 32),
        (-25, -21, -20, -9, -8, -6, 6, 7, 8, 9, 10, 21, 22, 24, 36, 40),
    ),
    45: (
        (-30, -26, -22, -14, -10, -6, -2, 2, 6, 10, 14, 18, 22, 30, 34, 38, 50),
        (-16, -15, -14, -13, -12, -11, -10, 11, 12, 14, 16, 17, 18, 19, 20, 48, 50),
        (-30, -26, -24, -22, -20, -5, -3, -1, 20, 22, 24, 28, 30, 32, 34, 36, 38),
        (-24, -22, -20, -16, -15, -14, -13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 60),
    ),
}

# In each pair, the two maximum subsets use disjoint sets of absolute values.
PAIRS = {
    31: (
        (1, -2, -5, -8, 8, -11, -14, 14, 17, -20, 20, 30),
        (-3, -4, 4, 9, -10, 10, 15, -16, 16, -22, 28, 34),
    ),
    34: (
        (1, 3, -8, 8, -10, 10, -12, 12, 14, 19, 21, 30, 34),
        (-2, 2, 5, -6, 6, 9, 13, -16, 17, -20, 20, 24, 28),
    ),
    39: (
        (1, -3, 3, -5, 5, 7, -16, 16, -18, 18, -20, 20, 22, 24, 30),
        (2, -6, 6, -9, 9, -10, 10, 13, -14, 17, 21, -25, 32, 36, 40),
    ),
    42: (
        (1, -3, 3, -5, 5, 7, -16, 16, -18, 18, -20, 20, 22, 24, 26, 30),
        (2, -6, 6, -9, 9, -10, 10, 13, -14, 17, -21, 21, -25, 32, 36, 40),
    ),
    45: (
        (-1, -3, -5, -20, 20, -22, 22, -24, 24, -26, 28, -30, 30, 32, 34, 36, 38),
        (-10, 10, -11, 11, -12, 12, -13, -14, 14, -15, -16, 16, 17, 18, 19, 40, 48),
    ),
}


def require(condition, label):
    if not condition:
        raise ValueError(label)


def is_sum_free(xs):
    return not any(x + y in xs for x in xs for y in xs)


def exact_size_sets(host, target):
    """Enumerate all sum-free subsets of a specified size, with no solver."""
    pool = tuple(sorted(set(host) - {0}, key=lambda x: (abs(x), x)))

    def visit(selected, candidates):
        if len(selected) == target:
            yield selected
            return
        while len(selected) + len(candidates) >= target:
            x, *candidates = candidates
            new = selected + (x,)
            # The only new relations are those involving x.
            banned = {2 * x}
            if x % 2 == 0:
                banned.add(x // 2)
            for s in selected:
                banned.update((x + s, x - s, s - x))
            yield from visit(new, [y for y in candidates if y not in banned])

    return visit((), pool)


def obstructions(xs):
    return ({x + y for x in xs for y in xs}
            | {x - y for x in xs for y in xs}
            | {x // 2 for x in xs if x % 2 == 0})


def torus_tests(limit):
    """Return distinct middle-third patterns on open intervals between breakpoints."""
    endpoints = {Fraction(0), Fraction(1, 2)}
    for j in range(1, limit + 1):
        for a in range(1, 3 * j // 2 + 1):
            if a % 3:
                endpoints.add(Fraction(a, 3 * j))
    ordered = sorted(endpoints)
    tests = set()
    for left, right in zip(ordered, ordered[1:]):
        p = (left + right) / 2
        a, b = p.numerator, p.denominator
        tests.add(tuple(j for j in range(1, limit + 1)
                        if b < 3 * ((a * j) % b) < 2 * b))
    return sorted(tests)


def check_blocks():
    for n, (host, k) in BLOCKS.items():
        require(len(host) == len(set(host)) == n and 0 not in host, (n, "host"))
        require(not any(exact_size_sets(host, k + 1)), (n, "upper bound"))
        if n not in EXTENSIONS:
            require(any(exact_size_sets(host, k)), (n, "lower bound"))
            continue
        choices = EXTENSIONS[n]
        require(len(choices) == 4, (n, "four choices"))
        left, right = PAIRS[n]
        require(set(map(abs, left)).isdisjoint(map(abs, right)), (n, "pair"))
        require(max(map(abs, host)) <= 60, (n, "size of digits"))
        for s in choices + (left, right):
            require(len(set(s)) == len(s) == k and set(s) <= set(host)
                    and is_sum_free(s), (n, s))
        common = set.intersection(*(obstructions(s) for s in choices))
        require(common <= set(host) | {0}, (n, "obstructions"))
        modulus, residue = {31: (4, 2), 34: (3, 1), 39: (2, 1),
                            42: (2, 1), 45: (4, 2)}[n]
        selected = {x for x in host if x % modulus == residue}
        require(len(selected) == k and is_sum_free(selected), (n, "residue class"))
        tests = torus_tests(max(map(abs, host)))
        best = max(sum(abs(x) in t for x in host) for t in tests)
        require(best <= k, (n, "middle third"))
        print(f"A{n} has maximum {k}. Every new nonzero integer extends a "
              f"listed maximum set. Middle-third maximum {best}.")


def check_uniform():
    # dp[n] is the least total cost using blocks with arbitrary truncation.
    # A nonempty subblock of size m <= d still has cost at most k.
    dp = [0]
    for n in range(1, 61):
        dp.append(min(dp[n - m] + k for d, (_, k) in BLOCKS.items()
                      for m in range(1, min(n, d) + 1)))
    for n, bound in enumerate(dp):
        require(45 * bound <= 17 * n + 60, (n, bound))
        require(n == 15 or 45 * bound <= 17 * n + 54, (n, bound))
    # Every n >= 16 is r + 45m, 16 <= r <= 60. The 45-block has cost 17.
    require(BLOCKS[45][1] == 17, "period")
    print("Uniform bound checked through 60 and under adding a 45-block.")


def controls():
    for sample in ((-2, -1, 0, 1, 2), A31[:10], A34[4:16], A39[-10:],
                   A42[-12:], A45[:11], (-4, -3, -2, 0, 1, 2, 3, 4, 6)):
        for size in range(1, len(sample) + 1):
            slow = {frozenset(s) for s in combinations(sample, size) if is_sum_free(s)}
            fast = {frozenset(s) for s in exact_size_sets(sample, size)}
            require(fast == slow, (sample, size))
    require(set(A39) == set(A42) - {-21, 26, 42}, "deletion")
    print("Control computations passed.")


if __name__ == "__main__":
    controls()
    check_blocks()
    check_uniform()
