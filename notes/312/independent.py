"""Audit the positive-denominator estimate with exact attainable numerators.

Uses no rounded values, no bit vectors, no imported certificate and no Lean.
Run with Python 3.9+ from any working directory.
"""
from fractions import Fraction
from math import lcm, prod

D = 15
L = lcm(*range(1, D))
assert L == 360360
U = L // 30
CUT = 28 * U
END = 59 * U
bounds = {q: min(v for v in range(2, q + 1) if q % v == 0) for q in range(2, D)}
total = prod(bounds.values())
seen = terminal = closed = 0
highest = {}
def target(x):
    return max(min(25*U, x), min(26*U, x - 10*U),
               min(27*U, x - 15*U), min(28*U, x - 20*U))

def check(q, x, sums, terms):
    global seen, terminal, closed
    b = max(sums)
    if b > CUT:
        seen += prod(bounds[z] for z in range(q, D))
        closed += 1
        return
    if q == D:
        seen += 1
        terminal += 1
        assert b >= target(x), (terms, b, x, target(x))
        assert x <= END, (terms, b, x)
        # Keep the largest mass with a prescribed maximum.
        if x > highest.get(b, (-1, ()))[0]:
            highest[b] = x, terms
        return
    for multiplicity in range(bounds[q]):
        check(q + 1, x, sums, terms)
        w = L // q
        sums = sums | {v + w for v in sums if v + w <= L}
        x += w
        terms += (q,)

def test():
    check(2, 0, {0}, ())
    assert seen == total
    print('covered', total, 'compressed multiplicity patterns')
    print(terminal, 'exact terminal cores and', closed, 'pruned subtrees')
    for num, ceiling in [(25, 35), (26, 41), (27, 47), (28, 59)]:
        x, t = highest[num*U]
        assert x == ceiling*U
        print('maximal mass', Fraction(x, L), 'at', Fraction(num, 30), 'attained by', t)
    # Exact profile by lower hull of f_C(K) = b(C) + max(0,K−mass(C)).
    # Curves have slopes 0 or 1. Checking each candidate at each breakpoint
    # and at its kink implies the comparison on the entire real interval.
    vertices = [x*U for x in (30, 35, 36, 41, 42, 47, 48, 59)]
    for b,(x,t) in highest.items():
        for k in vertices + [x]:
            if 30*U <= k <= END:
                assert b + max(0,k-x) >= target(k)
    for k in vertices:
        assert min(b + max(0, k-x) for b,(x,t) in highest.items()) == target(k)
    print('exact profile on [1,59/30] verified')

if __name__ == '__main__':
    test()
