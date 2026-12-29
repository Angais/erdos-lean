"""Cross-check the integer inversion against direct maximization over splits.

This is an arithmetic regression test. The synthetic rows test the formulas
even when the two side sizes are much larger than the polynomial cutoff.
They do not purport to represent actual triangle-free graphs.
"""
from math import isqrt
from random import Random


def first(h, row, v, cutoff):
    m, a, b, c = row
    M = max(a, b)
    bend = m+2*M
    if m == h+1:
        if v > c:
            return 0
        k = bend-isqrt(4*(c-v)+3)
    elif v <= c+M:
        k = bend+1-isqrt(4*(c+M-v)+3)
    else:
        k = m+2*(v-c)
    return max(cutoff, m+a+b, k)


def direct(h, row, n):
    m, a, b, c = row
    if n < m+a+b:
        return None
    # Maximize the actual cross product with both side-size constraints.
    return c + max(x*(n-m-x) for x in range(a, n-m-b+1)) - (n-h-1)**2//4


def check():
    random = Random(934011)
    count = 0
    for h in range(1, 13):
        for m in (h, h+1):
            for _ in range(300):
                a, b = random.randint(1, 95), random.randint(1, 95)
                c = random.randint(-150, 100)
                row = m, a, b, c
                cutoff = random.randint(h+1, 250)
                for v in (c-100, c-1, c, c+1, c+max(a,b)-1, c+max(a,b),
                          c+max(a,b)+1, random.randint(-175, 300)):
                    n = first(h, row, v, cutoff)
                    if n == 0:
                        assert m == h+1 and c < v
                        assert direct(h, row, 1000) < v
                    else:
                        assert n >= cutoff and direct(h, row, n) >= v
                        if n > cutoff:
                            old = direct(h, row, n-1)
                            assert old is None or old < v
                    count += 1
    print(count, "inverse checks passed")


if __name__ == "__main__":
    check()
