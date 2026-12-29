"""Reconstruct three algebraic point sets in SymPy. This script is optional."""
import json
from collections import Counter
from pathlib import Path

import sympy as s

a, b, c = s.symbols('a b c')


def unit(t):
    return ((1 - 3*t*t)/(1 + 3*t*t), 2*t/(1 + 3*t*t))


def times(p, q):
    x, y = p
    u, v = q
    return (x*u - 3*y*v, x*v + y*u)


def evaluate(row, directions):
    x, y = row[0]
    for coeff, z in zip(row[1:], directions, strict=True):
        u, v = times(coeff, z)
        x += u
        y += v
    return x, y


def representative(p, P):
    x, y = s.cancel(p).as_numer_denom()
    return s.rem(x * s.invert(y, P, a, domain=s.QQ), P, a, domain=s.QQ)


def coefficients(p):
    return [int(z) for z in reversed(s.Poly(p, a, domain=s.ZZ).all_coeffs())]


def export(P, rows, directions, expected):
    def reduce(p):
        return representative(p, P)

    vectors = [(reduce(x), reduce(y)) for x, y in directions]
    points = [(reduce(x), reduce(y)) for x, y in (evaluate(row, vectors) for row in rows)]
    denominator = s.ilcm(*(s.denom(k) for pt in points for v in pt
                           for k in s.Poly(v, a).all_coeffs()))
    residues = [[s.rem((x-u)**2 + 3*(y-v)**2, P, a, domain=s.QQ)
                 for x, y in points[:j]] for j, (u, v) in enumerate(points)]
    for n, units, cap in expected:
        counts = Counter(q for row in residues[:n] for q in row)
        assert counts[0] == 0 and counts.pop(4) == units and max(counts.values()) == cap
        print(n, 'points, unit pairs =', units, 'other multiplicities at most', cap)
    payload = [coefficients(P), int(denominator),
               [[coefficients(denominator * x), coefficients(denominator * y)]
                for x, y in points]]
    filename = Path(__file__).with_name('models') / f'{len(points)}.json'
    filename.parent.mkdir(exist_ok=True)
    filename.write_text(json.dumps(payload) + '\n')
    print(filename.name, 'D =', denominator)


# Each coefficient pair (x,y) stands for x + y sqrt(-3).
O, T, M = (0, 0), (2, 0), (-2, 0)
A, B, C, F = (1, -1), (-1, -1), (-1, 1), (1, 1)


def thirteen():
    P = a**4 - 36*a**2 + 64
    r = (a + 8/a)/2
    t = (a - 8/a)/2
    directions = [(-r/4, -s.Rational(1, 4)), times((-r/8, s.Rational(3, 8)), (1, 1/t))]
    rows = [(x, y, T) for y in (O, M, C) for x in (A, B, O, (0, -2))]
    export(P, rows + [(O, O, O)], directions, [(13, 29, 5)])


def equation(row):
    x, y = evaluate(row, (unit(a), unit(b), unit(c)))
    numerator = s.cancel(x*x + 3*y*y - 4).as_numer_denom()[0]
    return s.Poly(numerator, a, b, c).primitive()[1].as_expr()


def solve_linear(x, y, var, P):
    p = s.prem(x, y, var)
    assert s.degree(p, var) == 1
    return representative(-p.subs(var, 0) / p.coeff(var), P)


def fourteen():
    U = (-4, 0)
    rows = [
        (O, M, T, O), (M, M, T, O), (O, U, T, O), (M, U, T, O),
        (C, M, T, O), (C, U, T, O), (B, M, T, O), (B, U, T, O),
        (C, M, T, M), (F, C, A, C), (C, U, T, M), (F, (-3, 1), A, C),
        (O, M, O, O), (O, O, O, O),
    ]

    f, g, h = map(equation, [(M, U, T, O), ((-2, -2), B, F, A), (M, B, F, B)])
    R = s.resultant(g, h, c)
    S = s.resultant(f, R, b)
    P = max(s.factor_list(S)[1], key=lambda pe: s.degree(pe[0], a))[0]

    u = solve_linear(R, f, b, P)

    def substitute(p):
        return sum(s.rem(s.Poly(v, b).eval(u), P, a, domain=s.QQ) * c**j
                   for (j,), v in s.Poly(p, c).terms())

    v = solve_linear(substitute(g), substitute(h), c, P)
    export(P, rows, [unit(a), unit(u), unit(v)], [(14, 29, 2)])


def larger():
    G, H, K = (-3, -1), (-4, 0), (-3, 1)
    rows = [
        (M, T, O, T), (H, T, O, T), (M, O, O, T), (H, O, O, T),
        (G, T, O, T), (G, O, O, T), (M, A, O, T), (H, A, O, T),
        (G, A, O, T), (M, T, M, T), (B, T, M, T), (G, T, M, T),
        (M, O, O, O), (C, O, O, O), (O, O, O, O), (F, O, O, O),
        (H, T, M, T), (K, O, O, O), (O, T, M, T), (K, O, O, T),
    ]
    f, g, h = map(equation, [(K, M, T, O), (G, A, O, T), (B, T, M, T)])
    R = s.resultant(f, h, b)
    S = s.resultant(g, R, c)
    P = max(s.factor_list(S)[1], key=lambda pe: s.degree(pe[0], a))[0]
    v = solve_linear(R, g, c, P)
    u = solve_linear(s.expand(h.subs(c, v)), f, b, P)
    vectors = [unit(a), unit(u), unit(v)]
    export(P, rows, vectors,
           [(15, 33, 3), (16, 36, 3), (17, 39, 3),
            (18, 42, 3), (19, 45, 4), (20, 49, 5)])

    # Six translates of the same four-point rhombus. The last three
    # entries are postponed so that every prefix from 21 to 24 works.
    corners = [H, G, M, B]
    offsets = [(F, O, O, O), (F, O, T, O), (O, T, O, T),
               (M, A, O, T), (A, T, O, F), (T, F, A, F)]
    later = [(2, 3), (1, 3), (5, 3)]

    def point(i, j):
        (x, y), *coeffs = offsets[i]
        h, k = corners[j]
        return ((x+h, y+k), *coeffs)

    order = [(i, j) for i in range(6) for j in range(4) if (i, j) not in later]
    export(P, [point(i, j) for i, j in order + later], vectors,
           [(21, 53, 5), (22, 56, 5), (23, 60, 5), (24, 64, 6)])


if __name__ == '__main__':
    thirteen()
    fourteen()
    larger()
