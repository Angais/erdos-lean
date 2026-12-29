#!/usr/bin/env python3
"""Independent small-order checks of the finite formula for Erdős 1011.

This script illustrates the mathematics. The Lean proof does not run it.
Use Python 3.10+ and NetworkX for the atlas of unlabelled small cores.
"""
from itertools import combinations, product
from random import Random
from collections import Counter
import networkx as nx


def bits(mask):
    while mask:
        lo = mask & -mask
        yield lo.bit_length() - 1
        mask ^= lo


def labels(adj):
    return [A for A in range(1 << len(adj))
            if all(not A & adj[i] for i in bits(A))]


def proper(adj, k):
    """Normalized proper assignments on the core, up to color names."""
    colors = []

    def step(v, used):
        if v == len(adj):
            yield tuple(colors)
            return
        banned = {colors[i] for i in bits(adj[v] & ((1 << v) - 1))}
        for c in range(min(used + 1, k)):
            if c not in banned:
                colors.append(c)
                yield from step(v + 1, max(used, c + 1))
                colors.pop()

    yield from step(0, 0)


def available(color, A, k):
    mask = (1 << k) - 1
    for v in bits(A):
        mask &= ~(1 << color[v])
    return mask


def extend_one(c, k, X, Y):
    """Test the cuts, taking one eligible color per left label."""
    right = [available(c, B, k) for B in Y]
    if 0 in right:
        return False
    options = [(available(c, A, k), [j for j, B in enumerate(Y) if not A & B]) for A in X]
    options.sort(key=lambda t: (t[0].bit_count(), -len(t[1])))

    def visit(i):
        if i == len(X):
            return True
        mask, js = options[i]
        for col in bits(mask):
            old = [(j, right[j]) for j in js if right[j] & (1 << col)]
            for j, v in old:
                right[j] = v ^ (1 << col)
            if 0 not in right and visit(i + 1):
                return True
            for j, v in old:
                right[j] = v
        return False

    return visit(0)


def completed(adj, X, Y):
    a = list(adj)
    for i, U in enumerate((*X, *Y)):
        n = len(a)
        if i >= len(X):
            for j, V in enumerate(X):
                if not U & V:
                    U |= 1 << (len(adj) + j)
        a.append(U)
        for v in bits(U):
            a[v] |= 1 << n
    return tuple(a)


def edges(adj):
    return sum(A.bit_count() for A in adj) // 2


def triangle_free(adj):
    return all(not a & adj[j] for a in adj for j in bits(a))


def records(adj, X, Y, pool=None):
    w = len(adj) + len(X) + len(Y)
    e = edges(adj) + sum(A.bit_count() for A in (*X, *Y)) + sum(
        not A & B for A in X for B in Y)
    left = {A: A.bit_count() + sum(not A & B for B in Y) for A in (pool or (0, *X))}
    right = {B: B.bit_count() + sum(not A & B for A in X) for B in (pool or (0, *Y))}
    for A, a in left.items():
        for B, b in right.items():
            if A & B or a < len(Y) or b < len(X):
                continue
            assert 0 <= w - a - b <= len(adj)
            yield (w, e, a, b), (A, B)


def value(row, n):
    w, e, a, b = row
    if n < w:
        return 0
    s, z = w - a - b, w + abs(a - b)
    return (n - s)**2 // 4 + e - a * b + 1 - max(0, z - n)**2 // 4


def supports(indep, paints, k, budget):
    """Each side must hit every k-coloring with a rainbow label."""
    full = (1 << len(paints)) - 1
    hits = {A: sum(1 << i for i, c in enumerate(paints) if not available(c, A, k))
            for A in indep}
    if not any(hits.values()):
        return {}
    out = {}
    for d in range(1, budget+1):
        pool = []
        for X in combinations(indep, d):
            covered = 0
            for A in X:
                covered |= hits[A]
            if covered == full:
                pool.append(X)
        if pool:
            out[d] = pool
    return out


def graph_masks(G):
    return tuple(sum(1 << j for j in G[i]) for i in range(len(G)))


def direct(r, top):
    """Enumerate all relevant cores and supports up to a query cap."""
    k = r - 2
    cap = k * top // r
    if cap > 7:
        raise ValueError("This illustrative atlas only contains orders up to 7")
    table = Counter()
    best = [0] * (top + 1)
    for G in nx.graph_atlas_g():
        m = len(G)
        if not k <= m <= cap:
            continue
        adj = graph_masks(G)
        if not triangle_free(adj):
            continue
        all_colors = list(proper(adj, k+1))
        paints = [c for c in all_colors if max(c) < k]
        if not paints or any(max(c) < k-1 for c in paints):
            continue
        table["cores"] += 1
        indep = labels(adj)
        budget = top - m
        sup = supports(indep, paints, k, budget-1)
        if not sup:
            continue
        for p, xs in sup.items():
            for q, ys in sup.items():
                if p > q or p + q > budget:
                    continue
                for i, X in enumerate(xs):
                    for j, Y in enumerate(ys):
                        if p == q and i > j:
                            continue
                        table["pairs"] += 1
                        if any(extend_one(c, k+1, X, Y) for c in all_colors):
                            continue
                        table["passing pairs"] += 1
                        for row, _ in records(adj, X, Y):
                            for n in range(max(row[0], (r*m+k-1)//k), top+1):
                                best[n] = max(best[n], value(row, n))
    return best, table


def right_obstructions(X, indep, palettes, meets):
    """For each viable left assignment record the right labels that block it.

    A bit i represents the i-th member of 'indep'. Empty obstruction means
    some left assignment would work no matter what was put on the right.
    """
    full = (1 << len(indep)) - 1
    constraints = set()
    for avail, masks in palettes:
        options = [tuple(bits(avail[A])) for A in X]
        for colors in product(*options):
            free = masks.copy()
            for A, color in zip(X, colors):
                free[color] &= meets[A]
            blocked = full
            for mask in free:
                blocked &= ~mask
            if blocked == 0:
                return None
            constraints.add(blocked)
    minimal = []
    for mask in sorted(constraints, key=int.bit_count):
        if not any(sub & mask == sub for sub in minimal):
            minimal.append(mask)
    return minimal


def transversals(clauses, cap):
    """Inclusion-minimal hitting sets, branching on the first missed set."""
    def visit(need, chosen, forbidden, remaining):
        if not need:
            if all(any(mask & chosen == 1 << j for mask in clauses) for j in bits(chosen)):
                yield chosen
            return
        if remaining == 0:
            return
        available = need[0] & ~forbidden
        for i in bits(available):
            bit = 1 << i
            rest = [mask for mask in need if not mask & bit]
            if not any(mask & ~forbidden == 0 for mask in rest):
                yield from visit(rest, chosen | bit, forbidden, remaining - 1)
            forbidden |= bit

    yield from visit(clauses, 0, 0, cap)


def minimal_bases(adj, r, top, stats):
    """Choose the smaller side, then dualize the one-sided obstructions."""
    m, k = len(adj), r - 2
    indep = labels(adj)
    all_colors = list(proper(adj, k+1))
    paints = [c for c in all_colors if max(c) < k]
    if not paints or any(max(c) < k-1 for c in paints):
        return
    stats["cores"] += 1
    meets = {A: sum(1 << j for j, B in enumerate(indep) if A & B) for A in indep}
    palettes = []
    for c in all_colors:
        avail = {A: available(c, A, k+1) for A in indep}
        masks = [sum(1 << j for j, B in enumerate(indep) if avail[B] >> i & 1)
                 for i in range(k+1)]
        palettes.append((avail, masks))
    budget = top - m
    for p, choices in supports(indep, paints, k, budget // 2).items():
        for X in choices:
            stats["left choices"] += 1
            obs = right_obstructions(X, indep, palettes, meets)
            if obs is None:
                continue
            for mask in transversals(obs, budget-p):
                q = mask.bit_count()
                if q < p:
                    continue
                Y = tuple(indep[j] for j in bits(mask))
                if p == q and X > Y:
                    continue
                stats["right minimal"] += 1
                if any(not any(extend_one(c, k+1, X[:i]+X[i+1:], Y) for c in all_colors)
                       for i in range(p)):
                    continue
                stats["minimal pairs"] += 1
                yield X, Y, indep


def dual(r, top, verbose=False):
    """Use only the minimal transversals. Retain all stable padding labels."""
    k = r - 2
    if k * top // r > 7:
        raise ValueError("This illustrative atlas only contains orders up to 7")
    table = Counter()
    best = [0] * (top + 1)
    winners = {}
    for G in nx.graph_atlas_g():
        m = len(G)
        if not k <= m <= k * top // r:
            continue
        adj = graph_masks(G)
        if not triangle_free(adj):
            continue
        if verbose:
            print("  core", m, adj, flush=True)
        for X, Y, indep in minimal_bases(adj, r, top, table):
            w = m + len(X) + len(Y)
            # At the last order there is no padding to distribute.
            for row, AB in records(adj, X, Y, (0,) if w == top else indep):
                table["padding pairs"] += 1
                for n in range(max(row[0], (r*m+k-1)//k), top+1):
                    val = value(row, n)
                    if best[n] < val:
                        best[n] = val
                        winners[n] = (adj, X, Y, row, AB)
    return best, table, winners


def verify_padding(adj, X, Y, row, AB, r, n):
    """Build the winning graph and check its edges and chromatic condition."""
    A, B = AB
    w, e, a, b = row
    t = n-w
    amount = max(a*x + b*(t-x) + x*(t-x) for x in range(t+1))
    assert value(row, n) == e + amount + 1
    x = min(t, max(0, (a+t-b)//2))
    filled = completed(adj, X+(A,)*x, Y+(B,)*(t-x))
    assert len(filled) == n and triangle_free(filled)
    assert edges(filled) == e+amount
    assert next(proper(filled, r-1), None) is None
    assert next(proper(filled, r), None) is not None


def crosscheck():
    """Compare the color test with direct coloring of small completed graphs."""
    random = Random(1011)
    count = 0
    for G in nx.graph_atlas_g():
        if not 1 <= len(G) <= 6:
            continue
        adj = graph_masks(G)
        if not triangle_free(adj):
            continue
        pools = labels(adj)
        for k in (2, 3, 4):
            paint = list(proper(adj, k))
            for _ in range(10):
                X, Y = (tuple(random.choices(pools, k=random.randrange(5))) for _ in range(2))
                graph = completed(adj, X, Y)
                assert triangle_free(graph)
                assert (next(proper(graph, k), None) is not None) == any(
                    extend_one(c, k, X, Y) for c in paint)
                count += 1
    print(count, "color tests matched")


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true", help="also try all supports through n=11 at r=4")
    parser.add_argument("--long", action="store_true", help="extend minimal supports through n=13 at r=4")
    args = parser.parse_args()
    crosscheck()
    for r, top in [(3, 10), (4, 13 if args.long else 12)]:
        expected = [0 if n < 5 else (n-1)**2//4+2 for n in range(top+1)] if r == 3 else (
            [0]*11 + [21, 26, 31])[:top+1]
        answer, stats, winners = dual(r, top)
        assert answer == expected
        print("r =", r, "thresholds", answer, stats)
        for n, data in winners.items():
            verify_padding(*data, r, n)
        if r == 3 or args.direct:
            check_to = min(11, top)
            direct_answer, counts = direct(r, check_to)
            assert direct_answer == answer[:check_to+1]
            print("  all supports through", check_to, "matched", counts)


if __name__ == "__main__":
    main()
