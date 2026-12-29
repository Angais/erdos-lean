#!/usr/bin/env python3
"""Check the screening rule on small cores and compare all numerical rows.

Uses the existing transversal enumerator. This is a separate check on the
filter and the score arithmetic, not an independent proof of enumeration.
"""
from math import comb

import networkx as nx

from check import available, completed, edges, graph_masks, labels, proper, triangle_free, value
from dualize import all_minima


def budget(s, r):
    return s*s + s + sum(comb(2*s, t) for t in range(r))


def parameters(r, h):
    d = h+1
    j = comb(h, r-2)
    loss = (1+j)*(h+j)
    low = budget(h, r) + loss
    high = budget(d, r) + 2*h*(h-1)
    caps = {h: min(2**h, 2*low), d: min(2**d, high)}
    phase = 6*d*d - 7*d + 12
    limits = {h: max(phase, h+2*max(low, d*d+loss)), d: max(phase, d+2*high)}
    return caps, phase, limits


def check(r, h, expected):
    cap, phase, limits = parameters(r, h)
    total, kept, tested, passed = set(), set(), 0, 0
    k = r-2
    pairs = 0
    for core in nx.graph_atlas_g():
        m = len(core)
        if m not in cap:
            continue
        adj = graph_masks(core)
        if not triangle_free(adj):
            continue
        colors = list(proper(adj, k))
        if not colors or any(max(f) < k-1 for f in colors):
            continue
        tested += 1
        sets = [u for u in labels(adj) if u.bit_count() == k]
        good = all(any(available(f, u, k) == 0 for u in sets) for f in colors)
        passed += good
        for x, y in all_minima(adj, r):
            assert good
            pairs += 1
            base = completed(adj, x, y)
            a, b = sorted((len(x), len(y)))
            row = (len(base), edges(base), a, b)
            total.add(row)
            if b <= cap[m]:
                kept.add(row)
    assert total and kept
    best = min((w-a-b, a*b-e, b) for w, e, a, b in kept)
    g, neg_c, _ = best
    assert (g, -neg_c) == expected
    end = limits[g]
    for n in range(phase, end+65):
        before = max(value(row, n) for row in total)
        after = max(value(row, n) for row in kept)
        assert before == after
        if n >= end:
            assert after == (n-g)**2//4-neg_c+1
    print(f'r={r}, cores passing={passed}/{tested}, pairs={pairs}, '
          f'rows kept={len(kept)}/{len(total)}, checked n={phase}..{end+64}, '
          f'horizon={end}, (g,C)={expected}')


if __name__ == '__main__':
    for args in [(3, 1, (1, 1)), (4, 2, (3, 5)), (5, 5, (6, 5))]:
        check(*args)
