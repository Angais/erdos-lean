"""Generate all minimal coupled transversals for a specified small core.

For one fixed coloring of the core, a color can be used on two families
of eligible labels iff all opposite pairs intersect. Enumerate the maximal
such choices, combine colors by union, discard dominated choices, then
dualize the complements. This uses only masks of subsets of the core.
"""
from functools import lru_cache
from check import bits, labels, proper, available, edges, value, graph_masks, triangle_free, completed, extend_one


def maximal(collection):
    keep = []
    for z in sorted(set(collection), key=int.bit_count, reverse=True):
        if not any(z & m == z for m in keep):
            keep.append(z)
    return keep


def cuts(ls, eligible):
    """All maximal cross-intersecting pairs on one color's available sets."""
    m = len(ls)
    hit = [sum(1 << j for j, B in enumerate(ls) if A & B) for A in ls]
    right = {eligible}
    for i in bits(eligible):
        right |= {R & hit[i] for R in right}
    for R in right:
        L = eligible
        for j in bits(R):
            L &= hit[j]
        yield L | (R << m)


def mandatory(paints, ls, k):
    core = 0
    for f in paints:
        valid = [i for i, A in enumerate(ls) if not available(f, A, k)]
        if not valid:
            return None
        if len(valid) == 1:
            core |= 1 << valid[0]
    return core | (core << len(ls))


def blockers(adj, r, trace=False):
    k = r - 2
    ls = labels(adj)
    m = len(ls)
    whole = (1 << (2*m))-1
    colors = list(proper(adj, k+1))
    first = mandatory([f for f in colors if max(f) < k], ls, k)
    if first is None:
        return None, []
    blocked = []
    @lru_cache(None)
    def choices(ban):
        eligible = sum(1 << i for i, A in enumerate(ls) if not A & ban)
        return tuple(cuts(ls, eligible))
    for f in colors:
        bans = [sum(1 << i for i, v in enumerate(f) if v == c) for c in range(k+1)]
        parts = sorted([choices(ban) for ban in bans], key=len)
        can = [0]
        if trace:
            print("  paint", f, [len(t) for t in parts], end=" ", flush=True)
        for t, opts in enumerate(parts):
            rest = 0
            for other in parts[t+1:]:
                for z in other:
                    rest |= z
            can = maximal(a | b for a in can for b in opts if first & ~(a | b | rest) == 0)
            if trace:
                print(len(can), end=" ", flush=True)
        if trace:
            print(flush=True)
        blocked = maximal(blocked+can)
        if whole in blocked:
            return None, []
    return first, sorted((whole ^ z for z in blocked), key=int.bit_count)


def all_minima(adj, r, trace=False):
    ls = labels(adj)
    m = len(ls)
    first, obs = blockers(adj, r, trace)
    if first is None:
        return
    if trace:
        print("mandatory", first.bit_count(),"cuts",len(obs), flush=True)
    # Singletons already forced by the rainbow test remain indispensable.
    # Among the other labels keep a private clause for every chosen bit.
    cover = [sum(1 << i for i, mask in enumerate(obs) if mask >> j & 1)
             for j in range(2*m)]

    def visit(selected, forbidden, unsat, single):
        if not unsat:
            yield selected | first
            return
        pivot = (unsat & -unsat).bit_length() - 1
        for j in bits(obs[pivot] & ~forbidden):
            new_single = (single & ~cover[j]) | (unsat & cover[j])
            if all(new_single & cover[u] for u in bits(selected)):
                yield from visit(selected | (1 << j), forbidden, unsat & ~cover[j], new_single)
            forbidden |= 1 << j

    for z in visit(0, 0, (1 << len(obs))-1, 0):
        yield tuple(ls[i] for i in bits(z & ((1 << m)-1))), tuple(ls[j] for j in bits(z >> m))


def census(r, h):
    """Use one representative per unlabelled core. Left and right are ordered."""
    import networkx as nx
    from collections import Counter
    k = r - 2
    forms = Counter()
    best = None
    count = 0
    for G in nx.graph_atlas_g():
        if len(G) not in (h, h+1):
            continue
        adj = graph_masks(G)
        if not triangle_free(adj):
            continue
        colors = list(proper(adj, k))
        if not colors or any(max(f) < k-1 for f in colors):
            continue
        count += 1
        visited = set()
        for X, Y in all_minima(adj, r):
            assert (X, Y) not in visited
            visited.add((X, Y))
            a, b = len(X), len(Y)
            c = edges(adj) + sum(A.bit_count() for A in (*X, *Y)) - sum(
                bool(A & B) for A in X for B in Y)
            signature = (len(G), min(a,b), max(a,b), c)
            forms[signature] += 1
            if best is None or (-len(G), c) > best[:2]:
                best = (-len(G), c, adj, X, Y)
        if visited:
            assert all((Y, X) in visited for X, Y in visited)
            print("  contributing core", adj, "ordered pairs", len(visited))
    assert best is not None
    neg_g, C, adj, X, Y = best
    g = -neg_g
    base = completed(adj, X, Y)
    assert triangle_free(base) and edges(base) == C + len(X)*len(Y)
    # Check the winner separately by enumerating the colors on the left.
    assignments = list(proper(adj, r-1))
    def passes(L, R):
        return any(extend_one(f, r-1, L, R) for f in assignments)
    assert not passes(X, Y)
    assert all(passes(X[:i]+X[i+1:], Y) for i in range(len(X)))
    assert all(passes(X, Y[:i]+Y[i+1:]) for i in range(len(Y)))
    cut = 6*(h+1)**2 - 7*(h+1) + 12
    for n in range(cut, cut+20):
        threshold = max(value((m+a+b, c+a*b, a, b), n) for m, a, b, c in forms)
        assert threshold == (n-g)**2//4+C+1
    print("r =", r, "cores", count, "signatures", len(forms),
          "minimal pairs", sum(forms.values()), "g =", g, "C =", C)
    print("  a maximizing pair", X, Y)
    return g, C, sum(forms.values())


if __name__ == "__main__":
    for r, h, expected in ((3, 1, (1, 1)), (4, 2, (3, 5)), (5, 5, (6, 5))):
        result = census(r, h)
        assert result[:2] == expected
        if r == 5:
            assert result[2] == 14108
