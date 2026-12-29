"""Finite checks for the Fano-plane product. Python 3.10+, standard library.

Run 'python3 check.py' for local exhaustive checks and the exact product counts.
Add '--expand' to stream all generated sets and test their sizes one by one.
"""

from itertools import combinations, product
from math import prod
from argparse import ArgumentParser

parser = ArgumentParser(description=__doc__)
parser.add_argument("--expand", action="store_true", help="stream and check all generated unions")
options = parser.parse_args()

if not __debug__:
    raise SystemExit("Please run without -O. This script uses assert.")


def mask(xs):
    return sum(1 << x for x in xs)


def rank(family, k):
    assert family and all(x.bit_count() == k for x in family)


def missed(blue, red, width):
    """Return one bad painting if a local obstruction test fails."""
    for b in range(1 << width):
        if not any(a & b == a for a in blue) and not any(a & b == 0 for a in red):
            return b
    return None


def trans(offset, h, permitted=lambda w: True):
    return {mask(offset + 2*i + u for i, u in enumerate(word))
            for word in product(range(2), repeat=h) if permitted(sum(word))}


def extend(core, offset, h, permitted):
    assert all(x < 1 << offset for x in core)
    e = {x | (3 << (offset + 2*i)) for x in core for i in range(h)}
    t = trans(offset, h, permitted)
    rank(e | t, h)
    assert e.isdisjoint(t) and len(e) == len(core) * h
    return e, t


def check_step(offset, h, blue_t, red_t):
    """Check all auxiliary paintings and either possible old witness color.

    This suffices for H7, avoiding enumeration of all 2^31 paintings.
    """
    pairs = [3 << (2*i) for i in range(h)]
    blue = {x >> offset for x in blue_t}
    red = {x >> offset for x in red_t}
    for b in range(1 << (2*h)):
        if any(x & b == x for x in blue) or any(x & b == 0 for x in red):
            continue
        # Both possible old witness colors must be extendible.
        assert any(p & b == p for p in pairs)
        assert any(p & b == 0 for p in pairs)


lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5),
         (1, 4, 6), (2, 3, 6), (2, 4, 5)]
f = set(map(mask, lines))
rank(f, 3)
assert missed(f, f, 7) is None
assert all(missed(f - {x}, f - {x}, 7) is not None for x in f)  # negative control
triangle = set(map(mask, combinations(range(3), 2)))
p = {3, 12}
q = trans(0, 2)
assert missed(p, q, 4) is None
assert missed(triangle, triangle, 3) is None


def even(w):
    return w % 2 == 0


def odd(w):
    return w % 2 == 1


jb_e, jb_t = extend(p, 4, 4, even)
jr_e, jr_t = extend(q, 4, 4, odd)
jb, jr = jb_e | jb_t, jr_e | jr_t
s_e, s_t = extend(triangle, 3, 4, lambda w: w in (1, 2, 4))
s = s_e | s_t
s6_e, s6_t = extend(s, 11, 6, lambda w: w in (0, 2, 3, 5))
s6 = s6_e | s6_t
assert len(s6_e) == 138 and len(s6_t) == 42
check_step(11, 6, s6_t, s6_t)
s6_t4 = trans(11, 4)
assert all(any(a & x == a for a in s6_t4) for x in s6_t)
assert all(any(a & x == a for a in s) for x in s6_e)
e5, t5 = extend(f, 7, 5, even)
h5 = e5 | t5
e7, t7 = extend(h5, 17, 7, even)
h7 = e7 | t7
assert list(map(len, [jb, jr, s, h5, h7])) == [16, 24, 23, 51, 421]
for a, b, width in [(jb, jr, 12), (s, s, 11), (h5, h5, 17)]:
    assert missed(a, b, width) is None
for case in [(4, 4, jb_t, jr_t), (3, 4, s_t, s_t), (7, 5, t5, t5),
             (17, 7, t7, t7)]:
    check_step(*case)

# Each cover is indexed by the number of removed points.
covers = {
    5: {"E": {0: e5, 2: f, 4: {1, 2, 4}},
        "T": {0: t5, 2: trans(7, 3), 4: trans(7, 1)}},
    7: {"E": {0: e7, 2: h5, 4: f | trans(7, 3)},
        "T": {0: t7, 2: trans(17, 5), 4: trans(17, 3)}}
}
for h in covers:
    old_width = {5: 7, 7: 17}[h]
    for tag in "ET":
        choices = covers[h][tag]
        for removed, shorter in choices.items():
            rank(shorter, h - removed)
            assert all(any(a & x == a for a in shorter) for x in choices[0])
            # This distinguishes E and T even after shortening.
            assert all(bool(x & ((1 << old_width) - 1)) == (tag == "E")
                       for x in shorter)
assert any(all(a & x != a for a in {1, 2}) for x in e5)  # negative control


def plain_blocks(points, indices):
    """Ordinary lines with full sets from all three points."""
    for i in indices:
        yield lines[i], tuple(points[j] for j in lines[i])


def shortened(k, h, line):
    for pattern in product("ET", repeat=3):
        exts = [i for i, c in enumerate(pattern) if c == "E"]
        drops = [0, 0, 0]
        if k == 13:
            drops[exts[0] if exts else 2] = 2
        elif len(exts) >= 2:
            for i in exts[:2]:
                drops[i] = 2
        else:
            drops[exts[0] if exts else 2] = 4
        yield line, tuple(covers[h][t][r] for t, r in zip(pattern, drops))


def one_line(k, h, lights):
    full = covers[h]["E"][0] | covers[h]["T"][0]
    yield from plain_blocks([full]*3 + lights, range(1, 7))
    yield from shortened(k, h, lines[0])


def symmetric13():
    yield from plain_blocks([f] + [h5]*6, range(3))
    for line in lines[3:]:
        yield from shortened(13, 5, line)


# Rank-six product of Fano planes and its partial cover.
selector = [3, 5, 2, 6, 0, 4, 1]
for i, j in product(range(7), repeat=2):
    assert (selector[i] in lines[j]) + (selector[j] in lines[i]) == int(i != j)


def fano_product(base):
    full, diag, short = set(), set(), set()
    for pair in base:
        u, v = [7*i for i in range(4) if pair >> i & 1]
        for i, line in enumerate(lines):
            x = mask(line)
            z = 1 << selector[i]
            diag.add((x << u) | (x << v))
            short.add((x << u) | (z << v))
            short.add((z << u) | (x << v))
            for y in f:
                full.add((x << u) | (y << v))
    rank(full, 6)
    rank(short, 4)
    assert diag <= full
    assert all(any(a & x == a for a in short) for x in full - diag)
    assert [len(full), len(diag), len(short)] == [len(base)*d for d in (49, 7, 14)]
    return full, diag, short


g = fano_product(triangle)
db = fano_product(p)
dr = fano_product(q)
j6b_e, j6b_t = extend(jb, 12, 6, even)
j6r_e, j6r_t = extend(jr, 12, 6, odd)
j6b = j6b_e | j6b_t
j6r = j6r_e | j6r_t
j6_t4 = trans(12, 4)
assert [len(j6b), len(j6r)] == [128, 176]
check_step(12, 6, j6b_t, j6r_t)


def symmetric14():
    full, diag, short = g
    yield from plain_blocks([full] + [h5]*4 + [s]*2, range(2, 7))
    for line in lines[:2]:
        yield line, (full, f, h5)
        yield line, (full, t5, f)
        yield line, (short, t5, t5)
        yield line, (diag, trans(7, 3), t5)


def graph16(a, c, full, t):
    assert t <= full
    assert all(any(y & x == y for y in c) for x in full - t)
    assert all(any(y & x == y for y in j6_t4) for x in t)
    yield from plain_blocks([a[0], full, full] + [h5]*4, range(1, 7))
    yield lines[0], (a[0], c, full)
    yield lines[0], (a[0], t, c)
    yield lines[0], (a[2], t, t)
    yield lines[0], (a[1], j6_t4, t)


def symmetric16():
    c, full, t, t4, a, b = s, s6, s6_t, s6_t4, g, g
    assert t <= full
    assert all(any(y & x == y for y in c) for x in full - t)
    assert all(any(y & x == y for y in t4) for x in t)
    yield from plain_blocks([full, a[0], b[0]] + [h5]*4, range(1, 7))
    yield lines[0], (c, a[0], b[0])
    yield lines[0], (t, a[2], b[0])
    yield lines[0], (t, a[1], b[2])
    yield lines[0], (t4, a[1], b[1])


def check_coverage(full, groups):
    """Check all triples of full local witnesses on every line.

    On a fixed line, group b is a Cartesian product of three local covers.
    For each full witness x, bit b is set if its corresponding local cover
    in group b contains a subset of x. The bitwise intersection for three
    full witnesses must contain a group that works for all three at once.
    Equal masks can be checked once, regardless of how often they arise.
    """
    triples = 0
    for line, cases in groups.items():
        signatures = []
        for j, i in enumerate(line):
            values = set()
            for x in full[i]:
                sig = sum(1 << b for b, c in enumerate(cases)
                          if any(y & x == y for y in c[j]))
                assert sig, (line, i, x)
                values.add(sig)
            signatures.append(values)
        for a, b, c in product(*signatures):
            assert a & b & c, (line, a, b, c)
            triples += 1
    return triples


def verify(name, k, full, blocks, expected):
    groups = {line: [] for line in lines}
    counts = {line: 0 for line in lines}
    expanded = 0
    for line, families in blocks:
        sizes = [next(iter(a)).bit_count() for a in families]
        assert sum(sizes) == k and len(set(line)) == 3
        for a, r in zip(families, sizes):
            rank(a, r)
            assert max(a).bit_length() <= 31
        groups[line].append(families)
        counts[line] += prod(map(len, families))
        if options.expand:
            # 31 disjoint bit positions per point. Expansion is streamed.
            shifted = [[x << (31*i) for x in a] for i, a in zip(line, families)]
            for x, y, z in product(*shifted):
                assert (x | y | z).bit_count() == k
                expanded += 1
    assert min(counts.values()) > 0 and sum(counts.values()) == expected
    if options.expand:
        assert expanded == expected
    print(f"rank {k}, {name}: {sum(counts.values()):,}")
    return check_coverage(full, groups)


cases = [
    ("symmetric", 11, [h5]*3 + [f]*4, one_line(11, 5, [f]*4), 21877),
    ("blue", 13, [h5]*3 + [jb, jb, jr, jr], one_line(13, 5, [jb, jb, jr, jr]), 148527),
    ("red", 13, [h5]*3 + [jr, jr, jb, jb], one_line(13, 5, [jr, jr, jb, jb]), 148527),
    ("symmetric", 13, [f] + [h5]*6, symmetric13(), 165657),
    ("symmetric", 14, [g[0]] + [h5]*4 + [s]*2, symmetric14(), 481821),
    ("blue", 16, [db[0], j6r, j6r] + [h5]*4, graph16(db, jr, j6r, j6r_t), 2865956),
    ("red", 16, [dr[0], j6b, j6b] + [h5]*4, graph16(dr, jb, j6b, j6b_t), 2924744),
    ("symmetric", 16, [s6, g[0], g[0]] + [h5]*4, symmetric16(), 3266163),
    ("symmetric", 17, [h7]*3 + [h5]*4, one_line(17, 7, [h5]*4), 8215163),
]
triple_count = sum(verify(*case) for case in cases)
assert triple_count == 158
print(f"All checks passed, including {triple_count} distinct line-by-line signature triples.")
