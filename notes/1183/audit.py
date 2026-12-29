"""Recompute the finite rank-word lemma from emitted Lean chunks, using Python.

Usage: python3 audit.py Erdos1183/CertChunks [--sample 997] [--standard]
The optional positive stride additionally materializes actual families on a
deterministic sample of leaves.  The default is the 7/11 certificate.  Use
--standard for the auxiliary 5/8 certificate without the crossing operation.
Requires Python 3.10+ and no third-party modules.  Run without -O.
"""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run Python without -O to keep assertion checks active.")

args = ArgumentParser()
args.add_argument("directory", type=Path)
args.add_argument("--sample", type=int, default=0)
args.add_argument("--standard", action="store_true")
opt = args.parse_args()
assert opt.sample >= 0
p, q, k, goal = (5, 4, 68, 211763) if opt.standard else (14, 11, 64, 304755)

def low(d):
    return (1 << d) - 1

def bits(x):
    while x:
        t = x & -x
        yield t.bit_length() - 1
        x -= t

def lift(a, j):
    return low(j) | (a << j)

def multiplicity(data):
    width, atom, missing, total, ranks, fam = data
    assert min(ranks) == 0 and max(ranks) == width
    if fam is not None:
        assert len(fam) == total
        assert {x.bit_count() for x in fam} == ranks
        assert atom in fam and (low(width) ^ missing) in fam
        assert all(not x or x == atom or x & atom != x for x in fam)
        coatom = low(width) ^ missing
        assert all(x == low(width) or x == coatom or x & coatom != coatom for x in fam)
    return data

def portal(tokens, expand):
    op = next(tokens)
    if op == ".edge":
        d = int(next(tokens)) + 1
        assert d > 0
        return multiplicity((d, low(d), low(d), 2, {0, d}, {0, low(d)} if expand else None))
    if op == ".double":
        d = int(next(tokens)) + 1
        assert d > 0
        w, _, _, n, a, f = portal(tokens, expand)
        extra = low(d) << w
        return multiplicity((w + d, extra, extra, 2 * n, a | {s + d for s in a},
                             f | {s | extra for s in f} if expand else None))
    assert op == ".join"
    swap = next(tokens)
    assert swap in ("true", "false")
    w, atom, left_missing, n, a, f = portal(tokens, expand)
    t, right_atom, missing, m, b, g = portal(tokens, expand)
    ranks = a | {s + w for s in b}
    count = n + m - 1
    family = f | {lift(s, w) for s in g} if expand else None
    if swap == "true":
        cross = (low(w) ^ left_missing) | (right_atom << w)
        ranks.add(cross.bit_count())
        count += 1
        if expand:
            family.add(cross)
    return multiplicity((w + t, atom, missing << w, count, ranks, family))

def recipe(tokens, z, expand):
    op = next(tokens)
    if op == "chain":
        return z.bit_count(), {low(i) for i in bits(z)} if expand else None, False
    if op == "double":
        d = int(next(tokens))
        assert d > 0
        n, f, u = recipe(tokens, z & (z >> d), expand)
        if expand:
            w = max((x.bit_count() for x in f), default=0)
            f |= {x | (low(d) << w) for x in f}
        return 2 * n, f, u
    if op == "join":
        j = int(next(tokens))
        assert (z >> j) & 1
        n, f, a = recipe(tokens, z & low(j + 1), expand)
        m, g, b = recipe(tokens, z >> j, expand)
        return n + m - 1, (f | {lift(s, j) for s in g}) if expand else None, a or b
    assert op == ".portal"
    j = int(next(tokens))
    _, _, _, n, ranks, f = portal(tokens, expand)
    assert all((z >> (s + j)) & 1 for s in ranks)
    return n, {lift(s, j) for s in f} if expand else None, True

def check(z, d, n, f):
    assert len(f) == n
    assert all(x < 1 << (d - 1) and (z >> x.bit_count()) & 1 for x in f)
    assert all((x | y) in f and (x & y) in f for x in f for y in f)

leaves = samples = extra_leaves = 0
lengths = Counter()
slack = Counter()

def visit(tokens, d, a, b):
    global leaves, samples, extra_leaves
    assert d <= k + 1
    op = next(tokens)
    if op == "node":
        l = visit(tokens, d + 1, a + (1 << d), b)
        r = visit(tokens, d + 1, a, b + (1 << d))
        return 1 + max(l, r)
    assert op == "leaf" and d >= 2
    expand = bool(opt.sample and leaves % opt.sample == 0)
    x, f, u = recipe(tokens, a, expand)
    y, g, v = recipe(tokens, b, expand)
    above = q * (x + y - 1) - p * (d - 1)
    assert above >= 0, (a, b, x, y)
    if expand:
        check(a, d, x, f)
        check(b, d, y, g)
        samples += 1
    leaves += 1
    lengths[d] += 1
    slack[above] += 1
    extra_leaves += int(u or v)
    return 0

pattern = re.compile(
    r"public def chunk([0-9]+) : Cert :=\s+(.*?)\s+theorem chunk\1_ok : ok (\d+) (\d+) (\d+) chunk\1 = true := by decide \+kernel\s+"
    r"theorem chunk\1_depth : depth chunk\1 = (\d+) := by decide \+kernel", re.S)
names = {}
word_pattern = re.compile(r"\bw\d+\b")
abbreviations = opt.directory.parent / "Words.lean"
if abbreviations.exists():
    for line in abbreviations.read_text().splitlines():
        if line.startswith("def w"):
            name, expr = re.fullmatch(r"def (w\d+) : (?:Recipe|Portal) := (.*)", line).groups()
            assert name not in names
            names[name] = word_pattern.sub(lambda a: names[a[0]], expr)
    print(f"Expanded {len(names)} shared subexpressions.")
intervals = []
files = sorted(opt.directory.glob("C*.lean"))
for filename in files:
    data = filename.read_text()
    found = list(pattern.finditer(data))
    assert len(found) == data.count("public def chunk") > 0
    for hit in found:
        chunk, body, d, a, b, depth = hit.groups()
        d, a, b, depth = map(int, (d, a, b, depth))
        assert 1 <= d <= k + 1 and (a & b) == 0 and (a | b) == low(d) and a & 1
        # The low-order rank is the first letter.  This prefix covers a
        # dyadic interval of all words of length k+1 starting with zero.
        index = int(format(b, f"0{d}b")[::-1], 2)
        scale = 1 << (k + 1 - d)
        intervals.append((index * scale, (index + 1) * scale))
        if names:
            body = word_pattern.sub(lambda arg: names[arg[0]], body)
        tokens = iter(body.replace("(", " ").replace(")", " ").split())
        assert visit(tokens, d, a, b) == depth
        assert next(tokens, None) is None

end = 0
for start, stop in sorted(intervals):
    assert start == end, (start, end)
    end = stop
assert end == 1 << k
assert leaves == goal and max(lengths) == k + 1
assert sum(count << (k + 1 - length) for length, count in lengths.items()) == 1 << k
print(f"Verified {leaves} leaves from {len(intervals)} chunks in {len(files)} modules.")
print(f"Letters {min(lengths)}..{max(lengths)}. All {1 << k} words starting with zero covered exactly once.")
print(f"{extra_leaves} leaves use a two-block recipe. {slack[0]} attain equality.")
print(f"Direct family and closure checks on {samples} sampled leaves.")
print("Length distribution", sorted(lengths.items()))
