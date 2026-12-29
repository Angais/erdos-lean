"""Count all sum-free subsets of each signed host by cardinality.

Python 3.10+ and the standard library suffice. A Schur triple a+b=c gives
a forbidden set {a,b,c}. Equal summands give a two-element set, and zero
alone is forbidden. We treat all subsets of a short suffix in parallel
using Python integer bit sets, and visit sum-free prefixes recursively.
"""

from itertools import combinations, combinations_with_replacement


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


def profile(host, width=12):
    if len(set(host)) != len(host):
        raise ValueError("the input must contain distinct integers")
    ordered = sorted(host, key=lambda x: (abs(x), x))
    loc = {x: j for j, x in enumerate(ordered)}
    n = len(ordered)
    w = min(width, n)
    split = n - w
    num_subsets = 1 << w
    all_subsets = (1 << num_subsets) - 1
    # Bit m of contains[t] records whether suffix subset m contains t.
    contains = [0] * w
    sizes = [0] * (w + 1)
    for m in range(num_subsets):
        sizes[m.bit_count()] |= 1 << m
        for t in range(w):
            if (m >> t) & 1:
                contains[t] |= 1 << m
    # A forbidden set induces a prefix condition and suffix exclusions.
    # A set wholly in the suffix excludes some suffix choices everywhere.
    # Index all other conditions by their last prefix vertex.
    initial = all_subsets
    tests = [dict() for _ in range(split)]
    for x, y in combinations_with_replacement(ordered, 2):
        if x + y not in loc:
            continue
        edge = {loc[x], loc[y], loc[x + y]}
        prefix = {j for j in edge if j < split}
        excluded = all_subsets
        for j in edge - prefix:
            excluded &= contains[j - split]
        if not prefix:
            initial &= ~excluded
            continue
        last = max(prefix)
        previous = sum(1 << j for j in prefix if j != last)
        tests[last][previous] = tests[last].get(previous, 0) | excluded

    # Process conditions that kill an entire branch first.
    rules = [sorted(d.items(), key=lambda p: -p[1]) for d in tests]
    counts = [0] * (n + 1)

    def visit(selected, first, valid):
        # Bit m of valid is set exactly when suffix m extends selected.
        k = selected.bit_count()
        for t, mask in enumerate(sizes):
            counts[k + t] += (valid & mask).bit_count()
        for i in range(first, split):
            allowed = valid
            for need, excluded in rules[i]:
                if (need & selected) == need:
                    allowed &= ~excluded
                    if not allowed:
                        break
            if allowed:
                visit(selected | (1 << i), i + 1, allowed)

    visit(0, 0, initial)
    return counts


def literal(host):
    return [sum(not any(x + y in s for x in s for y in s)
                for s in combinations(host, r)) for r in range(len(host) + 1)]


def main():
    for control in ([0], [1, 2], [-2, 1, -1], [-3, 1, 7],
                    list(range(-4, 6)), A34[5:16], A42[-11:], A45[:11]):
        for width in (0, 1, 5, 12):
            if profile(control, width) != literal(control):
                raise ValueError((control, width))
    for host, n, k, number in ((A31, 31, 12, 129), (A34, 34, 13, 111),
                               (A39, 39, 15, 158), (A42, 42, 16, 187),
                               (A45, 45, 17, 255)):
        counts = profile(host)
        if (len(host) != n or 0 in host or counts[k] != number
                or any(counts[k + 1:])):
            raise ValueError((host, counts))
        print(f"A{n} counts by size from 0 to {k}", counts[:k + 1])
        print(f"Total {sum(counts):,}. Largest size {k}, attained {number} times.")


if __name__ == "__main__":
    main()
