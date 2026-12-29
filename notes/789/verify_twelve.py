"""Small independent audit of the arithmetic in the twelve-element certificate.

Usage: python3 verify_twelve.py ErdosNotes/P789/Tree
Only the Python standard library is needed. This reads the generated theorem
data and checks the identities with 12-component integer vectors. The Lean
kernel separately checks the actual proof terms.
"""

import argparse
from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path
import re


N = 12
OPPOSITE = re.compile(r"opposite (\d+) (\d+) (\d+) \(by decide \+kernel\)")
HEAD = re.compile(r"theorem ([pz]\d+) : Refuted (\(gaps \+\+ \[middle\]\)|gaps) (.*) :=")
BRANCH = re.compile(r"branch (\[.*?\]) (\[.*?\]) (\[\d[\d,]*\])")
LINKS = re.compile(r"\(by decide \+kernel\) (.*)")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def form(pos, neg=()):
    row = [0] * N
    for i in pos:
        require(0 <= i < N, "index out of range")
        row[i] += 1
    for i in neg:
        require(0 <= i < N, "index out of range")
        row[i] -= 1
    return tuple(row)


GAPS = tuple(form([i+1], [i]) for i in range(N-1))
MIDDLE = form([4, 5, 6, 7])


def forms(text):
    decoded = literal_eval(text.replace("middle", "([4,5,6,7],[])"))
    return tuple(form(a, b) for a, b in decoded)


def alternatives(indices):
    require(len(indices) == 7 and indices == sorted(set(indices)), "invalid selection")
    require(min(indices) >= 0 and max(indices) < N, "selection out of range")
    for chosen in reversed(list(combinations(indices, 4))):
        yield form(chosen)
    for chosen in reversed(list(combinations(indices, 6))):
        for singled in chosen:
            yield form(chosen, [singled, singled])


def balance(word, positive, equations):
    require(word % 64**len(positive) != 0, "missing required coefficient")
    total = [0] * N
    for group, sign in ((positive, 1), (equations, 1), (equations, -1)):
        for row in group:
            word, digit = divmod(word, 64)
            if digit:
                for i, a in enumerate(row):
                    total[i] += sign * digit * a
    require(word == 0 and not any(total), "unbalanced integer identity")


def inspect_file(path, seen, calls, counts):
    lines = iter(path.read_text().splitlines())
    for line in lines:
        if not line.startswith("theorem "):
            continue
        label, mode, text = HEAD.fullmatch(line).groups()
        require(label not in seen, "duplicate theorem")
        positive = mode != "gaps"
        require(label.startswith("p" if positive else "z"), "wrong initial cone")
        P = GAPS + ((MIDDLE,) if positive else ())
        E = forms(text)
        seen[label] = (P, E)
        counts["nodes"] += 1
        proof = next(lines).strip()
        match = OPPOSITE.fullmatch(proof)
        if match:
            i, j, word = map(int, match.groups())
            balance(word, (form([i, j]),), E)
            counts["opposites"] += 1
            continue
        selection, handles, weights = BRANCH.fullmatch(proof).groups()
        children = forms(handles)
        words = literal_eval(weights)
        require(len(words) == 77, "wrong branch count")
        clauses = list(alternatives(literal_eval(selection)))
        child_forms = []
        for f, w in zip(clauses, words, strict=True):
            if w:
                balance(w, P, (f,) + E)
                counts["identities"] += 1
            else:
                child_forms.append(f)
        require(tuple(child_forms) == children, "unverified cases")
        links = LINKS.fullmatch(next(lines).strip()).group(1)
        keys = re.findall(r"[pz]\d+", links)
        require(len(keys) == len(children), "missing child")
        for key, f in zip(keys, children, strict=True):
            require(seen[key] == (P, (f,) + E), "wrong child assumptions")
            calls[key] += 1
        counts["selections"] += 1


def check_counterexample():
    _eleven = [-27, -23, -19, -11, -3, 1, 5, 9, 13, 17, 25]
    require(len(set(_eleven)) == 11 and all(x % 4 == 1 for x in _eleven),
            "invalid eleven-set")
    four = 0
    five = 0
    for selected in combinations(_eleven, 7):
        if any(sum(q) == 0 for q in combinations(selected, 4)):
            four += 1
        elif any(sum(q) == 2*x for q in combinations(selected, 6) for x in q):
            five += 1
        else:
            raise ValueError(f"unobstructed selection {selected}")
    print("eleven-set", four, "zero four-sums,", five, "five-against-one collisions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    directory = parser.parse_args().directory
    seen, calls, counts = {}, Counter(), Counter()
    for prefix in ("Pos", "Zero"):
        files = sorted(directory.glob(prefix + "*.lean"))
        for path in files:
            inspect_file(path, seen, calls, counts)
    root_file = (directory / "Certificate.lean").read_text()
    p, z = re.search(r"refutation_sound (p\d+) (z\d+) ", root_file).groups()
    require(seen[p] == (GAPS + (MIDDLE,), ()), "wrong positive root")
    require(seen[z] == (GAPS, (MIDDLE,)), "wrong zero root")
    require(set(seen) - set(calls) == {p, z}, "unconnected nodes")
    require(all(v == 1 for v in calls.values()), "expected two trees")
    print("twelve-set", dict(counts))
    check_counterexample()


if __name__ == "__main__":
    main()
