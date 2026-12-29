"""Generate Lean certificates for the twelve-integer lemma.

Usage: python3 generate_twelve.py <empty-output-directory>
Requires NumPy. The distributed files were generated with version 2.3.5.
Neither this script nor the floating point arithmetic is trusted by Lean.
"""

import argparse
from collections import defaultdict
from itertools import combinations
import os
from pathlib import Path

for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np


N = 12
CHUNK = 32
UNIT = np.eye(N, dtype=np.int64)
MIDDLE = sum(UNIT[4:8])
STRICT = np.array([UNIT[i + 1] - UNIT[i] for i in range(11)] + [MIDDLE])
SEVENS = list(combinations(range(N), 7))

# The coordinates on the cone are the eleven successive differences
# and the sum of the four middle entries. Multiplication by TRANSFORM
# reconstructs the original entries up to an overall factor of four.
TRANSFORM = np.array([
    [4 * int(i > j) - sum(int(k > j) for k in range(4, 8)) for i in range(N)]
    for j in range(11)
] + [[1] * N])
assert np.array_equal(TRANSFORM @ STRICT.T, 4 * UNIT)


def collisions():
    """Disjoint unequal sets of equal sum must have sizes 4,0 or 5,1."""
    for subset in combinations(range(N), 4):
        yield subset, sum(UNIT[i] for i in subset)
    for subset in combinations(range(N), 6):
        for j in subset:
            yield subset, sum(UNIT[i] for i in subset) - 2 * UNIT[j]


def build_clauses():
    forms = []
    groups = defaultdict(list)
    for i, (support, form) in enumerate(collisions()):
        forms.append(form)
        rest = [j for j in range(N) if j not in support]
        for extra in combinations(rest, 7 - len(support)):
            groups[tuple(sorted(support + extra))].append(i)
    clauses = []
    for subset in SEVENS:
        ids = groups[subset]
        assert len(ids) == 77
        # Mathlib's sublistsLen enumerates subsets in reverse lexicographic
        # order here. Each selected six-set is then traversed in order.
        clause = ids[:35][::-1]
        for j in reversed(range(7)):
            clause.extend(ids[35 + 6*j:41 + 6*j])
        clauses.append(clause)
    return np.array(forms), np.array(clauses)


FORMS, CLAUSES = build_clauses()


def intersect(rays, values):
    """Plan a child by intersecting the current cone with one hyperplane."""
    pos, = np.where(values > 0)
    neg, = np.where(values < 0)
    zero, = np.where(values == 0)
    assert len(pos) and len(neg)
    a, b = [v.ravel() for v in np.meshgrid(pos, neg)]
    # Only use edges, avoiding repeated and redundant interior rays.
    masks = np.packbits(rays != 0, axis=1, bitorder="little")
    codes = masks[:, 0].astype(int) + 256 * masks[:, 1].astype(int)
    support = codes[a] | codes[b]
    edges = ((codes[None, :] & ~support[:, None]) == 0).sum(axis=1) == 2
    a, b = a[edges], b[edges]
    new = values[a, None] * rays[b] - values[b, None] * rays[a]
    new //= np.gcd.reduce(new, axis=1)[:, None]
    return np.vstack([rays[zero], new])


def witnesses(equalities, positives, targets, force_zero=False):
    """Write a positive multiple of each target in the span of known
    equalities plus a nonnegative combination of positive forms.

    For a contradiction by opposite entries, only equalities are used.
    """
    p, q = len(equalities), len(positives)
    choices = np.asarray(list(combinations(range(q), N - p)), dtype=int)
    bases = np.concatenate([
        np.broadcast_to(equalities, (len(choices), p, N)),
        positives[choices],
    ], axis=1)
    good = np.abs(np.linalg.det(bases)) > 0.5
    bases, choices = bases[good], choices[good]
    determinants = np.rint(np.abs(np.linalg.det(bases))).astype(np.int64)
    inverses = np.rint(
        np.linalg.inv(bases) * determinants[:, None, None]
    ).astype(np.int64)
    order = np.argsort(determinants)
    inverses = inverses[order]
    choices = choices[order]
    determinants = determinants[order]
    unresolved = np.arange(len(targets))
    out = np.zeros((len(targets), 1 + p + q), dtype=np.int64)
    for i in range(0, len(inverses), 16):
        # Try a batch of sixteen candidate bases on each unresolved target.
        coeffs = np.matmul(targets[unresolved], inverses[i:i+16])
        usable = (coeffs[:, :, p:] >= 0).all(axis=2)
        take = usable.any(axis=0)
        first = usable.argmax(axis=0)[take]
        values = coeffs[first, np.where(take)[0]]
        points = unresolved[take]
        out[points, 0] = determinants[i + first]
        out[points, 1:p+1] = values[:, :p]
        out[points[:, None], p+1+choices[i + first]] = values[:, p:]
        unresolved = unresolved[~take]
        if not len(unresolved):
            break
    assert not len(unresolved)
    out //= np.gcd.reduce(out, axis=1)[:, None]
    # Check every proposed identity in small integer arithmetic before
    # submitting it to the independent kernel checker.
    assert np.abs(out).max() < 64
    assert np.all(out[:, 0] > 0)
    assert np.all(out[:, p+1:] >= 0)
    assert np.all(out[:, 0, None] * targets ==
                  out[:, 1:p+1] @ equalities + out[:, p+1:] @ positives)
    assert np.all((out[:, p+1:].sum(axis=1) == 0) == force_zero)
    return out


def packed(coefficients):
    """First coefficient in the six least significant bits."""
    assert all(0 <= w < 64 for w in coefficients)
    return sum(w << (6 * i) for i, w in enumerate(coefficients))


def signed(coefficients):
    return [max(0, i) for i in coefficients] + [max(0, -i) for i in coefficients]


def lean_form(index):
    row = FORMS[index]
    pos = np.where(row > 0)[0].tolist()
    neg = np.where(row < 0)[0].tolist()
    return f"({pos},{neg})".replace(" ", "")


def lean_list(items):
    return "[" + ",".join(items) + "]"


def module(directory, name, imports, body):
    header = "\n".join("import ErdosNotes.P789." + path for path in imports)
    text = (header + "\n\n/-! Kernel-checked linear certificate. -/\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n"
            "namespace Erdos789.Linear\n\n" + "\n".join(body)
            + "\n\nend Erdos789.Linear\n")
    (directory / (name + ".lean")).write_text(text)


class Search:
    def __init__(self, middle_positive):
        self.positive = middle_positive
        self.strict = STRICT if middle_positive else STRICT[:11]
        self.nodes = []
        self.letter = "p" if middle_positive else "z"
        self.prefix = "Pos" if middle_positive else "Zero"

    def visit(self, rays, assumptions):
        points = rays @ TRANSFORM[:len(self.strict)]
        equalities = [FORMS[i] for i in assumptions]
        if not self.positive:
            equalities.append(MIDDLE)
        eq = np.array(equalities, dtype=int).reshape((-1, N))
        assumptions_text = [lean_form(i) for i in assumptions]
        if not self.positive:
            assumptions_text.append("middle")
        strict_text = "(gaps ++ [middle])" if self.positive else "gaps"
        p = len(eq)
        pairs = np.where(np.all(
            (points[:, None, :] + points[:, :, None]) == 0, axis=0))
        children = []
        if len(pairs[0]):
            i, j = (int(a[0]) for a in pairs)
            cert = witnesses(eq, self.strict, np.array([UNIT[i]+UNIT[j]]),
                             force_zero=True)[0].tolist()
            w = packed([cert[0]] + signed([-a for a in cert[1:p+1]]))
            proof = f"opposite {i} {j} {w} (by decide +kernel)"
        else:
            values = FORMS @ points.T
            signs = np.sign(values)
            low = signs.min(axis=1)
            high = signs.max(axis=1)
            forced = (high == 0) & (low == 0)
            unknown = (low < 0) & (high > 0)
            # Ignore already satisfied clauses, and prefer few children.
            active = ~forced[CLAUSES].any(axis=1)
            assert active.any()
            sizes = unknown[CLAUSES].sum(axis=1)
            sizes[~active] = 1000
            k = sizes.argmin()
            fixed = [i for i in CLAUSES[k] if not unknown[i]]
            sign = np.asarray([1 if high[i] > 0 else -1 for i in fixed])
            coeffs = witnesses(eq, self.strict, sign[:, None] * FORMS[fixed])
            coeffs[:, 0] *= sign
            certs = iter(coeffs.tolist())
            handles, words = [], []
            for i in CLAUSES[k]:
                if unknown[i]:
                    child = self.visit(intersect(rays, values[i]),
                                       (int(i),) + assumptions)
                    children.append(child)
                    handles.append(lean_form(i))
                    words.append("0")
                else:
                    cert = next(certs)
                    w = packed(cert[p+1:] + signed([-cert[0]] + cert[1:p+1]))
                    words.append(str(w))
            links = "trivial"
            if children:
                terms = [self.letter + str(j) for j in children]
                links = "⟨" + ",".join(terms + ["trivial"]) + "⟩"
            proof = (f"branch {list(SEVENS[k])} {lean_list(handles)} "
                     f"{lean_list(words)}\n    (by decide +kernel) {links}")
        i = len(self.nodes)
        statement = (f"theorem {self.letter}{i} : Refuted {strict_text} "
                     f"{lean_list(assumptions_text)} :=\n  {proof}")
        self.nodes.append((statement, children))
        return i

    def write(self, directory):
        root = self.visit(np.eye(len(self.strict), dtype=np.int64), ())
        for start in range(0, len(self.nodes), CHUNK):
            name = self.prefix + f"{start // CHUNK:03}"
            headers, body = set(), []
            for text, children in self.nodes[start:start+CHUNK]:
                for j in children:
                    if j < start:
                        headers.add("Tree." + self.prefix + f"{j // CHUNK:03}")
                body.append(text)
            module(directory, name, sorted(headers) or ["CheckTree"], body)
        print(self.prefix, len(self.nodes), "nodes")
        return "Tree." + name, self.letter + str(root)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    directory = parser.parse_args().directory
    directory.mkdir(exist_ok=True, parents=True)
    if any(directory.iterdir()):
        parser.error("Use an empty output directory.")
    pos, p = Search(True).write(directory)
    zero, z = Search(False).write(directory)
    module(directory, "Certificate", [pos, zero], [f"""theorem no_twelve (x : Nat → ℤ)
    (hx : ∀ i < 12, ∀ j < 12, i < j → x i < x j)
    (hn : ∀ i < 12, ∀ j < 12, x i + x j ≠ 0)
    (hc : 0 ≤ x 4 + x 5 + x 6 + x 7)
    (hf : ∀ l : List Nat, l.Nodup → l.length = 7 → (∀ i ∈ l, i < 12) →
      Fails x (sevenForms l)) : False :=
  refutation_sound {p} {z} x hx hn hc hf

#print axioms no_twelve"""])


if __name__ == "__main__":
    main()
