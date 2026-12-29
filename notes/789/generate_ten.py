#!/usr/bin/env python3
"""Regenerate the optional ten-positive certificate from its mathematical rules.

Usage from the Lean project root, after installing the specified toolchain:
    lake env python3 path/to/generate_ten.py /path/to/empty/output
    diff -ru --exclude=Prelude.lean --exclude='*.olean' ErdosNotes/P789/Ten /path/to/empty/output

The generated files are plain Lean proofs. Only regeneration requires CaDiCaL
2.1.2 as shipped with Lean 4.36.0. Other versions may produce different hints.
Python 3.9 or later is required. No third-party Python modules are needed.
"""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, islice
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess


def positive_clauses():
    """Each tuple represents a sum equal to zero. A term ~i means -x[i]."""
    even, odd = range(5), range(5, 10)
    for a, b, c, d in combinations(even, 4):
        yield ("E", a, b, c, d), [
            (a, b, ~c), (a, b, ~d), (a, c, ~d), (b, c, ~d), (a, b, c, ~d)]
    a, b, c, d, e = odd
    yield ("O", a, b, c, d, e), [
        (a, b, c, ~d), (a, b, c, ~e), (a, b, d, ~e),
        (a, c, d, ~e), (b, c, d, ~e)]
    for a, b in combinations(even, 2):
        for p, q, r in combinations(odd, 3):
            clause = []
            for u, v in combinations((p, q, r), 2):
                clause.extend([(v, ~u, ~a), (v, ~u, ~b), (v, ~u, ~a, ~b),
                               (u, v, ~a), (u, v, ~b), (u, v, a, ~b)])
            yield ("M", a, b, p, q, r), clause


def expression(form):
    """Render the atom in the normal form used by Ten/Prelude.lean."""
    if form[0] < 5 or all((i if i >= 0 else ~i) >= 5 for i in form):
        return " + ".join(f"x {i}" for i in form[:-1]) + f" = x {~form[-1]}"
    a, b, *tail = form
    lhs = f"x {a} - x {~b}" if b < 0 else f"x {a} + x {b}"
    if len(tail) == 1:
        rhs = f"x {~tail[0]}"
    elif tail[0] < 0:
        rhs = f"x {~tail[0]} + x {~tail[1]}"
    else:
        rhs = f"x {~tail[1]} - x {tail[0]}"
    return f"{lhs} = {rhs}"


def support(ray):
    """Mask of positive gaps in the two ordered lists."""
    return sum(1 << i for i in range(10)
               if ray[i] != (ray[i-1] if i % 5 else 0))


def cut(rays, values):
    """Intersect the ordering cone with one homogeneous equality.

    For a positive and a negative ray, combine the two so the equality
    holds. The support test retains adjacent pairs. Every negative clause
    ultimately used is independently proved by Lean's omega tactic.
    """
    positive, negative, zero = [], [], []
    for ray, val in zip(rays, values):
        if val > 0:
            positive.append((ray, val, support(ray)))
        elif val < 0:
            negative.append((ray, -val, support(ray)))
        else:
            zero.append(ray)
    masks = [support(ray) for ray in rays]
    out = list(zero)
    for p, a, u in positive:
        for n, b, v in negative:
            if sum(mask & ~(u | v) == 0 for mask in masks) > 2:
                continue
            ray = tuple(a * x + b * y for x, y in zip(n, p))
            scale = gcd(*ray)
            out.append(tuple(x // scale for x in ray))
    return sorted(out)


def arithmetic_clauses(atoms):
    """Enumerate pairs and triples excluded by positivity and order."""
    @lru_cache(maxsize=None)
    def evaluate(ray):
        return tuple(sum(ray[i] if i >= 0 else -ray[~i] for i in f)
                     for f in atoms)

    def column(rays, i):
        return [evaluate(ray)[i] for ray in rays]

    initial = [tuple(int(i <= j and i // 5 == j // 5) for j in range(10))
               for i in range(10)]
    variables = range(len(atoms))
    first = [cut(initial, column(initial, i)) for i in variables]
    for i, j in combinations(variables, 2):
        v = column(first[i], j)
        if any(v) and not min(v) < 0 < max(v):
            yield (-i-1, -j-1)
    for i, j in combinations(variables, 2):
        v = column(first[i], j)
        if not min(v) < 0 < max(v):
            continue
        rays = cut(first[i], v)
        if all(r in first[i] for r in rays):
            continue
        for k, w in enumerate(zip(*(evaluate(r) for r in rays))):
            if k > j and any(w) and not min(w) < 0 < max(w):
                yield (-i-1, -j-1, -k-1)


def solve(atoms, labels, directory, solver):
    """Prune unused input clauses, then return the final proof hints."""
    clauses = directory / "clauses.txt"
    cnf, lrat = directory / "input.cnf", directory / "trace.lrat"
    count = 0
    with clauses.open("w") as out:
        for family in (labels, arithmetic_clauses(atoms)):
            for row in family:
                out.write(" ".join(map(str, row)) + " 0\n")
                count += 1
    for step in range(11):
        print(f"Pass {step + 1} with {count} clauses", flush=True)
        with cnf.open("w") as out, clauses.open() as src:
            out.write(f"p cnf {len(atoms)} {count}\n")
            shutil.copyfileobj(src, out)
        result = subprocess.run([solver, "--lrat", "--no-binary", "-q",
                                 str(cnf), str(lrat)], capture_output=True)
        if result.returncode != 20:
            raise RuntimeError(f"Expected UNSAT from CaDiCaL, got {result}")
        needed, steps = set(), {}
        for line in reversed(lrat.read_text().splitlines()):
            if " d " in line:
                continue
            tokens = [int(a) for a in line.split()]
            key = tokens[0]
            if needed and key not in needed:
                continue
            split = tokens.index(0)
            row, hints = tuple(tokens[1:split]), tokens[split+1:-1]
            if not hints or min(hints) <= 0 or (not needed and row):
                raise ValueError("Expected a unit-propagation proof ending in the empty clause")
            steps[key] = (row, hints)
            needed.update(hints)
        with clauses.open() as src:
            rows = {i: line for i, line in enumerate(src, 1) if i in needed}
        count = len(rows)
        clauses.write_text("".join(rows.values()))
    inputs = {k: tuple(map(int, row.split()[:-1])) for k, row in rows.items()}
    return inputs, steps


def chunks(values):
    rows = iter(values)
    while group := list(islice(rows, 128)):
        yield group


def declaration(key, row):
    complement = [f"(¬ e{i} x)" if i > 0 else f"e{-i} x" for i in row]
    goal = " → ".join(complement + ["False"])
    return f"theorem c{key} {{x : ℕ → ℤ}} (h : OddEvenBad x) : {goal} :=\n"


def disjunction_rule(n):
    props = [f"a{i}" for i in range(1, n+1)]
    names = [f"h{i}" for i in range(1, n+1)]
    out = "theorem no" + str(n) + " {" + " ".join(props) + " : Prop} (d : "
    out += " ∨ ".join(props) + ") :\n    "
    out += " → ".join([f"(¬ {p})" for p in props] + ["False"]) + " :=\n"
    out += "  fun " + " ".join(names) + " =>\n    "
    term = names[-1] + " d"
    for name in reversed(names[:-1]):
        term = "Or.elim d " + name + " fun d => " + term
    return out + term + "\n\n"


def proof_term(key, row, hints, clauses):
    """Translate a reverse unit-propagation step to ordinary proof terms."""
    def var(q):
        return f"p{q}" if q > 0 else f"n{-q}"

    known = {-q for q in row}
    instructions = []
    for j in hints:
        terms = clauses[j]
        unknown = [q for q in terms if -q not in known]
        if len(unknown) > 1 or any(q in known for q in terms):
            raise ValueError(f"Invalid propagation step {j} for {key}")
        term = f"c{j} h " + " ".join(var(-q) for q in terms)
        if not unknown:
            instructions.append((None, term, terms))
            break
        q = unknown[0]
        known.add(q)
        if q < 0:
            term = f"let {var(q)} : ¬ e{-q} x := fun {var(-q)} => {term}"
        else:
            term = (f"let {var(q)} : e{q} x := Classical.byContradiction "
                    f"fun {var(-q)} => {term}")
        instructions.append((q, term, terms))
    if instructions[-1][0] is not None:
        raise ValueError(f"Unfinished propagation for {key}")
    lines, used = [], set()
    for q, term, terms in reversed(instructions):
        if q is None or q in used:
            lines.append(term)
            used.update(-k for k in terms if k != q)
    out = declaration(key, row)
    if row:
        names = [var(-q) if -q in used else "_" for q in row]
        out += "  fun " + " ".join(names) + " =>\n"
    return out + "\n".join("  " + s for s in reversed(lines)) + "\n\n"


def generate(destination, atoms, labels, inputs, steps):
    def emit(name, imports, body, notes=None):
        code = "".join(f"import ErdosNotes.P789.Ten.{f}\n" for f in imports) + "\n"
        if notes:
            code += "/-!\n" + notes + "\n-/\n\n"
        code += ("set_option autoImplicit false\nset_option maxRecDepth 8192\n"
                 "set_option maxHeartbeats 1000000\n\nnamespace Erdos789.Ten\n\n")
        code += body + "\nend Erdos789.Ten\n"
        (destination / f"{name}.lean").write_text(code, encoding="utf-8")

    positive = {k: row for k, row in inputs.items() if row[0] > 0}
    negative = {k: row for k, row in inputs.items() if row[0] < 0}
    print(f"{len(positive)} positive clauses, {len(negative)} order conflicts, "
          f"{len(steps)} derived clauses")
    body = disjunction_rule(5) + disjunction_rule(18)
    for i, atom in enumerate(atoms, 1):
        body += f"abbrev e{i} (x : ℕ → ℤ) := {expression(atom)}\n"
    body += "\n"
    for key, row in positive.items():
        family, *args = labels[row]
        rule = {"E": "four_even", "M": "mixed", "O": "five_odd"}[family] + " h"
        if family != "O":
            rule += " " + " ".join(map(str, args)) + " (by decide)"
        body += declaration(key, row) + f"  no{len(row)} ({rule})\n\n"
    emit("Atoms", ["Prelude"], body, f"""These 320 equalities describe possible collisions for the sorted ten terms.
Each clause asserts that its equations cannot all fail. The generated proof
uses only the {len(positive)} positive clauses needed by the final derivation.""")

    arithmetic = []
    for j, items in enumerate(chunks(negative.items())):
        body = ""
        for key, row in items:
            names = " ".join("abc"[:len(row)])
            body += declaration(key, row) + f"  fun {names} => by\n"
            body += "    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h\n"
            body += "    omega\n\n"
        arithmetic.append(f"Order{j:02d}")
        emit(arithmetic[-1], ["Atoms"], body,
             "The displayed pairs or triples of equations contradict strict ordering.")
    emit("Order", arithmetic, "")

    clauses = {**inputs, **{k: row for k, (row, _) in steps.items()}}
    previous = "Order"
    for j, items in enumerate(chunks(sorted(steps.items()))):
        body = ""
        for key, (row, hints) in items:
            body += proof_term(key, row, hints, clauses)
        name = f"Deduce{j:02d}"
        if not row:
            body += (f"theorem impossible (x : ℕ → ℤ) : ¬OddEvenBad x := fun h => c{key} h\n\n"
                     "#print axioms impossible\n")
            name = "Certificate"
        emit(name, [previous], body, """Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.""")
        previous = name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cadical", default="cadical")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    if any(args.output.iterdir()):
        parser.error("output must be an empty directory")
    families = list(positive_clauses())
    atoms = list(dict.fromkeys(q for _, clause in families for q in clause))
    number = {q: i for i, q in enumerate(atoms, 1)}
    labels = {tuple(number[q] for q in clause): key for key, clause in families}
    with TemporaryDirectory(prefix="ten-positive-") as directory:
        inputs, steps = solve(atoms, labels, Path(directory), args.cadical)
    generate(args.output, atoms, labels, inputs, steps)


if __name__ == "__main__":
    main()
