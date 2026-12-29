#!/usr/bin/env python3
"""Regenerate the finite-search proof partitions for Erdős problem 789.

Run from the Lean project root with Python 3.10 or later:
    python3 path/to/generate_scans.py /path/to/empty/output
Each emitted file belongs under ErdosNotes/P789/ at the same relative path.
The input data are the explicit integer lists in the Lean files. The planner
only decides where to split, and Lean verifies all leaves and joins.
"""

from argparse import ArgumentParser
from ast import literal_eval
from pathlib import Path
import re


def partition(host, k, v, limit):
    width = k * v + 1
    mask = sum(1 << (x + v) for x in host if x)
    splits = {}
    offset = width - v
    lo, hi = 2 * width, (k + 2) * width

    def visit(need, candidates, differences, path):
        if need == 1 and candidates:
            raise ValueError(f"Unresolved branch {path}")
        if candidates.bit_count() < need:
            return 0
        low = candidates & -candidates
        remaining = candidates ^ low
        shift = low.bit_length() - 1 + offset
        grown = differences | (differences << shift) | (differences >> shift)
        # Fold the offsets [2,k] and [k+2,2k], testing all forbidden
        # cardinality differences. The host excludes zero as a candidate.
        folded = (grown >> lo) | (grown >> hi)
        pair = folded | (folded >> width)
        four = pair | (pair >> (2 * width))
        if k == 7:
            forbidden = four | (pair >> (4 * width))
        elif k == 8:
            forbidden = four | (four >> (3 * width))
        else:
            forbidden = four | (four >> (4 * width))
        left = visit(need-1, remaining & ~forbidden, grown, 2 * path)
        right = visit(need, remaining, differences, 2 * path + 1)
        size = 1 + left + right
        if size > limit:
            splits[path] = size
            splits[2*path] = left
            splits[2*path+1] = right
        return size

    size = visit(k, mask, 1 << (k * width + v), 1)
    return splits, size


def render(folder, k, v, limit, quota, splits):
    private = "private " if k == 7 else ""
    suffix = {7: ".Small", 8: ".Middle", 9: ""}[k]
    namespace = "Erdos789" + suffix
    module = "ErdosNotes.P789" + suffix
    inputs = module + (".Input" if k == 9 else ".Core")

    def theorem(path):
        args = f"{path.bit_length()-1} {path}"
        proof = "by decide +kernel"
        if splits[path] > limit:
            proof = f"join {args} (by decide +kernel) v{2*path} v{2*path+1}"
        return f"{private}theorem v{path} : checked {args} = true := {proof}"

    def emit(name, imports, lines):
        out = "".join(f"import {m}\n" for m in imports) + "\n"
        if k == 7:
            out += "/-! The kernel checks each subtree and both children of every split. -/\n"
        out += "set_option maxRecDepth 8192\nset_option maxHeartbeats 0\n"
        if k == 7:
            out += "\n"
        out += f"namespace {namespace}\n\n"
        out += "\n".join(lines) + f"\n\nend {namespace}\n"
        (folder / f"{name}.lean").write_text(out, encoding="utf-8")

    def expand(path, lines):
        if splits[path] > limit:
            expand(2 * path, lines)
            expand(2 * path + 1, lines)
        lines.append(theorem(path))

    if k == 7:
        lines = []
        expand(1, lines)
        lines.extend(["", "theorem verified : finishJob root 197 28 = true := v1"])
        emit("Certificate", [inputs], lines)
        return

    groups, top = [], []

    def collect(path):
        size = splits[path]
        if size <= quota:
            if not groups or 4 * (groups[-1][0] + size) > 5 * quota:
                groups.append([0, []])
            groups[-1][0] += size
            expand(path, groups[-1][1])
            return
        collect(2 * path)
        collect(2 * path + 1)
        top.append(theorem(path))

    collect(1)
    imports = []
    for i, (_, lines) in enumerate(groups):
        name = f"Part{i:03d}"
        emit(name, [inputs], lines)
        imports.append(f"{module}.{name}")
    job = "root.done" if k == 9 else "finishJob root"
    top.append(f"theorem verified : {job} {k*v+1} {v} = true := v1")
    emit("Certificate", imports, top)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    if any(args.output.iterdir()):
        parser.error("output must be an empty directory")
    for group, n, k, v, limit, quota in (
            ("Small", 43, 7, 28, 2400, 0),
            ("Middle", 59, 8, 43, 2350, 90000),
            ("", 78, 9, 70, 3000, 100000)):
        root = Path("ErdosNotes/P789") / group
        text = (root / ("Input.lean" if k == 9 else "Core.lean")).read_text()
        host = literal_eval(re.search(r"^def host : List Int := (.*)$", text, re.M)[1])
        if len(host) != n or len(set(host)) != n or max(map(abs, host)) != v:
            raise ValueError(f"Unexpected data for {n} elements")
        splits, size = partition(host, k, v, limit)
        folder = args.output / group
        folder.mkdir(exist_ok=True)
        render(folder, k, v, limit, quota, splits)
        print(f"{n} elements, {size:,} branching visits", flush=True)


if __name__ == "__main__":
    main()
