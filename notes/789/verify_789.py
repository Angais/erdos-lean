#!/usr/bin/env python3
"""Replay the Lean proofs for Erdős problem 789 with bounded parallelism.

Run `lake env python3 path/to/verify_789.py` from the Lean project root.
The default checks both exact intervals and the 78-element construction.
Use --target elementary to check only the short proof for 38 through 43.
Use --target six for the full first interval, --target exact for both,
or --target upper for the 78-element construction. Python 3.9+ is needed.
"""

from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import time

MODULE = "ErdosNotes.P789"
TARGETS = {
    "elementary": (MODULE + ".Elementary",),
    "six": (MODULE + ".ExactSix",),
    "exact": (MODULE + ".Exact",),
    "upper": (MODULE,),
    "all": (MODULE + ".Exact", MODULE),
}


def sources(roots):
    """Read each local import and return its prerequisites."""
    deps = {}

    def visit(name):
        if name in deps:
            return
        src = Path(*name.split(".")).with_suffix(".lean")
        imported = re.findall(r"^import\s+(ErdosNotes\.P789(?:\.\w+)*)\s*$",
                              src.read_text(encoding="utf-8"), flags=re.M)
        deps[name] = imported
        for other in imported:
            visit(other)

    for root in roots:
        visit(root)
    return deps


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, choices=(1, 2),
                        help="Maximum simultaneous Lean workers (default 1)")
    parser.add_argument("--target", choices=tuple(TARGETS), default="all")
    args = parser.parse_args()
    if not Path("ErdosNotes/P789/Core.lean").is_file():
        parser.error("run this command from the root of the Lean project")
    if not os.environ.get("LEAN_PATH"):
        parser.error("run through lake env so Mathlib is available")

    start = time.monotonic()
    subprocess.run(["lean", "--version"], check=True)
    deps = sources(TARGETS[args.target])
    graph = TopologicalSorter(deps)
    graph.prepare()
    print(f"Checking {len(deps)} modules", flush=True)

    with TemporaryDirectory(prefix="erdos789-") as tmp:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([tmp, env["LEAN_PATH"]])
        env["LEAN_NUM_THREADS"] = "1"

        def compile_module(name):
            src = Path(*name.split(".")).with_suffix(".lean")
            out = (Path(tmp) / src).with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "-j1", "-o", str(out), str(src)],
                           check=True, env=env)
            return name

        queue, running, count = [], set(), 0
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            while graph.is_active():
                queue.extend(graph.get_ready())
                while queue and len(running) < args.jobs:
                    running.add(workers.submit(compile_module, queue.pop(0)))
                finished, running = wait(running, return_when=FIRST_COMPLETED)
                for job in finished:
                    name = job.result()
                    graph.done(name)
                    count += 1
                    print(f"{count}/{len(deps)} checked {name}", flush=True)

    print(f"All requested modules checked in {time.monotonic() - start:.1f} seconds.")


if __name__ == "__main__":
    main()
