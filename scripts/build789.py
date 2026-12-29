"""Build the independent Lean proof trees for problem 789 in small batches."""
import argparse
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch", type=int, default=2, help="parts per Lake invocation")
    batch = parser.parse_args().batch
    if batch < 1:
        parser.error("--batch must be a positive integer")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    folder = ROOT / "ErdosNotes" / "P789"
    parts = sorted(folder.rglob("Part[0-9]*.lean"))
    lower = sorted((folder / "Ten").glob("Order[0-9]*.lean"))
    lower.extend(sorted((folder / "Tree").glob("Pos[0-9]*.lean")))
    lower.extend(sorted((folder / "Tree").glob("Zero[0-9]*.lean")))
    parts.extend(lower)
    if not parts:
        raise SystemExit("No certificate modules found")
    for start in range(0, len(parts), batch):
        modules = [".".join(p.relative_to(ROOT).with_suffix("").parts)
                   for p in parts[start:start+batch]]
        print(f"Building {start+1}–{start+len(modules)} of {len(parts)}", flush=True)
        subprocess.run(["lake", "build", *modules], cwd=ROOT, env=env, check=True)
    subprocess.run(["lake", "build", "ErdosNotes.P789", "ErdosNotes.P789.Exact"], cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
