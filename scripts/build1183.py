"""Build the 131 independent subtrees in small batches to limit memory use."""
import argparse
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch", type=int, default=2, help="subtrees per Lake invocation")
    batch = parser.parse_args().batch
    if batch < 1:
        parser.error("--batch must be a positive integer")
    modules = sorted((ROOT / "Erdos1183" / "CertChunks").glob("C*.lean"))
    if not modules:
        raise SystemExit("No certificate modules found")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for start in range(0, len(modules), batch):
        targets = ["Erdos1183.CertChunks." + path.stem for path in modules[start:start+batch]]
        print(f"Building {start+1}–{start+len(targets)} of {len(modules)}", flush=True)
        subprocess.run(["lake", "build", *targets], cwd=ROOT, env=env, check=True)
    subprocess.run(["lake", "build", "Erdos1183"], cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
