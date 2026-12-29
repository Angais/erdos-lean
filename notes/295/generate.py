"""Check or refresh the finite certificates in ErdosNotes/P295.lean.

Run with Python 3.9+ from any working directory. No nonstandard libraries.
By default the generator simply verifies agreement with bounds.json.
Use --write after an intentional update to the denominator data.
"""

import argparse
import json
from fractions import Fraction
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "bounds.json"
LEAN = HERE.parents[1] / "ErdosNotes" / "P295.lean"
MARK = "/- Generated certificates begin here. See notes/295/generate.py. -/\n\n"


def lean_list(xs, n, d):
    """Encode consecutive runs and long integers without changing their values."""
    terms = []
    chunk = []

    def flush():
        if chunk:
            # Wrap between entries, never inside a quotient.
            lines = []
            curr = "    ["
            for k, w in enumerate(chunk):
                piece = w + ("," if k+1 < len(chunk) else "]")
                if len(curr) > 5 and len(curr) + len(piece) > 93:
                    lines.append(curr.rstrip())
                    curr = "     "
                curr += piece + " "
            lines.append(curr.rstrip())
            terms.append("\n".join(lines))
            chunk.clear()

    i = 0
    while i < len(xs):
        end = i + 1
        while end < len(xs) and xs[end] == xs[i] + end - i:
            end += 1
        if end - i >= 8:
            flush()
            terms.append(f"    List.range' {xs[i]} {end-i}")
        else:
            for x in xs[i:end]:
                if x.bit_length() > (d // x).bit_length() + 420:
                    chunk.append(f'common{n} / {d // x}')
                else:
                    chunk.append(str(x))
                if len(chunk) >= 128:
                    flush()
        i = end
    flush()
    return "  List.flatten [\n" + ",\n".join(terms) + "\n  ]"


def harmonic_length(n):
    total = Fraction(0)
    t = 0
    while total < 1:
        total += Fraction(1, n + t)
        t += 1
    return t


def certificates(data):
    src = ""
    if not isinstance(data, dict) or not data:
        raise ValueError("Missing denominator data")
    for key in sorted(data, key=int):
        n = int(key)
        xs = data[key]
        if str(n) != key or n < 1:
            raise ValueError(f"Invalid cutoff {key}")
        if not isinstance(xs, list) or not xs or not all(type(x) is int for x in xs):
            raise ValueError(f"Invalid denominator list at cutoff {n}")
        if xs[0] < n or any(x >= y for x, y in zip(xs, xs[1:])):
            raise ValueError(f"Invalid denominator order or bounds at cutoff {n}")
        d = lcm(*xs)
        if sum(d // x for x in xs) != d:
            raise ValueError(f"Incorrect sum at cutoff {n}")
        m = len(xs)
        src += f"def common{n} : ℕ :=\n  {d}\n\n"
        src += f"def witness{n} : List ℕ :=\n{lean_list(xs, n, d)}\n\n"
        src += f"theorem expansion_{n} : HasExpansion {n} {m} :=\n"
        src += f"  expansion_of_witness {n} {m} common{n} witness{n} (by decide +kernel)\n\n"
        src += f"theorem k_{n}_le : k {n} ≤ {m} := k_le_of_expansion expansion_{n}\n\n"
        src += f"#print axioms expansion_{n}\n#print axioms k_{n}_le\n\n"
    for n in [100, 300, 1000]:
        t = harmonic_length(n)
        m = len(data[str(n)])
        src += f"theorem h_{n} : h {n} = {t} :=\n"
        src += f"  crossing {n} {t} 1000000000 (by decide +kernel)\n\n"
        src += f"theorem window_{n} : {t} ≤ k {n} ∧ k {n} ≤ {m} :=\n"
        src += f"  ⟨h_{n}.symm.le.trans (h_le_k (by decide) expansion_{n}), k_{n}_le⟩\n\n"
        src += f"#print axioms h_{n}\n#print axioms window_{n}\n\n"
    lengths = {n: harmonic_length(n) for n in range(32, 101)}
    slack = max(len(data[str(n)]) - t for n, t in lengths.items())
    if any(len(data[str(n)]) > 2*n - 5 for n in lengths):
        raise ValueError("A length exceeds the claimed linear upper bound")
    src += "set_option maxHeartbeats 800000 in\n"
    src += "theorem span_32_100 (N : ℕ) (hlo : 32 ≤ N) (hhi : N ≤ 100) :\n"
    src += f"    k N ≤ h N + {slack} ∧ k N ≤ 2*N - 5 := by\n"
    src += "  interval_cases N\n"
    for n, t in lengths.items():
        src += f"  · exact row {t} k_{n}_le (by decide +kernel) (by decide)\n"
    src += "\n#print axioms span_32_100\n\n"
    if any(5*len(data[str(25*m)]) > 9*(25*m) for m in [*range(4, 13), 40]):
        raise ValueError("A length exceeds the claimed bound on multiples of 25")
    src += "theorem multiples_25 (m : ℕ) (hm : (4 ≤ m ∧ m ≤ 12) ∨ m = 40) :\n"
    src += "    5 * k (25*m) ≤ 9 * (25*m) := by\n"
    src += "  rcases hm with ⟨hl,hu⟩ | rfl\n  · interval_cases m\n"
    for m in range(4, 13):
        src += f"    · exact (Nat.mul_le_mul_left 5 k_{25*m}_le).trans (by decide)\n"
    src += "  · exact (Nat.mul_le_mul_left 5 k_1000_le).trans (by decide)\n"
    src += "\n#print axioms multiples_25\n\n"
    return src + "end Erdos295\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace generated section")
    args = parser.parse_args()
    data = json.loads(DATA.read_text(encoding="utf-8"))
    old = LEAN.read_text(encoding="utf-8")
    if old.count(MARK) != 1:
        raise SystemExit("Expected one certificate marker in P295.lean")
    new = old.split(MARK)[0] + MARK + certificates(data)
    if args.write:
        LEAN.write_text(new, encoding="utf-8")
        print(f"Wrote {len(data)} upper bounds to {LEAN.name}")
    elif new != old:
        raise SystemExit("The certificates do not match bounds.json")
    else:
        print(f"{len(data)} upper bounds agree with {LEAN.name}")


if __name__ == "__main__":
    main()
