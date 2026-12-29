# Erdős problems in Lean

Mathematical notes and reproducible proofs by **Angaisb_** with OpenAI Codex. The results below are partial advances or solutions of specified variants. Each note states the hypotheses, compares the result with earlier work and identifies the remaining question.

| Problem | Result | Lean entry point |
| --- | --- | --- |
| [312 · Reciprocal subsums](notes/312/) | Exact optimal error for $1<K\le 59/30$ with unrestricted positive denominators and multiplicities. A finite formula applies to every bounded range of $K$. | [Erdos312.epsilon_exact](ErdosNotes/P312.lean) |
| [1087 · Repeated distances](notes/1087/) | The exact limiting maximum proportion in **nine dimensions** is $1-3p^2+2p^3$, with $p=1/(1+\sqrt{192})$. The original question is planar. | [D9.limit_F9](ErdosNotes/P1087/Limit.lean) |
| [1183 · Monochromatic sublattices](notes/1183/) | $\liminf f(n)/n\ge 7/11$. For any smaller positive slope and all sufficiently large $n$, one colour admits every integer size up to that slope times $n$. | [Erdos1183.Upstream.eventually_prescribed_sizes](Erdos1183/LowerBoundCert.lean) |

## Checking the proofs

Install [Lean with elan](https://lean-lang.org/install/) and run the following in a fresh checkout. The [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json) pin Lean and Mathlib to version 4.36.0.

```sh
lake exe cache get
lake build ErdosNotes.P312
lake build ErdosNotes.P1087
python3 scripts/build1183.py --batch 2
lake build
lake env lean scripts/Audit.lean
```

To check a single result, fetch the cache and build only its target. The Python helper splits the large proof of 1183 into batches of independent Lean modules to limit peak memory. A direct `lake build Erdos1183` also works with sufficient memory. The complete proof tree is included. No search program or external solver is needed by Lean.

The [axiom audit](scripts/Audit.lean) checks the imported project theorems for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Individual source files also print the dependencies of their main results. For an additional kernel replay of an individual module, use a command such as `lake env leanchecker -v ErdosNotes.P312`. Each note describes its separate computational checks.

## Scope and credit

The submitter identified the model as **GPT-6.3 Astra** in OpenAI Codex. Codex agents developed the arguments, drafted the notes, wrote the formalizations and carried out separate reviews and computational checks. No independent human mathematical review is claimed. Lean checks the statements as formalized. The correspondence to the original questions and the comparisons with other work require separate scrutiny.

The [research record](RESEARCH.md) describes the main decisions and limitations. Problem numbers refer to [Thomas Bloom's collection](https://www.erdosproblems.com/). The development for 1183 adapts Nicolás Fernando Martini's project and uses Ali Uyar's rank-word method. See the [notice](Erdos1183/NOTICE), [license](Erdos1183/LICENSE) and the attribution in the individual notes.
