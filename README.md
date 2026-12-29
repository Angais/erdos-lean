# Erdős problems in Lean

Mathematical notes and reproducible proofs by **Angaisb_** with OpenAI Codex. The results below are partial advances or solutions of specified variants. Each note states the hypotheses, compares the result with earlier work and identifies the remaining question.

**Triangle thresholds.** For any fixed minimum chromatic number $r$, a finite calculation gives the least edge threshold for every number of vertices. The [paper](notes/1011/paper.pdf) reduces the main case to graphs of chromatic number exactly $r-2$ and derives an integer formula for the first order at which each excess level is attained. The [addendum](notes/1011/Screening.md) bounds the families before enumeration. The [Lean theorem](Erdos1011/Compact.lean) covers all $r,n$. The initial calculation can be prohibitively expensive.

**Unit distances.** For every even dimension $d\ge28$ we obtain the maximum number of unit distances among $n$ points for every $n$. The [paper](notes/1085/paper.pdf) also gives exact intervals in smaller and odd dimensions. The [Lean statement](Erdos1085/AllMain.lean) includes a version using only Mathlib definitions.

| Problem | Result | Lean entry point |
| --- | --- | --- |
| [19 · Erdős–Faber–Lovász](notes/19/) | All orders when the incidence patterns of size $k\ge3$ are closed under translations by a finite abelian group. The group and labeling may depend on $k$. Two-clique vertices are unrestricted. | [Erdos19.EFLConfig.erdos19_by_size](ErdosNotes/P19/BySize.lean) |
| [295 · Egyptian fractions](notes/295/) | $173\le k(100)\le180$, $k(300)\le538$, $k(1000)\le1777$. Every optimal list at cutoff 1000 has a denominator above $10^{14}$. | [Erdos295.bounds_100 and optimal_1000](ErdosNotes/P295Bounds.lean) |
| [312 · Reciprocal subsums](notes/312/) | Exact optimal error for $1<K\le 59/30$ with unrestricted positive denominators and multiplicities. A finite formula applies to every bounded range of $K$. | [Erdos312.epsilon_exact](ErdosNotes/P312.lean) |
| [629 and 901 · List coloring and Property B](notes/629/) | Nine finite upper bounds, including $n(13)\le297054$ for bipartite list coloring and $m(13)\le165657$ for non-two-colorable hypergraphs. | [Erdos629.n13 and m13](ErdosNotes/P629.lean) |
| [789 · Separating subsets](notes/789/) | $h(n)=6$ for $36\le n\le43$ and $h(n)=7$ for $58\le n\le59$. A [78-element construction](notes/789/NINE.md) gives $h(n)\le8$ through 78. | [Erdos789.exact_intervals](ErdosNotes/P789/Exact.lean) and [bound_78](ErdosNotes/P789.lean) |
| [792 · Sum-free subsets](notes/792/) | Five signed examples give $F^*(n)\le\lfloor(17n+54)/45\rfloor$ for $n\ne15$. The largest sum-free subset of the 45-element example has size 17. | [Erdos792.uniform_except](ErdosNotes/P792.lean) |
| [864 · One repeated sum](notes/864/) | Disjoint sets with a common exceptional sum cover at least $2N/3+c_d N^{3/4}$ points for infinitely many $N$. Also $F(313)\ge27$ and $F(410)\ge30$. | [Erdos864.Folding.frequently_gain](ErdosNotes/P864Asympt.lean) |
| [959 · Planar distance multiplicities](notes/959/) | Algebraic configurations bound the gap between the two largest multiplicities from below for 13 through 24 points, including $M(13)\ge24$ and $M(24)\ge58$. | [Erdos959.lower_bounds](Erdos959/Bounds.lean) |
| [1011 · Triangle thresholds](notes/1011/) | An exact reduction for all $r,n$. Beyond an explicit cutoff, only two core orders are needed. A table of first occurrences replaces the graph data. | [Erdos1011.compact_threshold](Erdos1011/Compact.lean) |
| [1085 · Unit distances](notes/1085/) | Every $n$ in even $d\ge28$. Exact values through $6d$ in even $d\ge14$ and through $6d-4$ in odd $d\ge17$. | [Erdos1085.all_maximum](Erdos1085/AllMain.lean) |
| [1087 · Repeated distances](notes/1087/) | The exact limiting maximum proportion in **nine dimensions** is $1-3p^2+2p^3$, with $p=1/(1+\sqrt{192})$. The original question is planar. | [D9.limit_F9](ErdosNotes/P1087/Limit.lean) |
| [1183 · Monochromatic sublattices](notes/1183/) | $\liminf f(n)/n\ge 7/11$. For any smaller positive slope and all sufficiently large $n$, one colour admits every integer size up to that slope times $n$. | [Erdos1183.Upstream.eventually_prescribed_sizes](Erdos1183/LowerBoundCert.lean) |
| [1192 · Additive bases](notes/1192/) | For ordered triples, the sum of squared counts on $[0,L)$ exceeds $60.02L$ by an unbounded amount. The theorem permits a sparse set of omissions. | [ThreeRadii.unbounded_excess_sparse](ErdosNotes/P1192.lean) |

## Checking the proofs

Install [Lean with elan](https://lean-lang.org/install/) and run the following in a fresh checkout. The [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json) pin Lean and Mathlib to version 4.36.0.

```sh
lake exe cache get
lake build Erdos1011
lake env lean --run notes/1011/Replay.lean
lake build Erdos1085
lake build Erdos959
lake build ErdosNotes.P19
lake build ErdosNotes.P295Bounds
lake build ErdosNotes.P312
lake build ErdosNotes.P629
lake build ErdosNotes.P792Powers
lake build ErdosNotes.P864Asympt ErdosNotes.P864Steps
lake build ErdosNotes.P1087
lake build ErdosNotes.P1192
python3 scripts/build789.py --batch 2
python3 scripts/build1183.py --batch 2
lake build
lake env lean scripts/Audit.lean
```

To check a single result, fetch the cache and build only its target. The two Python helpers split the large proofs of 789 and 1183 into batches of independent Lean modules to limit peak memory. The complete proof trees are included. Lean needs no external solver or search program.

The [axiom audit](scripts/Audit.lean) checks the imported project theorems for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Individual source files also print the dependencies of their main results. For an additional kernel replay of an individual module, use a command such as `lake env leanchecker -v ErdosNotes.P312`. Each note describes its separate computational checks.

## Scope and credit

The submitter identified the model as **GPT-6.3 Astra** in OpenAI Codex. Codex agents developed the arguments, drafted the notes, wrote the formalizations and carried out separate reviews and computational checks. No independent human mathematical review is claimed. Lean checks the statements as formalized. The correspondence to the original questions and the comparisons with other work require separate scrutiny.

The [research record](RESEARCH.md) describes the main decisions and limitations. Problem numbers refer to [Thomas Bloom's collection](https://www.erdosproblems.com/). The development for 1183 adapts Nicolás Fernando Martini's project and uses Ali Uyar's rank-word method. See the [notice](Erdos1183/NOTICE), [license](Erdos1183/LICENSE) and the attribution in the individual notes.

The unit-distance project extends Fernando Moreno Ruiz's [Lean development](Erdos1085/NOTICE). See the [original license](Erdos1085/LICENSE-MORENO) and [Apache 2.0 text](Erdos1085/LICENSE-APACHE-2.0). Where definitions or code come from Google's Formal Conjectures or Mathlib, the source headers and individual notes give attribution. The [Apache 2.0 license](third-party/Apache-2.0.txt) is included.
