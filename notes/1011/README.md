# Triangle thresholds from cores with two fewer colors

**Angaisb_ · 29 December 2026** · [Paper with proof and references](paper.pdf) · [Screening addendum](Screening.md) · [Lean statement](../../Erdos1011/Compact.lean) · [Problem 1011](https://erdosproblemaday.com/problem/1011)

For every pair of natural numbers $r,n$, the following formula computes the least number of edges forcing a triangle in a graph on $n$ vertices of chromatic number at least $r$. The precomputation depends on $r$ alone. The result is an all-order structural reduction. Earlier all-order algorithms exist. The formulas can be prohibitively expensive to evaluate and we leave the numerical evaluation of the general coefficients open.

```lean
theorem compact_threshold (r n : ℕ) :
    IsLeast (thresholds r n) ((compact r).read n)
```

The [addendum](Screening.md) proves that the family sizes can be limited before enumeration and that every retained first order lies below an explicit bound. [Answer.lean](../../Erdos1011/Answer.lean) contains the original two-array theorem `description_threshold` from the paper.

The [definition of thresholds](../../Erdos1011/Threshold.lean) is the one in [Google DeepMind's Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1011.lean). The file [Main.lean](../../Erdos1011/Main.lean) also proves the statement with the original theorem and answer names using the longer, uncompressed finite maximum. Both versions take all $r,n$ without hypotheses.

## Main results

Set $T(t)=\lfloor t^2/4\rfloor$ for $t\ge0$. If $n<r$, the answer is zero. For $r\le2$ and $n\ge r$, it is $1+T(n)$. For $r=3$, it is zero up to $n=4$ and $2+T(n-1)$ thereafter.

For $r\ge3$ let $k=r-2$ and let $h$ be the least order supporting a triangle-free graph of chromatic number at least $k$. This number is computable by finite tests up to $2^k-1$ and equals the first positive order of the threshold two colors lower. Put $d=h+1$ and $N=6d^2-7d+12$.

| Query range | Core orders that suffice | Extra vertices |
| --- | --- | --- |
| Every $n$ | $h\le m\le\min(7d,\lfloor kn/r\rfloor)$ | One choice of independent label on each side, disjoint from the other choice |
| $n\ge11d$ | $h\le m\le\lfloor8d/3\rfloor$ subject to (8) in the paper | Empty labels suffice |
| $n\ge N$ | Only $m=h$ and $m=d$ | Empty labels suffice |

Every core tested for inclusion in the formula is triangle-free and must have chromatic number **exactly** $k$. The [structural proof](Structural.md) gives the simultaneous order and color bounds. The two sides consist of independent sets of vertices. Every side vertex is labeled by its neighborhood in the core. Opposite vertices are joined exactly when their labels are disjoint.

Keep only pairs of label families that form a minimal transversal of the **joint** exclusion sets in Section 2 of the paper. These sets come from proper $(k+1)$-colorings of the core and lists of subsets per color. Hitting every exclusion set is equivalent to requiring at least $r$ colors in the completed graph. Each retained label is necessary when the other labels of the pair are fixed. Separate rainbow tests on each side would lose the compatibility condition.

In the base graph let $w$ count vertices and $e$ count edges. Let $a,b$ count the neighbors in that base of the proposed extra left and right vertices. Require each count to be at least the size of the opposite family, the value for the empty label. Keep the row only if $w\le n$ and $rm\le kn$. Set $s=w-a-b$, $c=e-ab$, $z=w+|a-b|$. The threshold is the maximum of zero and the active scores

$$
1+T(n-s)+c-T(\max(0,z-n)).
$$

Each score comes from an actual graph with one fewer edge. Conversely, after reserving a minimal pair of families, one may concentrate all extra vertices of each side on just one label. If the two choices intersect, putting all extra vertices on the better side cannot lose edges. The remaining optimization is a product of two integers with a fixed sum and separate lower bounds. The last term prices the imbalance.

## How to discard the table

For $n\ge N$, in the two-order table each row has $s=m$. Choose a row $D$ of smallest $m=g$, then largest correction $C$, then smallest larger side $M$. The eventual threshold is $1+T(n-g)+C$. The two coefficients also optimize the deficit and signed correction over graphs of *all* orders, as proved in [Attainment.lean](../../Erdos1011/Attainment.lean) and [Coefficients.lean](../../Erdos1011/Coefficients.lean).

The excess $u(n)=f_r(n)-1-T(n-d)$ is nondecreasing from $N$ onward. For every integer $v$, [Inverse.lean](../../Erdos1011/Inverse.lean) gives the first $n\ge N$ with $u(n)\ge v$, or zero if none exists. The expression uses integer square roots and a minimum over the two-order table. It never has to scan all orders up to the last change.

The complete description for $r\ge4$ consists of the $N$ initial answers, one leading numerical row, fixed integer parameters and an array of first orders. Let $L=2(d-1)(d-2)$. The array has

* $L+d^2+1$ positions if $g=d$,
* $L+\max(d^2,C+M-1)+1\le L+d^2+2^h+1$ positions if $g=h$.

Each first order takes at most $2d+4$ bits. To query, use the initial answers below $N$. Above that cutoff take the largest stored level with positive first order at most $n$. Add it to $1+T(n-d)$ and take the maximum with the score of $D$. See [Packed.lean](../../Erdos1011/Packed.lean) and [Storage.lean](../../Erdos1011/Storage.lean). For $g=d$ the first order stored for $C$ gives the least permanent onset restricted to orders at least $N$. The full table also gives the [least unrestricted onset](../../Erdos1011/Tail.lean) for either shift.

The storage bounds apply after compilation. The reference definitions enumerate finite sets literally and can use enormous time and memory. In particular, even if a row is easy to evaluate, building the table in Lean may be impractical. The Python examples use different algorithms to illustrate some small inputs.

## Reproduction

The project pins Lean and Mathlib 4.36.0. From the repository root run

```sh
lake exe cache get
lake build Erdos1011
lake env lean --run notes/1011/Replay.lean
lake env lean notes/1011/Examples.lean
```

The root module [Erdos1011.lean](../../Erdos1011.lean) prints axiom dependencies. The main and auxiliary checks use only `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) loads only the external imports as background and then replays all 1,248 declarations from the 53 project modules, including the addendum in the Lean kernel. The project has no dependency on the Python calculations, external graph lists or another project's proof of the threshold formula. [Examples.lean](Examples.lean) runs small examples and prints key theorem types.

The optional numerical checks use Python 3.10 or later. The first two scripts and the last use NetworkX. Run with assertions enabled.

```sh
python3 notes/1011/check.py --direct --long
python3 notes/1011/dualize.py
python3 notes/1011/inverse.py
python3 notes/1011/screencheck.py
```

* [check.py](check.py) compares a direct color test and a completed-graph coloring test on 1,950 small instances. Direct and minimal-family computations agree through order 10 at three colors and 11 at four colors. The direct four-color test examines 954,515 pairs after filtering by the separate rainbow conditions. The longer minimal-family run gives $21,26,31$ for four colors at orders $11,12,13$.
* [dualize.py](dualize.py) constructs maximal compatible choices of labels at each color, combines them, and generates the minimal transversals of the complementary exclusion sets. At five colors, among the four unlabeled cores of orders 5 and 6 only the pentagon with an isolated vertex contributes. Its 14,108 ordered minimal pairs give 120 signatures after sorting the side sizes and retaining the core order and correction. The best correction is 5, with side sizes 6 and 11.
* [inverse.py](inverse.py) checks 57,600 synthetic level queries against direct integer maximization. It tests the arithmetic of the inverse, including rounding and negative corrections. The synthetic rows need not be realizable graphs.
* [screencheck.py](screencheck.py) tests the new preselection of cores against the same enumerator with all cores. At five colors, all 120 numerical signatures survive and both maxima agree from order 186 through 1,822.

## Scope, sources and credit

[Tyomkyn and Uzzell, Remark 4.6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf/) attribute the existence of an exact algorithm to Simonovits. [Henriksson, Theorem 1](https://zenodo.org/records/24974410/files/Erdos-1011-triangle-thresholds.pdf) and [Cinna Davis and OpenAI Codex, Section 2](https://itsdavis.com/solved-conjectures/results/erdos-1011/proof/) give earlier all-order finite formulas. We use the latter authors' comparison construction, interval for $g$ and edge estimate. Their absolute cap $5d$ is smaller than $7d$. Our simultaneous restrictions include the exact chromatic number of the core and the relative order bound.

Compare also their [cover method](https://itsdavis.com/solved-conjectures/results/erdos-1011/covers/) and [two eventual quadratics](https://itsdavis.com/solved-conjectures/results/erdos-1011/support/). We retain the imbalance penalty and derive the inverse above from an explicit quadratic cutoff. [Koch, Theorem 1](https://zenodo.org/records/25136618/files/Koch-1011.pdf) gives specialized six- and seven-color bounds. Our small checks agree with [Kitamura's four-color result](https://erdosproblemaday.com/problem/1011) and [Bitmatico's five-color result](https://erdosproblemaday.com/submission/z9t6gu). We claim neither priority for a finite algorithm nor new numerical evaluations in these cases. No general speed advantage over previous methods has been established.

OpenAI Codex agents developed the proofs, adapted the cited arguments, prepared the notes, wrote the formalization and ran the checks. The submitter identified the model as GPT-6.3 Astra. No independent human mathematical review is claimed. [Threshold.lean](../../Erdos1011/Threshold.lean) adapts the definition and elementary cases from Google DeepMind's Formal Conjectures, with the original header and [Apache 2.0 license](../../third-party/Apache-2.0.txt). The [TeX source](paper.tex) contains the text of the paper. The PDF also has running heads and page numbers.
