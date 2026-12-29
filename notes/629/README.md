# Shortening a Fano-plane product for bipartite list coloring and Property B

**Angaisb_ with OpenAI Codex** · 29 December 2026

A graph is $k$-choosable if it admits a proper coloring from every assignment of a list of $k$ colors to each vertex. Write $n(k)$ for the minimum number of vertices of a bipartite graph that fails this condition. Write $m(k)$ for the minimum number of edges in a $k$-uniform hypergraph of chromatic number three.

**Theorem.** The following finite upper bounds hold for [Erdős #629](https://www.erdosproblems.com/629) and [Erdős #901](https://www.erdosproblems.com/901).

| $k$ | $n(k)$ upper bound | Comparison for $n(k)$ | $m(k)$ upper bound | Comparison for $m(k)$ |
|---:|---:|---:|---:|---:|
| 11 | 43,754 | 45,562 | 21,877 | 25,449 |
| 13 | 297,054 | 321,002 | 165,657 | 200,889 |
| 14 | — | — | 481,821 | 528,218 |
| 16 | 5,790,700 | 6,400,000 | 3,266,163 | 3,308,499 |
| 17 | 16,430,326 | 16,443,166 | 8,215,163 | 10,375,782 |

The $n(k)$ comparisons come from [Kadalge's table](https://github.com/nik190799/math-proofs/blob/d70aad2d226eefec9d30ed4bb9ffc1a608004b78/erdos-629/upper-bounds/proof.md) for ranks 11 and 16, and [Martini's constructions](https://github.com/rolottr/erdos-629-bipartite-choosability-bounds/tree/4ee8404c4fd18c4b4317656bce41410ab354dd10) for ranks 13 and 17. The $m(k)$ comparisons come from [Aglave, Amarnath, Shannigrahi and Singh, Table 2](https://arxiv.org/pdf/1602.00218v4#page=16). We compare only with the cited bounds. We make no claim of exhaustive priority.

The dash at rank 14 means we give only the hypergraph improvement there. These constructions leave the exact values, the general determination of $n(k)$ and the asymptotic behavior of $m(k)$ unresolved.

The closest precedent is [Section 5 of Aglave et al.](https://arxiv.org/pdf/1602.00218v4#page=12) They substitute families at the points of the Fano plane and shorten the lists at a fixed point of a distinguished line. We choose the points to shorten separately for each triple of local witnesses. For example, at rank 13 this lowers the contribution of a single line from 39,015 to 27,759 sets. The rank-14 and rank-16 proofs use a further choice based on the indices of two Fano lines.

## Two reductions

Call a pair of finite families $(A,B)$ of $k$-sets on a common palette a rank-$k$ obstruction if every red-blue painting of the palette has an all-blue member of $A$ or an all-red member of $B$. Each of these alternatives is called a witness in its respective color. We refer to $(|A|,|B|)$ as the sizes. Interchanging $A$ and $B$ gives the mirror obstruction.

Assign the lists in $A$ to one part of a complete bipartite graph and the lists in $B$ to the other. In a proper list coloring, paint the colors used on the first part red and all remaining colors blue. Every list on the first part meets red and every list on the second part meets blue, a contradiction. Thus $n(k)\le |A|+|B|$.

A family has Property B if it admits a two-coloring with no monochromatic member. When $A=B$, the common family fails Property B, so $m(k)\le |A|$ for $k\ge2$. Indeed, take an inclusion-minimal non-two-colorable subfamily, remove one edge, and properly two-color the others. Reinstating the edge and recoloring one of its vertices with a third color gives a proper three-coloring. Each edge through that vertex contains at least one other vertex.

## Local families

Write $F$ for the family of seven triples

$$012,\quad034,\quad056,\quad135,\quad146,\quad236,\quad245.$$

Any two lines meet and every pair of points lies in exactly one line, as the list shows. In a painting without a monochromatic line each line would contain exactly one same-color pair. But if there are $s$ red points, the number of such pairs is $\binom{s}{2}+\binom{7-s}{2}\ge9$, contradicting the count of seven. Thus $(F,F)$ is an obstruction.

Start with an obstruction of rank $h-2$. Adjoin $h$ disjoint pairs $\{x_i,y_i\}$ of fresh colors. On each side take the following two kinds of sets.

* **Extensions** $E$ are unions of an old set on that side with one whole new pair.
* **Transversals** $T$ choose one element from each new pair. We specify which transversals to allow by giving the permitted weights, where the weight is the number of selected $y_i$.

We use four local families at this stage.

| Family | Old obstruction | $h$ | Blue weights | Red weights | Sizes |
|---|---|---:|---|---|---|
| $H_5$ | $(F,F)$ | 5 | even | even | $(51,51)$ |
| $H_7$ | $H_5$ | 7 | even | even | $(421,421)$ |
| $J$ | $(P,Q)$ | 4 | even | odd | $(16,24)$ |
| $S$ | triangle on both sides | 4 | $1,2,4$ | $1,2,4$ | $(23,23)$ |

Here $P$ consists of two disjoint pairs and $Q$ consists of their four transversals. If neither pair is all blue, both have a red point, yielding a red transversal. The triangle consists of the three two-element subsets of a three-point palette. The families $H_5,H_7,S$ are identical on the two sides. Their counts per side are $5\cdot7+16$, $7\cdot51+64$ and $4\cdot3+11$, respectively. For $J$ the counts are $4\cdot2+8$ and $4\cdot4+8$.

To check the rules, take a witness in the old obstruction. A whole new pair in the same color gives an extension. Otherwise every pair has a point of the opposite color. If a pair has both points of that opposite color, there are two monochromatic transversals of the opposite color differing at a single position, so at least one is permitted. If all pairs are mixed, the blue and red transversals are complementary. For odd $h$ one has even weight, while for $J$ they have equal parity. In either case one is allowed on the appropriate side. For $S$ the excluded weights $0,3$ cannot occur on two strings differing at a single position or on two complementary strings, which verifies both cases.

These local constructions use the Abbott–Hanson–Toft method and its two-family version due to Hanson, MacGillivray and Toft, as described in [Aglave et al., Section 2.2](https://arxiv.org/pdf/1602.00218) and [Kadalge, Rule 4](https://github.com/nik190799/math-proofs/blob/d70aad2d226eefec9d30ed4bb9ffc1a608004b78/erdos-629/upper-bounds/proof.md).

## Shorter witnesses

For a family of $h$-sets, a cover at rank $r$ means a fixed family of $r$-sets such that every original set contains at least one member. A monochromatic original set therefore supplies a witness of the same color in this cover. The following table gives the cover sizes used below. At full rank the cover is the family itself.

| Witness | Full rank | Full count | Cover of rank $h-2$ | Cover of rank $h-4$ |
|---|---:|---:|---:|---:|
| $E$ in $H_5$ | 5 | 35 | 7 | 3 |
| $T$ in $H_5$ | 5 | 16 | 8 | 2 |
| $E$ in $H_7$ | 7 | 357 | 51 | 15 |
| $T$ in $H_7$ | 7 | 64 | 32 | 8 |

An extension contains its old set. A Fano line contains one of the three singleton points of the fixed line $012$. Every $H_5$ set contains either one of the seven core lines or a transversal of the first three pairs, hence a member of a family of size $7+8=15$. For the transversals themselves take all $2^r$ choices on the first $r$ pairs.

## The outer Fano plane

Use disjoint local palettes at the seven points of another copy of $F$. Put $H_h$ at each of the points $0,1,2$ and a rank-$d$ family at the four other points, with $2d+h=k$. On each side separately, for each of the six lines other than $012$, form all unions of one full local set from each point on the line. These unions are $k$-sets. The four remaining points occur in all six possible pairs, so if their local family sizes on the given side are $a_3,\ldots,a_6$, the count is

$$|H_h|\sum_{3\le i<j\le6}a_i a_j.$$

For $012$ there are eight ordered patterns of the local types $E,T$. For each pattern, choose ranks by the rules below and form all unions of one member of each indicated cover. In every pattern the three ranks sum to $k$. All pattern choices are included in advance.

In any painting, choose one witness color and a corresponding full local set at each point. These seven colors give a monochromatic outer line. If the line is ordinary, the union of the three full sets is a witness. On $012$ the types of those three sets determine a pattern. Taking a contained member of each of the three covers gives a witness in the prescribed family on that side. This proves the obstruction property. The same argument applies when several lines need shortening. All counts below are upper bounds, so repeated unions can simply be discarded.

### Ranks 11 and 17

Use $(d,h)=(3,5)$ for 11 and $(5,7)$ for 17, with ordinary local families $F$ and $H_5$, respectively. Thus $k=3h-4$. When there are at least two extensions, shorten the first two extensions by two elements each. With a single extension, shorten that extension by four. With no extensions, shorten the last transversal by four. The numbers of generated sets per side are as follows.

| Pattern, including permutations | Rank 11 | Rank 17 |
|---|---:|---:|
| Six ordinary lines | $6\cdot7^2\cdot51=14{,}994$ | $6\cdot51^2\cdot421=6{,}570{,}126$ |
| $EEE$ | $7^2\cdot35=1{,}715$ | $51^2\cdot357=928{,}557$ |
| $EET$ | $3\cdot7^2\cdot16=2{,}352$ | $3\cdot51^2\cdot64=499{,}392$ |
| $ETT$ | $3\cdot3\cdot16^2=2{,}304$ | $3\cdot15\cdot64^2=184{,}320$ |
| $TTT$ | $2\cdot16^2=512$ | $8\cdot64^2=32{,}768$ |
| Total | $21{,}877$ | $8{,}215{,}163$ |

Both constructions are symmetric. The totals bound $m(k)$ and twice the totals bound $n(k)$.

### Rank 13

Use $(d,h)=(4,5)$, so $k=3h-2$. Shorten the first extension by two if one occurs, and otherwise shorten the last transversal by two. The count on $012$ per side is

$$7\cdot35^2+3\cdot7\cdot35\cdot16+3\cdot7\cdot16^2+8\cdot16^2=27{,}759.$$

Equivalently the four disjoint input patterns are $E\star\star$, $TE\star$, $TTE$ and $TTT$, where each star permits either type.

For the list-coloring bound put $J$ at points 3 and 4 and its mirror at 5 and 6. The ordinary lines give

$$51(16^2+4\cdot16\cdot24+24^2)=120{,}768$$

on each side. Thus $n(13)\le2(120{,}768+27{,}759)=297{,}054$. The two sides have equal counts but different families.

The same shortening rule works on several lines at once. For the hypergraph bound put $F$ at point 0 and $H_5$ at every other point. Each of the three lines through 0 already has rank 13. On each of the other four lines use the rank-13 rule above. This gives

$$m(13)\le 3\cdot7\cdot51^2+4\cdot27{,}759=165{,}657.$$

To see the gain from the shortening rule alone, keep the arrangement of Aglave et al. with $H_5$ on $012$ and $S$ elsewhere. Shortening a fixed point of $012$ would cost $(7+8)\cdot51^2=39{,}015$ on that line, giving the bound $200{,}889$ from their Section 5. Using our rule on that line instead gives $6\cdot23^2\cdot51+27{,}759=189{,}633$.

## Partial covers of Fano products

For ranks 14 and 16 we will shorten the union of two Fano lines only when their indices differ. When the indices agree we shorten a set at another point instead.

Index the seven lines $L_0,\dots,L_6$ in the order displayed above and let

$$\bigl(p(0),\ldots,p(6)\bigr)=(3,5,2,6,0,4,1).$$

For each $i$, the indices $j$ with $p(i)\in L_j$ are given by the following table.

| $i$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| $j$ | 1,3,5 | 2,3,6 | 0,5,6 | 2,4,5 | 0,1,2 | 1,4,6 | 0,3,4 |

Thus for $i\ne j$ exactly one of $p(i)\in L_j$ and $p(j)\in L_i$ holds. On two disjoint copies of the Fano plane take all 49 unions of one line from each copy. All 42 unions with distinct indices contain one of the following 14 four-element sets, where the two coordinates refer to the two copies.

$$\bigl(L_i,\{p(i)\}\bigr),\quad\bigl(\{p(i)\},L_i\bigr)\qquad(0\le i<7).$$

The seven unions with equal indices are left at full rank six. We call these seven the diagonal.

### Two kinds of rank-six families

**Products.** Apply the [Abbott–Moser product](https://arxiv.org/pdf/1602.00218v4#page=4) to a rank-two obstruction by replacing each point with a disjoint Fano plane. For each old edge take all 49 unions above. A local witness color at every Fano plane paints the old obstruction, proving that this product is an obstruction. The preceding partial cover is available separately on each old edge. The same substitution works with different families on the two sides, as in [Kadalge, Rule 3](https://github.com/nik190799/math-proofs/blob/d70aad2d226eefec9d30ed4bb9ffc1a608004b78/erdos-629/upper-bounds/proof.md). We will use the following products.

* $G$ is the product over the triangle. On each side there are $3\cdot49=147$ sets.
* $D$ is the product over $(P,Q)$, of sizes $(2\cdot49,4\cdot49)=(98,196)$. Its mirror has sizes $(196,98)$.

**Extensions.** Build $S_6$ from $S$ using six fresh pairs. On both sides allow transversal weights $0,2,3,5$. The excluded weights $1,4,6$ contain no consecutive weights and no two summing to six, so the extension proof applies. This gives $6\cdot23=138$ extensions and $1+15+20+6=42$ transversals, a total of 180 on each side.

Build $J_6$ from $J$ with six fresh pairs, allowing even weights on the blue side and odd weights on the red side. The parity argument for $J$ applies again. This gives $(6\cdot16+32,6\cdot24+32)=(128,176)$. For both $S_6$ and $J_6$ the transversals have a rank-four cover of size 16 on the first four pairs.

### Rank 14

Put $G$ at outer point 0, $H_5$ at points 1 through 4 and $S$ at points 5 and 6. The line $056$ and the four lines missing 0 already have rank 14 and together cost $147\cdot23^2+4\cdot51^2\cdot23$. For each of $012,034$ we have local ranks $6,5,5$ and remove two elements as follows.

* If at least one of the two rank-five witnesses is an extension, retain the first such extension's old Fano line. This costs $147\cdot7\cdot(35+2\cdot16)$.
* If both are transversals and the product at 0 is off the diagonal, use the 14 four-element sets for its underlying triangle edge. This costs $3\cdot14\cdot16^2$.
* If both are transversals and the product at 0 is on the diagonal, retain that six-element set and shorten one transversal to its first three pairs. This costs $3\cdot7\cdot8\cdot16$.

This proves

$$m(14)\le 147\cdot23^2+4\cdot51^2\cdot23+2\left(147\cdot7\cdot67+3\cdot14\cdot16^2+3\cdot7\cdot8\cdot16\right)=481{,}821.$$

### Rank 16

In both versions put $H_5$ at points 3 through 6. The three rank-six families on $012$ have different roles for the two bounds.

For the symmetric version use $S_6,G,G$ on $012$. The six ordinary lines cost $2(180+2\cdot147)\cdot51^2$. The remaining line has unshortened rank 18.

* If the witness at 0 is an extension, shorten it to its core at cost $23\cdot147^2$.
* Otherwise, if the product at 1 is off the diagonal, shorten it. If the product at 1 is on the diagonal but the one at 2 is off it, shorten the latter. These cases together cost $42\cdot3^2(14\cdot49+7\cdot14)$.
* When the witness at 0 is a transversal and both products are diagonal, shorten the transversal to its first four pairs. This costs $16\cdot3^2\cdot7^2$.

Thus

$$m(16)\le 2(180+2\cdot147)\cdot51^2+23\cdot147^2+9\left(42\cdot784+16\cdot49\right)=3{,}266{,}163.$$

For the bipartite graph use $D$ at 0 and the mirror of $J_6$ at both 1 and 2. On each side let $a$ be the number of underlying rank-two edges of $D$ and $c$ the size of the rank-four core of the two extension families. Thus $(a,c)$ is $(2,24)$ on the first side and $(4,16)$ on the second.

The six ordinary lines cost $2(49a+12c+64)\cdot51^2$. On $012$ apply the same order of choices as at rank 14.

* Shorten the first extension among positions 1 and 2 if possible. This costs $49ac(6c+64)$, since the two cases have costs $49ac(6c+32)$ and $49a\cdot32c$.
* When both are transversals, shorten an off-diagonal product at 0, or if it is diagonal, shorten the transversal at 1. This costs $a(14\cdot32^2+7\cdot16\cdot32)$.

Writing $C(a,c)$ for the sum of these contributions on a side, we get

$$n(16)\le C(2,24)+C(4,16)=2{,}865{,}956+2{,}924{,}744=5{,}790{,}700.$$

As before, these prescriptions define fixed families before painting. Every monochromatic outer line has a covered pattern, so each construction provides the required obstruction.

## Checking the results

The [Lean proof](../../ErdosNotes/P629.lean) works with finite families of sets of natural numbers. The list-coloring results are `Erdos629.n11`, `Erdos629.n13`, `Erdos629.n16` and `Erdos629.n17`. The hypergraph results are `Erdos629.m11`, `Erdos629.m13`, `Erdos629.m14`, `Erdos629.m16` and `Erdos629.m17`. All nine theorems use the same local constructions. In the formalization `J₆` already denotes the mirror of the $J_6$ defined in this note.

The definitions are adapted from the Formal Conjectures files for [list coloring](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean), [problem 629](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/629.lean) and [finite hypergraphs](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) under the [Apache 2.0 license](../../third-party/Apache-2.0.txt). In particular the five bounds for [problem 901](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/901.lean) are inequalities for `Hypergraph.minChromaticEdges k 3`. Lean includes the reduction to chromatic number exactly three.

Use Lean and Mathlib 4.36.0 as pinned in this repository. From the repository root run

```sh
lake exe cache get
lake build ErdosNotes.P629
```

The file prints the axiom dependencies of the nine theorems. The proof uses only Lean and Mathlib. The optional [Python check](check.py) requires Python 3.10 or later and the standard library.

```sh
python3 notes/629/check.py
python3 notes/629/check.py --expand
```

The first command checks the local painting rules and the cardinalities. For the larger extension families it enumerates all paintings of the new pairs with both possible old witness colors. On each outer line it also verifies that every triple of full local witnesses contains a prescribed union. This last test groups local sets by the covers they meet, leaving 158 triples of group labels across the constructions. The second command additionally generates every prescribed union and checks its size. Neither test enumerates every painting of the large final palettes.

## Credit

OpenAI Codex agents developed the constructions, wrote this note and the Lean proof, and carried out separate checks of the arguments and computations. The submitter identified the model as **GPT-6.3 Astra**. No independent human review is claimed.
