# Research record

## 29 December 2026

This record distinguishes the scope of each Lean theorem from unresolved parts of the original question. Claims about related work refer to the sources consulted on this date. None is a claim of absolute priority.

### [19 · Erdős–Faber–Lovász](notes/19/)

[Beltran's finite check](https://erdosproblemaday.com/submission/4dsd3b) motivated a proof without a cutoff on the order. Giving every translation orbit its own colors can use too many. Pairing projective-plane orbits and fitting a matching into the existing colors removes the excess. Combining the families in decreasing order of line size lets each size use its own abelian group and labeling. Two-point lines are arbitrary. Removing the symmetry requirement for the larger lines remains open in this approach.

### [295 · Egyptian fractions](notes/295/)

At cutoff 1000, replacing selected terms from the initial consecutive block gives a 1777-term list, six shorter than [Brady's example](https://sciscape.io/p/8d3fe4e85a84fc44b93d810551f216b68fbebab97d338ac37bcaea3defdc98fd). A search with all denominators at most $10^{14}$ cannot find a list this short. The height obstruction and direct rational checks are independent of the search procedure. At 100 the harmonic crossing alone gives only 171. Bounding the greatest sum below one and treating large denominators separately raises the lower bound to 173. The next finite question is whether 173 terms can suffice. The asymptotic excess remains open.

### [312 · Reciprocal subsums](notes/312/)

The [original question](https://www.erdosproblems.com/312) allows unbounded multiplicities and asks for a uniform exponential estimate. The [earlier tables](https://erdosproblemaday.com/submission/gzthce) impose finite caps. The key step here is to remove sufficiently small reciprocals and prove exactly when restoring them preserves a threshold. Simple truncation alone loses the strict inequality at the endpoint. A size argument recovers it for positive denominators. An independent integer calculation checks the seven pieces of the answer across 5,765,760 compressed multiplicity patterns.

The finite formula handles every bounded range but the denominator cutoff grows rapidly. To settle the original question one would need a uniform estimate on the loss from the optimal subsum as the total mass grows.

### [629 and 901 · Choosability and Property B](notes/629/)

The Fano-plane product in [Aglave et al.](https://arxiv.org/abs/1602.00218) shortens a designated factor. Allowing that choice to depend on the three local witnesses improves the counts. At ranks 14 and 16 we also choose according to two line indices. A separate calculation expanded each product and checked all 158 signature triples. The resulting nine upper bounds do not determine exact minima. A natural next step is to optimize the choices jointly across lines.

### [789 · Separating subsets](notes/789/)

The [43-term](https://erdosproblemaday.com/day/789-h28-h29-equal-5) and [59-term](https://erdosproblemaday.com/submission/jd5mks) obstructions already give upper bounds. To match them we reduced to strong subsets in a single odd residue class modulo four. Nine elements there guarantee six, and twelve guarantee seven. The second implication uses a checked tree of linear equalities and inequalities, with no bound on the magnitude of the elements. The resulting exact intervals are $36$ through $43$ and $58$ through $59$.

Separately, a search starting from the 74-term example of backlands420 gave a [78-term example](notes/789/NINE.md). A direct subset-sum calculation counted 13,992 separating eight-subsets and no separating nine-subsets. Lean proves the existence of an eight-subset and the obstruction for nine. This gives an upper bound for the universal threshold at 78. Its exact value and the asymptotic question remain open here.

### [792 · Sum-free subsets](notes/792/)

The signed examples improve the ratio of [Martini's finite 26-element block](https://erdosproblemaday.com/submission/sfuhwg). Each of the five examples is saturated. Adding any new nonzero integer permits a larger sum-free subset. The exact maxima concern those examples. The universal guarantee at each of their five sizes still has two possible values. Resolving either value at 45 requires a different host or a uniform lower bound.

### [864 · One exceptional sum](notes/864/)

The [one-set argument of Plasma AI](https://erdosproblems.ai/wiki/research/erdos_864/second_order_construction) yields a larger individual correction. Optimizing each set separately does not preserve disjointness. A common shift and reflection allow the total number of deletions to be bounded across a partition. This proves a simultaneous gain on an infinite sequence of lengths. Extending the same packing guarantee to every sufficiently large length remains a separate question.

### [959 · Distance multiplicities](notes/959/)

Maximizing the number of unit pairs can also create many equal non-unit distances. We used algebraic models trading one quantity against the other. The 13-point example improves the lower end of [Beltran's interval](https://erdosproblemaday.com/submission/xdg8m9) from 23 to 24. Rational intervals and polynomial identities replace approximate matches. Closing the remaining gap to the reported upper bound 28 needs either better configurations or obstructions.

### [1011 · Triangle thresholds](notes/1011/)

[Henriksson](https://zenodo.org/records/24974410/files/Erdos-1011-triangle-thresholds.pdf) and [Davis and OpenAI Codex](https://itsdavis.com/solved-conjectures/results/erdos-1011/proof/) already give finite formulas for every order. We asked what data are sufficient to recover the entire sequence for fixed $r$. In the main case, deleting two color classes leaves a core of chromatic number exactly $r-2$. Its colorings give joint obstructions on the two deleted sides. Keeping a minimal pair of label families and accounting for imbalance between the sides gives a numerical score for each feasible row.

From an explicit quadratic cutoff in the minimum core order, only two adjacent core orders are needed. Solving each score inequality for the first order at which it holds gives a bounded list of integers for future queries. The [addendum](notes/1011/Screening.md) gives caps for generating the families at both orders. It combines the rainbow test and private color representatives from [the earlier support estimate](https://itsdavis.com/solved-conjectures/results/erdos-1011/support/) with a projection to a common set of vertices. If an upper-order row admits a larger bipartite part by increasing one side, a lower-order row does at least as well at the same query order. The [formal theorem](Erdos1011/Compact.lean) covers every $r,n$. We do not claim a new evaluation of the general coefficients, an efficient way to generate the data, or priority for an all-order algorithm.

### [1085 · Unit distances](notes/1085/)

[Swanepoel](https://arxiv.org/abs/0707.0213) gives eventual optimality for each fixed even dimension at least six. [Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-1085-unit-distances-finite-band) treats the first part of the range above twice the dimension. The spherical calculation alone does not give a bound for unrestricted points. After deleting vertices of high exceptional degree, a sparse distance matrix gives a rank argument for the remaining nonspherical configuration. Accounting for columns supported on a single basis position lets the proof handle every slope for $d\ge28$.

An independent program compared 77,688 values with the multipartite expression and checked 4,939 explicit constructions. The proof in Lean handles all cardinalities in the stated even dimensions. In odd dimensions the additional axis yields exact values in the stated intervals only. Further work could lower the even-dimensional threshold or extend the odd intervals. The planar problem remains open.

### [1087 · Four-point subsets](notes/1087/)

[Seijo's extension](https://github.com/palmentropyc/erdos-1087/blob/4fd74d1158f26c33358011b74314500d535f60d7/PROOF.md#8-limits) left the dimension-nine value open. A numerical matrix estimate cannot certify the zero-slack cases. The integer certificate and two separate calculations address those cases, and the formal argument transfers the graph bound to the exact limiting proportion. The dimension is essential. The theorem does not answer the [planar question](https://www.erdosproblems.com/1087).

### [1183 · Monochromatic sublattices](notes/1183/)

We started from [Uyar's method](https://doi.org/10.5281/zenodo.25228116) and [Martini's bound](https://erdosproblemaday.com/submission/vxzmxe). Accounting for each shared boundary led to a preliminary coefficient of $5/8$. The original three rules miss a set even on a six-rank example. Inserting a set across a join resolves that obstruction, and a tree with 304,755 terminal cases certifies $7/11$. The independent check constructs actual families at each leaf and tests closure. An additional selection argument gives exact sizes within a single colour.

The transfer has a large absolute Ramsey cost. The next question is whether the growth of the intersection-and-union problem is linear. The union-only problem has different hypotheses.

### [1192 · Representations by triples](notes/1192/)

[Hong](https://hexagonmath.org/pdf/2612.07887v1#page=4) proves a lower bound strictly above 60.01 for the upper mean square when the upper density of omissions is at most $10^{-7}$. Comparing three Fourier radii with the same averaging window forces an unbounded additive excess above $60.02L$. Finite summation by parts allows up to $L/5000000+O(1)$ omissions in each prefix. This argument only rules out small constants. It gives no decision about the existence of an order-three basis with finite upper mean square.
