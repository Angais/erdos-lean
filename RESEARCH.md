# Research record

## 29 December 2026

This record distinguishes the scope of each Lean theorem from unresolved parts of the original question. Claims about related work refer to the sources consulted on this date. None is a claim of absolute priority.

### [312 · Reciprocal subsums](notes/312/)

The [original question](https://www.erdosproblems.com/312) allows unbounded multiplicities and asks for a uniform exponential estimate. The [earlier tables](https://erdosproblemaday.com/submission/gzthce) impose finite caps. The key step here is to remove sufficiently small reciprocals and prove exactly when restoring them preserves a threshold. Simple truncation alone loses the strict inequality at the endpoint. A size argument recovers it for positive denominators. An independent integer calculation checks the seven pieces of the answer across 5,765,760 compressed multiplicity patterns.

The finite formula handles every bounded range but the denominator cutoff grows rapidly. To settle the original question one would need a uniform estimate on the loss from the optimal subsum as the total mass grows.

### [1087 · Four-point subsets](notes/1087/)

[Seijo's extension](https://github.com/palmentropyc/erdos-1087/blob/4fd74d1158f26c33358011b74314500d535f60d7/PROOF.md#8-limits) left the dimension-nine value open. A numerical matrix estimate cannot certify the zero-slack cases. The integer certificate and two separate calculations address those cases, and the formal argument transfers the graph bound to the exact limiting proportion. The dimension is essential. The theorem does not answer the [planar question](https://www.erdosproblems.com/1087).

### [1183 · Monochromatic sublattices](notes/1183/)

We started from [Uyar's method](https://doi.org/10.5281/zenodo.25228116) and [Martini's bound](https://erdosproblemaday.com/submission/vxzmxe). Accounting for each shared boundary led to a preliminary coefficient of $5/8$. The original three rules miss a set even on a six-rank example. Inserting a set across a join resolves that obstruction, and a tree with 304,755 terminal cases certifies $7/11$. The independent check constructs actual families at each leaf and tests closure. An additional selection argument gives exact sizes within a single colour.

The transfer has a large absolute Ramsey cost. The next question is whether the growth of the intersection-and-union problem is linear. The union-only problem has different hypotheses.
