# Seven strongly separating integers from twelve in one odd class modulo four

Call a finite set **strong** if any two subsets of equal sum have equal cardinality, including the empty subset.

**Theorem.** Among twelve different integers congruent to each other modulo four and all odd, there are seven forming a strong set. The number twelve is best possible.

This is a finite lemma for Erdős problem 789. It concerns a single residue class. The passage to unrestricted hosts requires the parity argument in the main proof.

## Reduction to homogeneous linear relations

Assume no seven elements form a strong set. In a collision, reduce the equality of sums modulo four. The residue of every term is a unit, so the two cardinalities agree modulo four. After deleting common terms, the larger set has four more terms than the smaller one. Since their disjoint union has size at most seven, their sizes are either four and zero, or five and one.

Thus for each seven-element selection, at least one of the following 77 linear forms vanishes.

* The 35 sums of four distinct entries in the selection.
* The 42 forms obtained by choosing six entries and subtracting one of them from the sum of the other five.

Sort the twelve numbers as $x_0<\cdots<x_{11}$. No pair has sum zero, even when both terms are the same, since that sum is two modulo four. Reversing the order and negating all entries preserves collisions and permits the assumption
$$
m=x_4+x_5+x_6+x_7\geq 0.
$$
We now work with just the ordering, the nonzero pair sums and the 77 alternatives for each selection. No bound on the magnitude of the entries is imposed.

## The finite certificate

At each node, $P$ is a list of strictly positive forms and $E$ is a list of forms known to vanish. The eleven differences $x_{i+1}-x_i$ always belong to $P$. There are two roots. If $m>0$ we append $m$ to $P$, and if $m=0$ we put it in $E$.

A node picks seven indices. For each of their 77 alternatives $f$ it either provides a child with $f$ added to $E$ or proves that $f$ cannot vanish. In the latter case the witness is a linear identity
$$
\sum_{p\in P} a_p p + \sum_{e\in E} b_e e + c f = 0,
$$
where the $a_p$ are nonnegative integers with at least one positive and the other coefficients are signed integers. If $f$ vanished, evaluation at the proposed twelve entries would make the left side positive, a contradiction. A different terminal step can certify that a nonzero multiple of some $x_i+x_j$ is in the span of $E$. This contradicts the nonzero pair sums.

The files under `ErdosNotes/P789/Tree` contain the full certificate.

| Root condition | Nodes | Seven-index selections checked | Opposite-pair contradictions | Linear exclusions of individual alternatives |
| --- | ---: | ---: | ---: | ---: |
| $m>0$ | 1,556 | 1,544 | 12 | 117,333 |
| $m=0$ | 971 | 947 | 24 | 71,949 |
| Total | 2,527 | 2,491 | 36 | 189,282 |

The 2,491 selections give 191,807 alternatives in all. Subtracting the 189,282 exclusions leaves exactly 2,525 edges, the number of nonroot nodes. Every remaining alternative is checked by a child proof.

## How to verify

In the Lean project, compile the module `ErdosNotes.P789.Tree.Certificate`. Its theorem `Erdos789.Linear.no_twelve` gives the contradiction in the ordered formulation. The lemma `Erdos789.Linear.twelve_seven_of_cert` in `SevenForms.lean` applies this certificate to the original sets of integers.

The checker is split into three small files.

* `Linear.lean` defines the signed lists of indices and enumerates the 77 alternatives.
* `Balance.lean` checks linear identities. Each signed coefficient is implemented using its nonnegative parts on a form and its negative. Each part uses six bits. The index lists on the two sides are compared by counting occurrences in base 65,536. A length check before multiplication bounds the number of terms on either side by less than 1,024. Hence after multiplication by coefficients at most 63, no digit can carry. Lean proves that equality of the packed numbers implies a permutation of the expanded lists, and therefore an identity at every input.
* `CheckTree.lean` validates the index selections, the linear exclusions, the opposite-pair contradictions and the links between nodes. The generated theorems use kernel evaluation for the finite arithmetic.

The generator is optional. To regenerate the 81 source files in an empty directory, run

```sh
python3 notes/789/generate_twelve.py regenerated-tree
```

The distributed files were generated with Python 3.14 and NumPy 2.3.5. The generator treats the ordered differences and the central sum as coordinates of a nonnegative cone. It tracks candidate rays after adding a vanishing form and prefers a seven-index selection leaving few alternatives with changing sign. For a fixed sign, it searches bases of the defining rows for coefficients of a linear identity. Numerical matrix inversion only proposes coefficients. The script rechecks the identities in small integer arithmetic, and the Lean kernel independently verifies every certificate. The correctness proof uses no assumption about the completeness of the ray search or the numerical solver.

## Sharpness

The following eleven entries are all one modulo four.
$$
-27, -23, -19, -11, -3, 1, 5, 9, 13, 17, 25.
$$
Of their 330 seven-element selections, 315 contain four entries summing to zero. Each of the remaining 15 contains five entries summing to a sixth one. Both types contradict strength. The theorem `Erdos789.Linear.eleven_obstruction` in `ClassBounds.lean` checks all 330 cases independently of the twelve-element certificate.
