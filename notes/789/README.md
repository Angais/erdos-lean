# Two exact intervals for the separating-subset threshold

**Angaisb_**, with OpenAI Codex. The submitter identified the model as GPT-6.3 Astra.

For [Erdős problem 789](https://www.erdosproblems.com/789), a finite set of
integers is **separating** if two nonempty subsets with equal sums always
have equal sizes. The subsets may overlap, and each summand occurs at most
once on each side. Let $h(n)$ be the largest size of a separating subset
guaranteed in every $n$-element set of integers. This agrees with the
[Formal Conjectures definition](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/789.lean).

We obtain ten exact values.

| Host sizes | Threshold | Uniform lower bound |
| --- | ---: | --- |
| $36\le n\le 43$ | $h(n)=6$ | $h(n)\ge 6$ for every $n\ge36$ |
| $58\le n\le 59$ | $h(n)=7$ | $h(n)\ge 7$ for every $n\ge58$ |

The contribution is the lower bounds. The matching upper bounds use the
existing constructions of [Erdős Problem a Day, 13 October 2026](https://erdosproblemaday.com/day/789-h28-h29-equal-5)
and [backlands420, 24 December 2026](https://erdosproblemaday.com/submission/jd5mks).
We give Lean proofs of both directions. A separate [78-element construction](NINE.md)
gives $h(n)\le8$ for $n\le78$, extending the earlier range through 74.
The [proof](../../ErdosNotes/P789.lean) determines the exact maximum on that
particular host. The universal value $h(78)$ and the growth-rate question
remain open here.

## A parity reduction

Call a set **strong** if the same condition also compares the empty
subset. Write $S(X)=\sum_{x\in X}x$. Every strong set is separating.
A guarantee for $N$ nonzero elements therefore applies to arbitrary
hosts of size $N+1$, since discarding zero costs at most one element.

Suppose $N$ nonzero integers guarantee a strong $k$-set and $r$ integers
in a single odd residue class modulo four guarantee a strong $(k+1)$-set.
Then $N+2(r-1)$ nonzero integers guarantee a strong $(k+1)$-set.

Indeed, divide out their largest common power of two, preserving every
equality of subset sums. There is now an odd element. If either odd
class has at least $r$ elements, we are done. Otherwise there are at
least $N$ even elements. Choose a strong $k$-set among them and adjoin
one odd element. Parity forces the odd element to occur on both sides
of any equal-sum relation or on neither side.

Here is the arithmetic of the proof.

| Input | Residue-class lemma | Output |
| --- | --- | --- |
| Ten positive terms guarantee five strong terms | At least ten of 19 nonzero terms have the same sign | 19 nonzero terms guarantee five |
| 19 nonzero terms guarantee five | Nine in one odd class guarantee six | $19+2(9-1)=35$ nonzero terms guarantee six |
| 35 nonzero terms guarantee six | Twelve in one odd class guarantee seven | $35+2(12-1)=57$ nonzero terms guarantee seven |

Negation preserves the strong property. Thus the first row follows from
the known ten-positive lemma. Below we explain both an elementary route
to a slightly weaker starting point and our separate Lean verification
of that lemma.

## Nine terms in one odd class suffice for six

Suppose $B$ has five or six terms in a single odd residue class modulo four.
Two equal sums imply that their cardinalities agree modulo four. If the
sizes differ, the difference is exactly four. Write $T$ for the larger
subset and $U$ for the smaller. Then
$$
S(B)=S(B\setminus T)+S(U),\qquad |B\setminus T|+|U|=|B|-4.
$$
Thus failure of strength implies $S(B)=x$ for a five-set or $S(B)=x+y$
for a six-set, with $x,y\in B$ and repetition allowed.

Split nine terms of one odd class modulo four by their residues modulo
eight. Six in one class work by comparing subset sizes modulo eight.
Otherwise the two classes $X,Y$ have sizes five and four respectively.
We choose four terms $U$ of $X$ and two terms $V$ of $Y$. If the union
failed to be strong, its total would be the sum of two of its terms.
Those terms must come one from each class. Indeed, writing $u$ for the
odd residue of $X$, the total is $6u$ modulo eight, whereas two in
either one class sum to $2u$. Cancelling the chosen term of $V$ leaves
$$y=x-S(U)\qquad (x\in U,\ y\in V).$$
To avoid this, put $a=\min X$, $e=\max X$, and $t=a+e-S(X)$.
At least two elements of $Y$ are strictly on the same side of $t$.
If they are above $t$, use them as $V$ and take $U=X\setminus\{a\}$,
so $x-S(U)\le t$ for every $x\in U$. If they are below $t$, omit $e$
instead and the inequalities reverse. This proves the claim.

## Twelve terms in one odd class suffice for seven

In a collision in a seven-set, cancel common terms. The two sides have
sizes congruent modulo four, with total size at most seven. If the sizes
differ they are four and zero or five and one. For each seven-subset
there are consequently 35 possible zero four-sums and 42 possible
five-against-one equalities.

Sort twelve terms as $x_0<\cdots<x_{11}$. No pair sums to zero, since
each pair sum is two modulo four. Reversing the list and negating it
lets us assume $x_4+x_5+x_6+x_7\ge0$. If all seven-subsets failed,
each would satisfy at least one of its 77 equalities. A finite tree of
linear identities shows that this system is inconsistent. At each node
we choose one seven-subset. Every alternative either passes to a child
or is excluded by a linear combination of known equalities and positive
gaps. The certificate checks 189,282 such exclusions, along with 36
leaves that force a zero pair sum. No bound on the magnitude of the
twelve integers is used. [The detailed proof](TWELVE.md) explains the
two roots, the exact arithmetic and the verification.

All three one-class guarantees used here and below are sharp for
strong subsets. The following lists consist of terms congruent to
one modulo four. Lean checks the failures in `ClassBounds.lean`.

| Desired strong size | Sufficient number | Example with one fewer and no such subset |
| ---: | ---: | --- |
| 5 | 6 | $-7,-3,1,5,9$ |
| 6 | 9 | $-15,-11,-7,-3,1,5,9,13$ |
| 7 | 12 | $-27,-23,-19,-11,-3,1,5,9,13,17,25$ |

## A short independent route to $h(n)\ge6$ for $n\ge38$

**Four from eleven nonzero integers.** At least six have the same sign.
After negating if necessary, take the largest two positive elements
$e<f$ and three smaller positive elements $x<y<z$, avoiding $f-e$.
The three sums $x+y<x+z<y+z$ cannot be precisely $e,f-e,f$, since
$y+z<(x+y)+(x+z)$. Choose a pair whose sum avoids those three values
and adjoin $e,f$. To see that the four chosen elements are strong,
cancel common terms in a hypothetical collision of unequal sizes.
By positivity one side must be a singleton, equalling the sum of two
or three smaller terms. Our exclusions rule out every such equality.

**Five from six in one odd class modulo four.** Take six elements $P$
of that class and set $s=S(P)$. If no five were strong, applying the
five-set observation above to $P\setminus\{x\}$ would put $s-x$ in $P$
for every $x\in P$. Reflection $x\mapsto s-x$ then permutes $P$.
Summing gives $s=6s-s$, hence $s=0$. But the sum of six such terms is
two modulo four.

Applying the parity reduction twice gives $11+2(6-1)=21$ nonzero terms
for five and then $21+2(9-1)=37$ for six. This proof of the lower bound
for $n\ge38$ uses no large finite certificate.

## Verification of the ten-positive lemma

The statement that ten positive integers guarantee a strong five-set
was already proved in [coleski/erdos789](https://github.com/coleski/erdos789).
The empty sum presents no issue for positive hosts. We use a different
finite reduction so the complete argument can be checked in one Lean
project.

Divide out the common power of two. If six terms are even, use the
four-from-six positive argument above and adjoin an odd term.
If six are odd, choose the largest and four of the other five.
A failure for a five-set of positive odd terms must be three terms
summing to a fourth, by cancellation and parity. In increasing order
$u<v<w<y<z$ the alternatives are
$$
u+v+w=y,\quad u+v+w=z,\quad u+v+y=z,\quad
u+w+y=z,\quad v+w+y=z.
$$
Imposing this disjunction for each of the five choices is inconsistent
with strict order and positivity, as checked by `omega` in
`Mixed.lean`, theorem `six_positive_odd`.

Only the case of five even and five odd terms remains. Order the two
classes separately. Every four even terms must fail, or we could
adjoin any odd term. On $a<b<c<d$ this gives
$$
a+b=c,\quad a+b=d,\quad a+c=d,\quad b+c=d,\quad
a+b+c=d
$$
as alternatives. The five odd terms give the previous five-way
disjunction. For two evens $a<b$ and three odds, any collision of
unequal sizes must use exactly two of those odds after cancellation.
For some such pair $p<q$ we get
$$
q-p\in\{a,b,a+b\}\quad\text{or}\quad
p+q\in\{a,b,b-a\}.
$$
Indeed, when the odd terms occur on opposite sides, a difference of the
two even terms would give equal cardinalities. When the odds occur
together, using the sum of both evens would likewise give equal
cardinalities.

This yields 106 disjunctions over 320 distinct equalities. A contradiction
needs only 82 of these disjunctions and 2,618 pairs or triples of
equalities excluded by strict ordering. In `Ten/Order*.lean`, Lean
proves the latter exclusions using `omega`. The 1,835 derived clauses
in `Ten/Deduce*.lean` and `Ten/Certificate.lean` are ordinary proof
terms. Each expresses that the complements of its literals imply
a contradiction. The final clause is empty. CaDiCaL supplied the
unit-propagation hints during discovery. Replaying the Lean proof
requires neither the solver nor its output files.

## The matching upper bounds

These two published hosts are repeated here to specify the exact inputs.

**43 terms, no separating seven-subset.** The source is the
[13 October construction](https://erdosproblemaday.com/day/789-h28-h29-equal-5).

```text
-28 -27 -25 -21 -20 -18 -16 -15 -14 -12 -11 -10 -9 -8 -7 -6 -5 -4 -3 -2 -1
  0   1   2   3   4   5   6   7   8   9  10  11 12 14 15 16 18 20 21 25 27 28
```

**59 terms, no separating eight-subset.** The source is
[backlands420's repository](https://github.com/backlands420/erdos-789-upper-bounds-k8-k10).

```text
-42 -40 -39 -36 -35 -30 -28 -25 -24 -23 -21 -20 -19 -17 -16
-14 -13 -12 -11 -10  -9  -8  -7  -6  -5  -4  -3  -2  -1   0
  1   2   3   4   5   6   7   8   9  10  11  12  13  14  15
 16  17  18  20  21  24  28  30  32  34  35  40  42  43
```

Lean checks both by include-or-skip search. For a selected prefix,
record each signed sum $d$ and the sum $c$ of its coefficients in
$\{-1,0,1\}$. If $d$ equals a remaining candidate $y$ and $c\ne1$,
the positive terms and the negative terms together with $y$ give
equal sums of different sizes. If the positive side is empty, the
other side is a zero-sum subset. Any proper zero-sum subset rules out
separation by adding a common unused term to both sides. A zero sum of
the entire selection is allowed, so for target size $k$ we leave
$c=1-k$ unpruned. Zero itself cannot occur in a separating $k$-set
when $k>1$.

The scans visit 118,501 and 1,473,537 branching nodes respectively.
Every discarded candidate and every split is checked in Lean. Since
separation is inherited by subsets, the two hosts also give the same
upper bounds at all smaller sizes.

## Replay

Run from the root of the Lean project.

To build all the proofs for this problem in small batches, run

```sh
python3 scripts/build789.py --batch 2
```

To recompile individual parts in temporary directories, run

```sh
lake env python3 notes/789/verify_789.py --target elementary
lake env python3 notes/789/verify_789.py --target six
lake env python3 notes/789/verify_789.py --target exact
```

These commands check the shorter interval $38$ through $43$, the full
interval $36$ through $43$, and both exact intervals respectively.
The final combined theorem is `Erdos789.exact_intervals` in
`ErdosNotes/P789/Exact.lean`. The individual results are
`Erdos789.exact_six` and `Erdos789.exact_seven`.
The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

The following commands are optional. The first is a separate integer
arithmetic audit. The others regenerate proof sources in new directories
for comparison. The ten-positive generator uses CaDiCaL 2.1.2. The
twelve-element generator uses NumPy. Neither is needed for Lean replay.

```sh
python3 notes/789/verify_twelve.py ErdosNotes/P789/Tree
lake env python3 notes/789/generate_ten.py regenerated-ten
python3 notes/789/generate_twelve.py regenerated-tree
python3 notes/789/generate_scans.py regenerated-scans
```
