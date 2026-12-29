# Short Egyptian fractions and the height they require

In [Erdős problem 295](https://www.erdosproblems.com/295), $k(N)$ is the least number of distinct integers at least $N$ whose reciprocals sum to one. The height of an expansion is its largest denominator. Define the first harmonic crossing by

$$
h(N)=\min\left\{t:\sum_{j=0}^{t-1}\frac{1}{N+j}\ge 1\right\}.
$$

The first $t$ available integers maximize the reciprocal sum among all choices of $t$ denominators, so $h(N)\le k(N)$.

## Finite results

**At cutoff 1000, 1777 terms suffice. Every expansion of this length or shorter has a denominator above 100 trillion.** At cutoffs 100 and 300 the corresponding thresholds for lists of at most 180 and 538 terms are 60 million and 5 billion. With unrestricted height we obtain $173\le k(100)\le180$.

| $N$ | $h(N)$ | Terms in our list | Excess over $h(N)$ | Terms in Brady's list | Our largest denominator in bits |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 100 | 171 | 180 | 9 | 191 | 311 |
| 300 | 515 | 538 | 23 | 556 | 966 |
| 1000 | 1718 | 1777 | 59 | 1783 | 3477 |

The [78 lists](bounds.json) give two further inequalities.

* For every integer $32\le N\le100$, we have $k(N)\le\min\{h(N)+9,\ 2N-5\}$.
* For $N=100,125,150,175,200,225,250,275,300,1000$, we have $5k(N)\le9N$.

The [height bounds](height.md) give lower bounds on the number of terms when all denominators lie in $[N,H]$.

| $N$ | Lower bound at $H=N^2$ | At $H=N^3$ | Further cap $H$ | Lower bound at that cap |
| ---: | ---: | ---: | ---: | ---: |
| 100 | 185 | 183 | 60,000,000 | 181 |
| 300 | 552 | 545 | 5,000,000,000 | 539 |
| 1000 | 1823 | 1802 | 100,000,000,000,000 | 1780 |

In particular the square cap costs at least 5, 14 and 46 additional terms, respectively, compared with our unrestricted lists. Any optimal list satisfies the stated height thresholds since its length is at most that of the corresponding explicit example.

These are finite bounds. Optimality of the lists and the question whether $k(N)-(e-1)N\to+\infty$ remain open here.

## Proof of the upper bounds

For each row, let $d_1,\ldots,d_m$ be the listed integers and $D$ their least common multiple. The certificate consists of the inequalities $N\le d_1<\cdots<d_m$, divisibilities $d_i\mid D$, and the integer identity

$$
\sum_{i=1}^{m}D/d_i=D.
$$

Division by $D>0$ proves the assertion. Every list starts at $N$. For example, at $N=32$ use all integers from 32 to 66 inclusive and the following 24 further denominators.

```text
68 69 70 72 74 75 76 77 78 80 82 84 85 86
92 93 95 98 102 111 118
3607369740 4321215901138752 1729478827740696228
```

Here $D=1182266884102822267511361600$. This gives $k(32)\le59=h(32)+4$.

[The Lean proof](../../ErdosNotes/P295.lean) proves `expansion_of_witness` for any positive common multiple. It checks each list and integer identity by kernel reduction and converts the result to an increasing function on `Fin m` with a sum in $\mathbb R$. Taking the infimum of possible lengths gives the individual bounds. To check a crossing $t$, use $W=10^9$. The sum of $\lfloor W/d\rfloor+1$ on the first $t-1$ denominators is less than $W$, while the sum of $\lfloor W/d\rfloor$ on the first $t$ is at least $W$. This certifies both sides of the crossing. The theorem `span_32_100` treats every cutoff in the interval. The sampled bound is `multiples_25`.

## An unrestricted lower bound at 100

[Jacob Branch's finite exclusion](https://github.com/oakplank/mathematics/blob/0fa3675bbfed2e9a782a3db31e9aafd4e8479165/erdos/295/harmonic-crossing/saturation-range.md) gives $k(100)\ge172$. His [analysis at cutoff 22](https://github.com/oakplank/mathematics/blob/main/erdos/295/README.md) already uses the largest sum below one to control the remaining denominators. At cutoff 100 we combine an exact maximum with the height obstruction to obtain $k(100)\ge173$.

Among reciprocal sums strictly below one using at most 171 distinct denominators at least 100, the largest is

$$
S_*=\sum_{\substack{100\le d\le272\\ d\ne264,\ d\ne271}}\frac1d.
$$

Here is a hand proof independent of the [Lean proof](../../ErdosNotes/P295Height.lean). Write $A=\sum_{d=100}^{270}1/d$. Since $S_*$ replaces 264 by 272 in the consecutive list, $A-S_*=8/(264\cdot272)$. For the numerical comparisons it suffices to use

$$
\frac{110814}{10^9}<A-1<\frac{110815}{10^9}.
$$

For instance, summing $\lfloor10^{14}/d\rfloor$ from 100 to 270 gives $10^{14}+11081499447$, with total rounding error below 171.

Lists of at most 170 terms have sum at most $A-1/270<S_*$. For 171 terms in increasing order write $d_i=99+i+x_i$, with $0\le x_1\le\cdots\le x_{171}$. If $\sum x_i\ge9$, choose nonnegative integers $y_i\le x_i$ summing to nine. The loss from $A$ is at least

$$
\sum_i\frac{y_i}{(99+i)(99+i+y_i)}\ \ge\ \frac{9}{270\cdot279}>A-S_*.
$$

If $\sum x_i\le7$, only the last seven positions can change. The loss is at most $7/(264\cdot265)<A-1$, so the sum still exceeds one. It remains to examine $\sum x_i=8$.

* Eight positive offsets must all be one. The loss is $1/263-1/271>A-S_*$.
* Seven positive offsets must be $(1,1,1,1,1,1,2)$, giving exactly $S_*$.
* With at most six positive offsets, the last six give the smallest reciprocal sum when balanced as $(1,1,1,1,2,2)$. Indeed, if the largest and smallest offsets in these six differ by at least two, add one to the last smallest offset and subtract one from the first largest offset. This preserves order, decreases the reciprocal sum by strict convexity of $1/x$, and decreases the sum of squared offsets. The balanced list therefore gives the greatest loss, which is $1/265+1/270-1/271-1/272<A-1$. The sum still exceeds one.

The function `check_100_gap` in [check.py](check.py) also checks the maximum by enumerating the 67 integer partitions of totals from zero through eight.

Since $S_*+1/1700000<1$, this gives a useful gap. If an expansion of one had at most 172 terms, the height bound at 60 million would force a denominator $d>60000000$. Removing $d$ leaves at most 171 terms with sum $1-1/d>S_*$, a contradiction. The Lean declarations `maximum_below_one_100` and `length_100` establish the maximum and the unrestricted lower bound.

## How to reconstruct the 1000 row

The following construction uses a second, smaller [recipe](recipe.json). It determines the full list independently of [the table](bounds.json). The initial block and the corrections were found by search. Verification needs only integer arithmetic.

**Initial block.** Set $L=\operatorname{lcm}(1,\ldots,2377)$. Retain each divisor of $L$ from 1000 through 2795 except the 20 integers in `omit`. This gives 1721 terms. Their reciprocal sum is just below one, with a deficit between $2^{-53}$ and $2^{-52}$. In the search we began with the 1721 smallest eligible divisors and exchanged some near the upper end for larger ones. Splitting the possible changes into two groups and matching opposite changes in cardinality made it possible to target a small positive deficit at fixed length.

**Fine adjustments.** The 22 pairs $(x_i,y_i)$ in `pairs` satisfy $0<y_i-x_i\le2$. Put

$$
G=\operatorname{lcm}\left(L,\ 2^{38}\prod_i x_i y_i\right),
\qquad R=G-\sum_{d\text{ in the initial block}}G/d.
$$

Each of the 54 entries in `steps` supplies two integers $(j,z)$. With $X=\prod_{i\le j}x_i$ and $Y=\prod_{i\le j}y_i$, indices starting at one, we require $zXY\mid G$. Consequently **every** $z\prod_{i\le j}t_i$ with $t_i\in\{x_i,y_i\}$ divides $G$. No coprimality assumption is needed. A single exchange adjusts a product by a small, known ratio. Several pairs in succession permit much finer adjustments.

1. If $R^2>G$, begin with $d=zY$. Visit the first $j$ pairs in order and replace the factor $y_i$ by $x_i$ whenever the resulting $d$ still satisfies $dR\ge G$.
2. Otherwise begin with $v=zX$. Visit the pairs in order and replace $x_i$ by $y_i$ whenever the resulting $v$ still satisfies $v\le R$. Set $d=G/v$.
3. Append $d$ and subtract $G/d$ from $R$. Check that the denominator increased and the residual stayed positive.

Both branches seek a small positive remainder after adding one unit fraction. The first works on the smaller denominator side of $d\cdot(G/d)=G$ and the second on the smaller numerator side. Approximate logarithms helped to select the starting divisors $z$. The recipe bypasses that search.

**Last two terms.** Reduce $R/G$ to $a/b$. The two integers in `finish` are

```text
u = 18523128313764813592228665113781101
v = 41007573771593361378896450
```

They satisfy $u>v>0$, $u\mid b$, $v\mid b$ and $u+v=a$. Thus

$$
\frac{1}{b/u}+\frac{1}{b/v}=\frac{u+v}{b}=\frac ab.
$$

We found the pair by building two sorted lists of products from disjoint groups of divisors, multiplying a product from each list by a small additional factor and testing whether the positive difference from $a$ also divides $b$. The final identity depends only on the two displayed integers and the previous steps.

This gives $1721+54+2=1777$ denominators, all dividing the same 3565-bit integer $G$. [The independent checker](check.py) reconstructs the list in this way, compares it with the stored row, and checks strict ordering and the full sum.

## Comparison with previous work

* Alexander Brady's [December 2026 construction](https://sciscape.io/p/8d3fe4e85a84fc44b93d810551f216b68fbebab97d338ac37bcaea3defdc98fd) gives the comparison lengths in the first table. His [published table](https://github.com/alexander-brady/sci-archive/blob/main/sci/publications/8d/8d3fe4e85a84fc44b93d810551f216b68fbebab97d338ac37bcaea3defdc98fd/README.md) reports maximum denominator sizes of 626, 2064 and 6233 bits. Our lists save 11, 18 and 6 terms and also reduce these sizes. Brady and [Claire Wang](https://sciscape.io/p/3efbf42277f54efbf1cba34aba5ebb88bed58ffa1eef29b9614e93f417493cba) already used a consecutive initial block and a tail on a common denominator. Our construction allows exchanges in the initial block and uses the close pairs above to adjust tail divisors.
* The [Erdős Problem a Day review of Iban Ameztoy](https://erdosproblemaday.com/submission/8h7a5x) reports lists with at most $2N-3$ terms for $23\le N\le60$, totaling 2973 terms. The rows from 23 through 31 use at most $\sum_{N=23}^{31}(2N-3)=459$, leaving at least 2514 terms for 32 through 60. Our corresponding rows use 2452 terms, saving at least 62 in aggregate. The review does not give the individual lengths. We compare the published uniform bounds and totals.
* [Samuil Petkov](https://sciscape.io/p/9561d3c0a1474a65868f4989a218daa4fdaf79e8f9497849b7962d6554ade42f) reports $k(31)=57$ in the [sciscape finite-cutoff project](https://sciscape.io/p/46a076b59a75e7ec1a19049586c362cff17eaf31553450b5bac9a20d3aa37d41). Our range starts at 32. [OEIS A192881](https://oeis.org/A192881) fixes the first denominator equal to the cutoff. Our examples also give upper bounds under that convention.
* [Erdős and Straus](https://doi.org/10.2307/2317539) proved the classical asymptotic bounds. [Jacob Branch's work](https://erdosproblemaday.com/submission/6pv6gh) obtains an $O(\log N)$ upper bound for the excess using the [short Egyptian fractions theorem](https://github.com/openai/math/tree/main/preprints/Short-Egyptian-fractions-September-25-2026), also presented by [Bloom and van Doorn](https://arxiv.org/abs/2611.33241). [Juan Soriano](https://github.com/juankysoriano/erdos-295-crossing) discusses the first crossing and a lower bound of $h(N)+2$ for sufficiently large cutoffs. The [Plasma survey](https://erdosproblems.ai/wiki/problems/unit_fractions/E0295) gives background on the historical formulation. We use the definition of $k$ from [Google DeepMind's Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/295.lean).

The comparisons refer to those sources. We make no claim of an exhaustive priority search.

## Reproduction

The [combined statement](../../ErdosNotes/P295Bounds.lean) proves `Erdos295.bounds_100` and `Erdos295.optimal_1000`. It also checks that the defining infimum is attained, using the explicit expansions as nonemptiness witnesses.

From the repository root, with the pinned Lean and Mathlib versions and Python 3.9 or later, run

```sh
python3 -I -B notes/295/check.py --all
python3 -I -B notes/295/generate.py
python3 -I -B notes/295/check_height.py
lake build ErdosNotes.P295Bounds
```

The first command checks the 78 rows by clearing denominators and by exact rational addition. It also checks the maximum at 100, the harmonic crossings, the upper-bound comparisons, the construction recipe and 390 deliberately corrupted rows. The second compares the generated section of the Lean proof with the data. The third checks the arithmetic in the height certificates. The Python programs use only the standard library. The Lean proofs are self-contained and use no Python oracle or external solver. [The height proof](../../ErdosNotes/P295Height.lean) treats the capped lower bounds separately.

## Acknowledgment

OpenAI Codex agents developed the argument, formalized the proofs and checked the results for Angaisb\_. The submitter identified the model as GPT-6.3 Astra. No human peer review is claimed.
