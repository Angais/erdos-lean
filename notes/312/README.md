# Exact gaps for reciprocal subsums on a bounded interval

A partial result on [Erdős problem 312](https://www.erdosproblems.com/312), posed by [Erdős and Graham, p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=36). For a finite multiset $A$ of **positive integers**, write

$$
 M(A)=\sum_{d\in A}\frac1d,\qquad
 b(A)=\max\{M(S):S\subseteq A,\ M(S)\le1\}.
$$

Submultisets respect multiplicity. For $K>1$, let $\epsilon(K)$ be the least error such that every sufficiently large $A$ with $M(A)>K$ satisfies $b(A)>1-\epsilon(K)$.

**We determine $\epsilon(K)$ exactly for every real $1<K\le59/30$, with arbitrary denominators and multiplicities.** The minimum is attained in the definition, including the strict inequality. A second result gives a finite formula for the full function on each bounded interval of $K$. Its cost grows rapidly. The existence of a single positive exponential coefficient valid for unbounded $K$ remains open.

## Exact values

| Range of $K$ | $\epsilon(K)$ |
|---|---|
| $1<K\le7/6$ | $1/6$ |
| $7/6\le K\le6/5$ | $4/3-K$ |
| $6/5\le K\le41/30$ | $2/15$ |
| $41/30\le K\le7/5$ | $3/2-K$ |
| $7/5\le K\le47/30$ | $1/10$ |
| $47/30\le K\le8/5$ | $5/3-K$ |
| $8/5\le K\le59/30$ | $1/15$ |

Adjacent rows agree at each shared endpoint. The largest $c$ with $\epsilon(K)\le e^{-cK}$ throughout this interval is

$$
 c_*=\frac{30}{59}\log 15.
$$

In particular, any coefficient working in the original problem for all $K>1$ must satisfy $c\le c_*$.

## A finite criterion for arbitrary thresholds

Say that $t$ works at $K$ if all sufficiently large $A$ of mass greater than $K$ have $b(A)>t$. Fix an integer $D\ge1$. Let $\mathcal C_D$ consist of all multisets having only denominators $1\le d<D$, each used at most $d-1$ times. Define

$$
 F_D(K)=\min_{C\in\mathcal C_D}\bigl(b(C)+\max(0,K-M(C))\bigr).
$$

**Criterion.** For $t\le1-1/D$, the threshold $t$ works at $K$ exactly when $t\le F_D(K)$.

Suppose first that some $C$ gives a value strictly less than $t$. Choose a rational number $u=k/m$ strictly between $\max(0,K-M(C))$ and $t-b(C)$. Scale numerator and denominator together to make $k$ arbitrarily large. Adding $k$ copies of $m$ to $C$ makes the total mass greater than $K$, whereas the largest feasible subsum is at most $b(C)+u<t$. This direction holds for every $t$.

For the converse, put $f(x)=\min(t,x+t-K)$. The condition $t\le F_D(K)$ says exactly that $b(C)\ge f(M(C))$ for every $C\in\mathcal C_D$. The same weak inequality follows for all multisets. Indeed, $d$ copies of $d$ give a subsum of $1$. Otherwise remove terms $1/d$ with $d\ge D$, leaving a member of $\mathcal C_D$. Restore the removed terms one at a time. If the chosen subsum is below $t$, include the restored term, which is at most $1/D$. The sum stays at most $1$ and keeps up with $f$, whose slopes are $0$ and $1$. Once a subsum reaches $t$, keep it unchanged.

**Strictness.** This argument also has a general endpoint rule. Suppose $b(A)\ge f(M(A))$ for all $A$, where $f$ is nondecreasing, $1$-Lipschitz and everywhere at most $1-1/D$. Whenever $|A|>D^2$ and $M(A)>K$, one has $b(A)>f(K)$. If every denominator is below $D$, the pigeonhole principle gives an exact subsum of $1$. Otherwise reserve a term $0<q\le1/D$ and find a subsum $s\ge f(M(A)-q)$ of the remainder. If $s\le f(K)$, then $s+q\le1$ and $s+q>f(K)$ by monotonicity and the Lipschitz bound, since $M(A)-q>K-q$. This proves the criterion because $f(K)=t$ for the function above.

The positivity condition follows [Bloom's formulation](https://www.erdosproblems.com/312). The [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/312.lean) quantifies over natural numbers without an explicit positivity hypothesis. In Lean, $0^{-1}=0$. Arbitrarily many zeros could be added to $\{2,3,3\}$ without affecting its mass $7/6$ or its maximum $5/6$, which changes strict endpoint behavior.

## One finite formula on any bounded interval

Set $D_0=1$ and $D_{n+1}=D_n(D_n+1)$. For all $K\le n-1+1/D_n$,

$$
 \epsilon(K)=1-F_{D_n+1}(K).
$$

For the proof start with the empty multiset and, at step $i$, add $D_i$ copies of $D_i+1$. The resulting $C_n$ lies in $\mathcal C_{D_n+1}$ and $M(C_n)=n-1+1/D_n$ by telescoping. Every feasible subsum is $k/D_n$ for some integer $0\le k<D_n$. Indeed, at the next step it has the form $k/D_i+j/(D_i+1)$ with $0\le j\le D_i$. Equality to $1$ would require $k\equiv0\pmod{D_i}$, forcing $k=0$ and then $j=D_i+1$, impossible.

For the stated $K$, this construction gives $F_{D_n+1}(K)\le b(C_n)\le1-1/D_n$. Hence the criterion applies to $F_{D_n+1}(K)$ itself, and its necessary direction excludes every larger threshold. Taking $n=\lceil K+1\rceil$ suffices for arbitrary $K>1$. The formula is a finite minimum of continuous piecewise linear functions with slopes $0,1$ and rational data. Thus $\epsilon$ has slopes $0,-1$ with rational breakpoints on every bounded interval. No efficiency claim is made for this general cutoff.

## Evaluation up to $59/30$

Define

$$
 T(x)=\max\left\{
 \min(5/6,x),\
 \min(13/15,x-1/3),\
 \min(9/10,x-1/2),\
 \min(14/15,x-2/3)
 \right\}.
$$

The formal proof establishes $b(A)\ge T(M(A))$ for every positive multiset. The endpoint rule applies with $D=15$, so a size of **226** suffices for $b(A)>T(K)$ whenever $M(A)>K$.

To prove the weak bound, remove denominators at least $15$ and restore them as above. For $2\le d\le14$, let $p$ be the least divisor of $d$ greater than $1$. Replace $p$ copies of $d$ by one copy of $d/p$ whenever possible. Mass is preserved and any witness after replacement lifts by taking the whole block. The number of terms decreases. A denominator of $1$ gives an immediate witness. This leaves $5{,}765{,}760$ possible multiplicity patterns.

### The finite check

The Lean kernel verifies the following integer calculation. Give denominator $d$ the weight $w_d=\lceil420/d\rceil$. Maintain the total weight $a$, the number $e$ of terms with nonintegral $420/d$, and a bit set of attainable weights $i\le420$. Initially only weight zero is present. Adding a term replaces the bit set by its union with a copy shifted by $w_d$, discarding weights above $420$.

Each set bit has a corresponding submultiset $S$ of the processed multiset $A$ satisfying

$$
 i-e\le420M(S)\le i,\qquad
 420(M(A)-M(S))\le a-i.
$$

The second inequality uses upward rounding on the complement, so it incurs no additional error. Stop a branch once the highest bit is at least $392+e$. This already gives a subsum of at least $14/15$. At each remaining leaf check that the highest bit is at least

$$
 \max\{\min(350+e,a),\min(364+e,a-140),
        \min(378+e,a-210),\min(392+e,a-280)\}.
$$

The two inequalities imply $M(S)\ge T(M(A))$. Negative differences can be clipped at zero. The Lean proof checks the recursion, the meaning of every retained bit and the result of the calculation by kernel reduction.

### Sharpness

Take one $2$, two $3$s and $j$ copies of $5$, denoting this multiset by $C_j$. The maximum feasible numerator over $30$ is obtained by inspecting $15u+10v+6w\le30$ with $u\le1$, $v\le2$, $w\le j$.

| $j$ | $M(C_j)$ | $b(C_j)$ |
|---|---|---|
| $0$ | $7/6$ | $5/6$ |
| $1$ | $41/30$ | $13/15$ |
| $2$ | $47/30$ | $9/10$ |
| $4$ | $59/30$ | $14/15$ |

The last multiset already appears in [Erdős and Graham, p. 41](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=37) as a counterexample to a partition statement. Its first three truncations here omit four, three and two copies of $5$, respectively.

For $1\le K\le59/30$ the minimum of $b(C_j)+\max(0,K-M(C_j))$ over these four rows is $T(K)$. The rational-tail construction in the criterion defeats any larger threshold at arbitrarily large cardinality. This gives the table of exact errors.

### Sharp exponential coefficient

At $K=59/30$ the last row forces $c\le c_*$. To prove sufficiency, check the right endpoints of the four constant pieces. The first three inequalities reduce to

$$
 15^{35}\le6^{59},\qquad 15^{41}\le(15/2)^{59},\qquad
 15^{47}\le10^{59}.
$$

The fourth is equality. For any descending piece beginning at $a$ with error $g$, one has $c_*g\le1$. Therefore, for $u\ge0$ on this piece,

$$
 e^{-c_*(a+u)}\ge g e^{-c_*u}\ge g(1-c_*u)\ge g-u.
$$

## Relation to previous work

The compression of repeated unit fractions is used in [Samuel Korsky, *Approximating 1 by Sums of Unit Fractions*](https://arxiv.org/abs/2607.04157v2). Korsky obtains a stretched exponential bound for large $K$, with a further claimed improvement by [Cinna Davis](https://itsdavis.com/) in [*An improved exponent for Erdős–Graham problem 312*](https://itsdavis.com/solved-conjectures/results/erdos-312-unit-fractions/prime-spectrum/). The present result concerns exact values and the shape of the optimal error on bounded intervals. [David Balsa's finite tables](https://erdosproblemaday.com/submission/gzthce) impose simultaneous bounds on denominator and multiplicity. Here those bounds appear only inside a proved reduction. Both the conclusion and the sharpness examples allow unbounded cardinality.

## Verification

[ErdosNotes/P312.lean](../../ErdosNotes/P312.lean) contains all arguments. The main declarations are `epsilon_exact`, `sharp_coefficient`, `finiteCriterion`, `explicitProfile` and `epsilon_general` in namespace `Erdos312`. From the repository root, after fetching the [pinned dependencies](../../README.md#checking-the-proofs), run

```sh
lake build ErdosNotes.P312
lake env leanchecker -v ErdosNotes.P312
```

Lean reports only `propext`, `Classical.choice` and `Quot.sound` for these results. The optional [independent check](independent.py) uses exact integer numerators over $360360$ and Python sets. It reproduces the finite comparison without using rounded weights or bit sets. Run `python3 notes/312/independent.py` with Python 3.9 or later.

OpenAI Codex (GPT-6.3 Astra) agents developed and formalized the argument, reviewed the literature and wrote this note. No human peer review is claimed.
