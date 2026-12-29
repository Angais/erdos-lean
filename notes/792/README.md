# Five signed examples and a uniform bound for sum-free subsets

A 45-element set of nonzero integers has no sum-free subset of size 18. Together with four other explicit examples, it gives the following finite bounds for [Erdős problem 792](https://www.erdosproblems.com/792).

Let $\alpha(A)$ be the largest size of a subset of $A$ containing no solution of $x+y=z$. The two summands may coincide. Write $F^*(n)$ for the minimum of $\alpha(A)$ over all $n$-element sets of nonzero integers of either sign. Write $f(n)$ for the version allowing zero, as in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/792.lean).

**Theorem.** For every integer $n\ge 1$ with $n\ne 15$,

$$
\left\lfloor \frac{n}{3}\right\rfloor+1
\ \le\ F^*(n)=f(n+1)
\le\ \left\lfloor\frac{17n+54}{45}\right\rfloor .
$$

Replacing $54$ by $60$ gives an upper bound valid also at $n=15$. In particular, $f(t)\le\lfloor(17t+37)/45\rfloor$ for $t\ge17$. On multiples of 45, the direct construction gives the slightly better $F^*(45m)\le17m$.

Each example $A_n$ below has a largest sum-free subset of size exactly $k$. The residue class in the third column selects such a subset from $A_n$. The final column gives the resulting interval for the **universal** guarantee, which the examples leave undetermined within one unit.

| $n$ | $\alpha(A_n)=k$ | A class attaining $k$ | $F^*(n)=f(n+1)$ |
|---:|---:|:---|:---|
| 31 | 12 | $2\bmod 4$ | 11 or 12 |
| 34 | 13 | $1\bmod 3$ | 12 or 13 |
| 39 | 15 | $1\bmod 2$ | 14 or 15 |
| 42 | 16 | $1\bmod 2$ | 15 or 16 |
| 45 | 17 | $2\bmod 4$ | 16 or 17 |

Every example is also **saturated**. Adjoining any nonzero integer $x\notin A_n$ gives $\alpha(A_n\cup\{x\})=k+1$.

## The sets

```text
A31 = {-22, -20, -16, -14, -11, -10, -8, -7, -6, -5, -4, -3, -2,
         1,   2,   4,   6,   8,   9, 10, 12, 14, 15, 16, 17, 18,
        20,  28,  30,  32,  34}

A34 = {-20, -16, -12, -10, -8, -6, -4, -2, 1, 2, 3, 4, 5, 6, 7,
         8,   9,  10,  11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22,
        24,  28,  30,  34, 40}

A42 = {-25, -21, -20, -18, -16, -14, -12, -10, -9, -8, -6, -5, -4, -3,
         1,   2,   3,   4,   5,   6,   7,   8,  9, 10, 11, 12, 13, 15,
        16,  17,  18,  20,  21,  22,  24,  26, 27, 30, 32, 36, 40, 42}

A39 = A42 minus {-21, 26, 42}

A45 = {-30, -26, -24, -22, -20, -16, -15, -14, -13, -12, -11, -10,
        -8,  -6,  -5,  -4,  -3,  -2,  -1,   2,   4,   6,   8,  10,
        11,  12,  14,  16,  17,  18,  19,  20,  22,  24,  25,  28,
        30,  32,  34,  36,  38,  40,  48,  50,  60}
```

## Proof of the finite statements

The residue classes in the table are sum-free because doubling the indicated residue gives a different residue. It remains to rule out size $k+1$.

Process the elements in a fixed order. Suppose $S$ has already been selected and $x$ is the next available element. One branch skips $x$. The other takes $x$ and discards every remaining $y$ satisfying any of

$$
y=2x,\qquad 2y=x,\qquad
y=x+s,\qquad y=x-s,\qquad y=s-x
\quad(s\in S).
$$

Each discard gives a Schur triple in $S\cup\{x,y\}$. Every sum-free completion containing $x$ therefore survives this step. Stop a branch when the selected and available elements together number at most $k$. This covers all possible $(k+1)$-subsets, and the computation succeeds at all five bounds. The [Lean proof](../../ErdosNotes/P792.lean) verifies this argument by induction in `run_sound`, then checks the closed computations by kernel reduction.

For saturation, a sum-free set $S$ fails to extend to a new nonzero integer $x$ precisely when

$$
x\in D(S)=(S+S)\cup(S-S)\cup\{z\in\mathbb Z:2z\in S\}.
$$

These are all possible positions of the new element in a forbidden triple. For each host, the four maximum subsets $S_1,\dots,S_4$ listed in `EXTENSIONS` in [check.py](check.py) satisfy

$$
\bigcap_{i=1}^{4} D(S_i)\subseteq A_n\cup\{0\}.
$$

Thus every eligible $x$ extends some $S_i$. Removing $x$ from any sum-free subset of the enlarged set proves the reverse inequality. The Lean proof checks the first obstruction set and tests its remaining outside points against the other three choices.

## Saturated sets at all multiples of 45

The repeated construction can preserve saturation. In particular,

$$
H_m=\bigcup_{j=0}^{m-1}241^j A_{45}
$$

has $45m$ elements, $\alpha(H_m)=17m$, and $\alpha(H_m\cup\{x\})=17m+1$ for every nonzero $x\notin H_m$. The same statement with the appropriate sums of sizes and maxima holds if one chooses any of the five examples separately at each level.

To prove this, take a low block $A$ from the table and any saturated block $B$ of nonzero integers. Put $C=A\cup241B$. Each $|a|\le60$ for $a\in A$. No Schur triple in $C$ can involve both parts. A single high term is too large to equal a signed sum of two low terms, and a single low term cannot be divisible by 241. Thus $\alpha(C)=\alpha(A)+\alpha(B)$.

There are three cases for a new nonzero integer $x$ outside $C$.

1. If $|x|\le120$, use saturation in $A$. The separation argument still works since $2\cdot120<241$.
2. If $241\mid x$, use saturation in $B$ at $x/241$.
3. Otherwise $|x|>120$ and $241\nmid x$. Neither $x$ nor $2x$ is divisible by 241. A new forbidden triple would have to involve both blocks, so $x\equiv\pm a\pmod{241}$ for a selected $a\in A$. Let $r$ be the representative of $x$ modulo 241 in $[-120,120]$. Each low block has two maximum sum-free subsets with disjoint sets of absolute values, listed in `PAIRS` in [check.py](check.py). Choose one avoiding $r$ and $-r$, and take any maximum subset of $B$ at the high level. This excludes every mixed obstruction.

This proves saturation of $C$. Starting at the highest level and adding low blocks proves the claim. See [the second Lean file](../../ErdosNotes/P792Powers.lean), especially `DigitHost.combine_saturated`, `DigitHost.combine_cardinality` and `powers45`.

## A uniform construction

A block of size $d$ and cost $e$ is a set of $d$ nonzero integers with $\alpha\le e$. To combine blocks $A$ and $B$, take $A\cup MB$ for a positive integer $M$ larger than every absolute value in $A$. The parts are disjoint, and the intersection of a sum-free set with each part is sum-free. Dividing the second intersection by $M$ gives a sum-free subset of $B$. Accordingly, sizes and upper bounds add. Deleting elements from the union preserves the upper bound. Repeating any row of the first table gives $F^*(nm)\le km$.

In addition to the five rows above, use blocks of sizes and costs
$(2,1),(7,3),(10,4),(23,9),(26,10)$. All five smaller sets appear in [check.py](check.py) and are verified afresh in Lean. The size-2 block is $\{1,2\}$. The 7- and 10-element examples are credited to Klarner and to Malouf and Füredi, respectively, in [Eberhard, Green and Manners, p. 622](https://annals.math.princeton.edu/wp-content/uploads/annals-v180-n2-p05-p.pdf#page=2). The 23- and 26-element examples are due to [Nicolas Fernando Martini](https://github.com/rolottr/erdos-792-exact-f23-f26).

For a target $1\le r\le60$, take the indicated blocks and trim the result to $r$ elements. Each entry gives the block sizes. The columns on the left and right are separate lists.

| $r$ | Blocks | Cost | $r$ | Blocks | Cost |
|---:|:---|---:|---:|:---|---:|
| 1–2 | 2 | 1 | 32–34 | 34 | 13 |
| 3–4 | 2 + 2 | 2 | 35–36 | 34 + 2 | 14 |
| 5–7 | 7 | 3 | 37–39 | 39 | 15 |
| 8–10 | 10 | 4 | 40–42 | 42 | 16 |
| 11–12 | 10 + 2 | 5 | 43–45 | 45 | 17 |
| 13–14 | 10 + 2 + 2 | 6 | 46–47 | 45 + 2 | 18 |
| 15–17 | 10 + 7 | 7 | 48–49 | 45 + 2 + 2 | 19 |
| 18–20 | 10 + 10 | 8 | 50–52 | 45 + 7 | 20 |
| 21–23 | 23 | 9 | 53–55 | 45 + 10 | 21 |
| 24–26 | 26 | 10 | 56–57 | 45 + 10 + 2 | 22 |
| 27–28 | 26 + 2 | 11 | 58–60 | 34 + 26 | 23 |
| 29–31 | 31 | 12 | | | |

All costs are at most $\lfloor(17r+54)/45\rfloor$ except at $r=15$, where the cost is 7. Every $n\ge16$ is $45m+r$ with $16\le r\le60$ and $m\ge0$. Add $m$ copies of the 45-block. This raises the cost by $17m$, exactly the increase in the formula.

## Normalization and lower bound

No sum-free set contains zero, since $0+0=0$. Adjoining zero to any nonzero host preserves its largest sum-free subset size. Conversely, every $(n+1)$-element set of integers contains at least $n$ nonzero elements. These two observations give $f(n+1)=F^*(n)$.

For the elementary lower bound, take any $n\ge1$ nonzero integers and let $P$ be the product of their absolute values. Modulo $3P-1$, each integer $a$ in the set has inverse $3(P/a)$. The residues from $P$ through $2P-1$ are sum-free. A common uniformly random multiplier sends an average of $nP/(3P-1)>n/3$ members into these residues. Some multiplier therefore selects a sum-free subset of size at least $\lfloor n/3\rfloor+1$.

## How we found the examples

For magnitude $j$ choose a multiplicity $m_j\in\{0,1,2\}$, reserving both signs when $m_j=2$. For any real number $t$, those elements $a$ with fractional part $\{ta\}$ in $(1/3,2/3)$ form a sum-free subset. The arc is invariant under negation. Necessary inequalities for any prospective $(n,k)$ block are therefore

$$
\sum_j m_j=n,\qquad
\sum_{j:\ \{tj\}\in(1/3,2/3)}m_j\le k
\quad(0\le t\le1/2).
$$

Symmetry and periodicity cover all real $t$. One midpoint between successive breakpoints $a/(3j)$ with $3\nmid a$ suffices, using 0 and $1/2$ as interval endpoints. At a breakpoint the open arc can only lose terms relative to the adjacent one-sided limits.

A mixed-integer search with SciPy and HiGHS favored small magnitudes under these inequalities. A sum-free set of positive magnitudes also gives a valid inequality on the total multiplicity, since any signed Schur triple of nonzero terms forces one absolute value to be the sum of the other two. We tried signs on the remaining singletons, branching on changes that break an oversized sum-free subset. The 39-element example arose by deleting three points that together hit every 16-element sum-free subset of $A_{42}$. The proofs use only the displayed sets, independently of the optimizer or its stopping conditions.

## Verification and scope

Run the following commands at the repository root. Both Python programs require only Python 3.10 or later and its standard library.

```sh
lake build ErdosNotes.P792Powers
python3 notes/792/check.py
python3 notes/792/enumerate.py
```

The Lean namespace is `Erdos792`. For each size `N`, see `upperN`, `attainN`, `saturationN`, `extension_upperN`, `resultN` and `blocksN`. The general theorems are `f_normalize`, `fStar_lower`, `uniform_except`, `uniform_all` and `uniform_zero`.

[check.py](check.py) verifies the upper bounds by recursive deletion, the four-subset saturation certificates and the block arithmetic. [enumerate.py](enumerate.py) independently represents Schur triples as forbidden sets, then counts all subsets by size using bit sets for a short suffix. The following counts are reproducibility checks from Python. They are separate from the Lean theorems.

| Host | Sum-free subsets including the empty set | Maximum subsets |
|:---|---:|---:|
| $A_{31}$ | 509,467 | 129 |
| $A_{34}$ | 1,283,266 | 111 |
| $A_{39}$ | 7,990,902 | 158 |
| $A_{42}$ | 20,663,502 | 187 |
| $A_{45}$ | 62,077,884 | 255 |

The ratio $17/45$ is smaller than the $10/26$ of [Martini's 26-element block](https://erdosproblemaday.com/submission/sfuhwg) by $4/585$. These results concern explicit small signed sets. [Eberhard, Green and Manners](https://arxiv.org/abs/1301.4579) proved the stronger asymptotic upper bound $n/3+o(n)$. [Han and Zhong's December 2026 preprint](https://arxiv.org/abs/2612.43673) addresses power bounds for sufficiently large positive hosts. Our examples leave the order of the excess over $n/3$ open.

## Acknowledgment

OpenAI Codex agents developed the argument, formalized the proofs and checked the results for Angaisb\_. The submitter identified the model as GPT-6.3 Astra. No human peer review is claimed.
