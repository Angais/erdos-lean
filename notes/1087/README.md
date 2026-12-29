# Four points with a repeated distance in nine dimensions

**Angaisb_ · 29 December 2026 · A higher-dimensional variant of Erdős #1087**

For an $n$-point set in $\mathbb R^9$, call a four-element subset *degenerate* if two of its six distances coincide. The pairs can share an endpoint. Let $F_9(n)$ be the greatest possible number of degenerate subsets. Put

$$
p=\frac{1}{1+\sqrt{192}},\qquad m=3p^2-2p^3.
$$

**Theorem.** The limiting maximum proportion is

$$
\lim_{n\to\infty}\frac{F_9(n)}{\binom n4}
=1-m=0.98701761848\ldots
$$

The [original question](https://www.erdosproblems.com/1087) is planar. This result concerns dimension nine and does not settle the planar problem. [Daniel Seijo’s note](https://github.com/palmentropyc/erdos-1087/blob/4fd74d1158f26c33358011b74314500d535f60d7/PROOF.md) gave the bounds $1-m\le c_9\le 1-8/9^3$ for the limiting proportion. [Section 8](https://github.com/palmentropyc/erdos-1087/blob/4fd74d1158f26c33358011b74314500d535f60d7/PROOF.md#8-limits) suggested the sharp graph bound below on numerical evidence from a five-position semidefinite program. See also [the review of that submission](https://erdosproblemaday.com/submission/ofhqn0).

We give an exact certificate for that graph bound, prove the equality cases and a stability estimate, and carry the argument through to the geometric limit in Lean. The reduction to orthogonality and the construction follow Seijo. The formal proof does not assume his results as axioms.

## 1. Four independent samples from a graph

Let $G$ be a finite simple graph containing no $K_5$. Draw four vertices independently from a probability distribution $w$. Repetitions are allowed. Count the edges on the six pairs of **positions**, with equal vertices contributing a nonedge. Write $s$ for the probability of at most one edge.

**Graph theorem.** We have $s\ge 1/64$. Equality holds precisely when the positive-weight vertices form a complete four-partite graph with weight $1/4$ in each class.

### The certificate

Take five independent samples $a,b,c,d,e$ and write $ab$ for the indicator of adjacency between $a$ and $b$. Use two kinds of scores.

* At a fixed root $a$, set $i_a(b,c)=2(ab+ac)+bc$. The first score is $P[i_a(b,c),i_a(d,e)]$.
* At ordered roots $a,b,c$, set $h=ab+2ac+4bc$ and $j(x)=ax+2bx+4cx$. The second score is $T_h[j(d),j(e)]$.

The [integer matrices](certificate.json) are a symmetric $6\times 6$ matrix $P$ and four symmetric $8\times 8$ matrices $T_0,T_3,T_4,T_7$. Set $T_h=0$ for every other index. Write $S$ for the sum of the two scores and $D=16\,000\,000$. Write $I$ for the indicator of at most one edge on the first four positions.

Two finite facts establish the theorem.

1. All five matrices are positive semidefinite.
2. On each labelled graph on five positions other than $K_5$, the average over the 120 orderings satisfies
   $$\operatorname{avg}\big[D(64I-1)-64S\big]\ge 0.$$

For the first fact, [Certificate.lean](../../ErdosNotes/P1087/Certificate.lean) gives each matrix, after multiplication by a positive integer, as a sum of positive integer multiples of outer products of integer vectors. The second fact amounts to checking $2^{10}-1=1,023$ graphs. [FiniteTable.lean](../../ErdosNotes/P1087/FiniteTable.lean) performs the check in the Lean kernel. A repeated vertex cannot create a $K_5$ on the five positions, so the calculation also covers all collisions.

Conditional on $a$, the two indices in the first score are independent and identically distributed. Its conditional expectation is $v^\top P v$, where $v$ is their distribution. This is nonnegative. Conditioning on $a,b,c$ proves nonnegativity in expectation for the second score as well. Since permuting independent samples preserves their joint law, the second fact gives $D(s-1/64)\ge\mathbb E S\ge0$.

### Stability and equality

Define $d(a)$ to be the mass of the neighbors of $a$. Let $q(a)$ be the probability that independent samples $b,c$ are adjacent with neither adjacent to $a$. A further certificate proves

$$
P-10zz^\top-10uu^\top\succeq 0,\qquad
z=(-3,-3,-1,-1,1,1)^\top,\quad u=(0,1,0,0,0,0)^\top.
$$

The conditional means of $z_{i_a(b,c)}$ and $u_{i_a(b,c)}$ are $4d(a)-3$ and $q(a)$. Consequently

$$
\sum_a w(a)\left((4d(a)-3)^2+q(a)^2\right)
\le 1\,600\,000\left(s-\frac1{64}\right).
$$

Equality in the graph bound forces $d(a)=3/4$ and $q(a)=0$ on the support. Thus any two nonneighbors of $a$ in the support are themselves nonadjacent. Nonadjacency is now an equivalence relation there. Each class has mass $1/4$, so there are four classes. Conversely, in this configuration at most one edge occurs exactly when all four positions belong to a single class. The probability is $4(1/4)^4=1/64$.

## 2. A weighted family of lines and planes

Use Seijo’s reduction. For each label $i$, take a line or plane $U_i$ through the origin in $\mathbb R^9$. Place an arrow $i\to j$ if $U_i$ is orthogonal to $U_j$ and $U_j$ is a plane. Call four sampled positions *clean* if no position points to two others and there is no perfect matching with both arrows present on each matched pair.

Let the lines carry mass $x$ and the planes carry mass $y=1-x$. At least three lines always give a clean tuple. The orthogonality graph of the planes has no $K_5$, since five mutually orthogonal planes would require ten dimensions. Four planes with at most one orthogonal pair also give a clean tuple. Hence the clean probability is at least

$$
g(x)=x^4+4x^3(1-x)+\frac{(1-x)^4}{64}.
$$

Its minimum is $g(p)=m$. Indeed $g'(x)=4(1-x)(3x^2-(1-x)^2/64)$ changes from negative to positive at $p$. [LinesPlanes.lean](../../ErdosNotes/P1087/LinesPlanes.lean) proves the minimum directly by factoring the difference.

## 3. From arbitrary point sets to those subspaces

Call an ordered quadruple *rainbow* if its six distances are all distinct. Write $\rho(X)$ for the probability of a rainbow quadruple under independent uniform sampling from $X$.

Suppose that $\rho(X)<m-2\delta$ for some fixed $\delta>0$ and arbitrarily large sets $X$. Choose a positive integer $r$ with $6/r<\delta$. Sample $r$ labels independently from $X$. The expected value of $\rho$ on that labelled sample is at most $\rho(X)$. Four distinct indices give the original joint distribution, and a repeated index cannot contribute a rainbow quadruple.

It follows that a fraction at least $\delta$ of the samples have rainbow probability below $m-\delta$. Indeed the indicator of being below this threshold dominates the threshold minus the sample’s rainbow probability. Record every equality between distances of pairs of labels. This gives at most $2^{r^4}$ different patterns. One pattern therefore occurs on a positive fraction of all samples with the low rainbow probability, uniformly in $|X|$.

For large enough $|X|$ the [dense product lemma](../../ErdosNotes/P1087/Dense.lean) provides three distinct choices for every label such that every simultaneous choice belongs to this family. The lemma follows by induction. Keep rows whose last-coordinate fibers are dense and pick three distinct last-coordinate values successively by averaging, retaining a positive fraction of the rows at each step. Induct on the remaining coordinates.

For label $i$ let $U_i$ be the span of differences between its three choices. This is a line or a plane. Two observations explain why clean tuples of distinct labels have six different distances.

* If the distances from $i$ to $j$ and $k$ agree for every choice, then the three points for $j$ are on a sphere about any fixed choice for $i$. They cannot be collinear. Subtracting squared-distance equations for two choices at $i$ forces all differences at $j$ to be orthogonal to all differences at $i$. The same holds for $k$. This gives two arrows from $i$.
* If the two equal distances involve four different labels, each distance is constant when either of its endpoints varies. The same argument gives a plane at each endpoint and both arrows within each pair.

These are precisely the two exclusions in the clean event. Now sample four labels independently from the $r$ positions. The chance of a collision is at most $6/r$. The rainbow probability for a fixed representative sample is at least $m-6/r>m-\delta$, a contradiction. Thus $\rho(X)\ge m-o(1)$ uniformly.

## 4. Attainment and normalization

Use four unit circles centered at the origin in mutually orthogonal coordinate planes, together with the remaining coordinate axis. Put $\lfloor (1-p)n/4\rfloor$ points on each circle and the rest on the positive half-axis. A point on the axis has equal distances to all circle points. Points on different circles are at distance $\sqrt2$.

A rainbow sample must therefore have at least three positions on the axis or all four on one circle. Counting those events gives $\rho(X)\le g(p)+o(1)=m+o(1)$. [Lenz.lean](../../ErdosNotes/P1087/Lenz.lean) supplies explicit injective coordinates and handles the rounding.

If $D(X)$ counts degenerate unordered four-sets, then $n^4\rho(X)=24(\binom n4-D(X))$. The difference between $D(X)/\binom n4$ and $1-\rho(X)$ is at most $6/n$ for $n\ge4$. Combining the bounds proves the claimed limit.

## Verification

Run the following commands at the repository root using the pinned Lean and Mathlib versions.

```sh
lake build ErdosNotes.P1087
python3 -I -S notes/1087/check.py
python3 -I -S notes/1087/replay.py
```

[Limit.lean](../../ErdosNotes/P1087/Limit.lean) defines the extremal count over injective maps into Euclidean nine-space, proves that a maximum is attained, and proves the limit. The main declarations are `D9.limit_F9`, `D9.attains_F9` and `D9.le_F9`. The graph results are `D9.weighted_cliqueFree`, `D9.stability` and `D9.equality_iff`. Their reported dependencies are the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

The two Python checks need only the standard library. The first uses rational Schur complements and all 120 orderings. The second reads the Lean matrix entries, compares them with the JSON file, checks 1,146 principal minors including the stability residual and sums the scores by root type. Both report 311 tight labelled graphs and smallest positive average slack $13187/60000000$ after scaling to $I-1/64-S/D$.

**Research and verification.** OpenAI Codex agents using GPT-6.3 Astra developed the argument, searched for the matrices with semidefinite programming, converted the result to exact integers, formalized the proof, and carried out independent checks. The floating-point search is unnecessary for verification. No human mathematical review is claimed.
