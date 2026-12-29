# Bounding the search before generating the two families

**Addendum to [Triangle thresholds from cores with two fewer colors](README.md)** · Angaisb_ · 29 December 2026

The [paper](paper.pdf) derives an integer description for every order. This addendum gives a way to build it with limits on the two families **before** testing pairs of families. The bounds apply to the whole sequence, including the orders at which the two sides can still be unbalanced. The reference algorithms can still take enormous time.

The final [Lean statement](../../Erdos1011/Compact.lean) is

```lean
theorem compact_threshold (r n : ℕ) :
    IsLeast (thresholds r n) ((compact r).read n)
```

All proofs use the same threshold definition as the main paper. No graph table, nonstandard axiom or assumption about the numerical value of an unknown coefficient enters the proof.

## 1. Bounds

Take $r\ge4$, $k=r-2$. Write $h$ for the least order supporting a triangle-free graph of chromatic number at least $k$, and put $d=h+1$. The prefix below $N=6d^2-7d+12$ uses the earlier relative and linear bounds. For $n\ge N$ only orders $s=h,d$ need be considered.

Put

$$
P_s=\sum_{i=0}^{r-1}\binom{2s}{i},\quad K_s=s^2+s+P_s,\quad L=2h(h-1),
$$

$$
J=\binom hk,\quad B=(J+1)(h+J),\quad A=K_h+B.
$$

Before listing any families, discard each core that has a proper $k$-coloring without a rainbow independent $k$-set. Here a rainbow set has one vertex of each color. For each surviving core, the following limits on **each** family suffice simultaneously for every $n\ge N$.

| Core order | Maximum number of distinct labels per side |
| --- | ---: |
| $h$ | $\min(2^h,2A)$ |
| $d$ | $\min(2^d,K_d+L)$ |

Keep the joint minimal transversal condition from the paper. Two one-sided tests alone are insufficient. Apply the row formula with the imbalance term. The resulting maximum is exactly the same as in the unrestricted two-order table. See [Screen.lean](../../Erdos1011/Screen.lean), [Pruned.lean](../../Erdos1011/Pruned.lean) and [UpperPool.lean](../../Erdos1011/UpperPool.lean).

Let $g$ be the smaller surviving order in the table of **valid rows**, and $C$ the largest correction at that order. The following limits apply to the array of first orders in the integer description.

| $g$ | Array length at most | Every first order is at most |
| --- | ---: | ---: |
| $h$ | $L+d^2+1+\min(2^h,P_h)$ | $H_h=\max(N,h+2\max(A,d^2+B))$ |
| $d$ | $L+d^2+1$ | $H_d=\max(N,d+2(K_d+L))$ |

For all $n\ge H_g$, the threshold is $1+\lfloor (n-g)^2/4\rfloor+C$. The horizon is a sufficient bound. It can substantially exceed the first permanent order. All stored first orders also satisfy the earlier $2d+4$ bit bound. The array length excludes the $N$ initial answers, one leading numerical row and fixed parameters.

## 2. A private set of neighbors

Consider a triangle-free graph with a core $S$ of size $s$ and disjoint independent sides $X,Y$. Write $c=e(G)-|X||Y|$ and $M=\max(|X|,|Y|)$. Suppose that the graph requires $r$ colors, deleting any individual side vertex permits $r-1$ colors, and neither side can be enlarged by exchanging vertices with the core while keeping the other side fixed.

**Claim.** Under these hypotheses $c+M\le K_s$.

For $x\in X$, color the graph without $x$ with $r-1$ colors. Every color occurs in its neighborhood, so choose one neighbor of each color. No other vertex of $X$ sees all of them, since it cannot see the representative of its own color. This gives a private set of at most $r-1$ neighbors.

By [the expansion argument](Structural.md), every independent subset of $S$ has at least its own size in neighbors on each side. Choose $X_0\subseteq X$ and $Y_0\subseteq Y$ of size at most $s$ still certifying these two properties. Write $T=X\setminus X_0$, $W=Y\setminus Y_0$. Let $b$ count missing pairs between $T$ and $W$. We have

$$
c+b\le e(G[S])+e(S,X_0)\le s^2.
$$

Indeed missing pairs between $X_0$ and $Y$ pay for the edges from $Y$ to $S$, and those between $T$ and $Y_0$ pay for edges from $T$ to $S$. To see the last inequality, let $a$ be the independence number of the core. Then $e(S,X_0)\le sa$, and the complement of an independent $a$-set covers every core edge, giving $e(G[S])\le s(s-a)$.

At most $b$ vertices of $T$ miss a neighbor in $W$. For every other vertex of $T$, discard all vertices of $W$ from its private set. The remaining sets still distinguish these vertices from one another, since all of them see all of $W$. Each set lies in $S\cup Y_0$, a universe of size at most $2s$. Hence there are at most $P_s$ such vertices. Now $|X|\le s+b+P_s$, and exchanging the two sides proves the claim. See [Signatures.lean](../../Erdos1011/Signatures.lean), [Charge.lean](../../Erdos1011/Charge.lean), [Vital.lean](../../Erdos1011/Vital.lean) and [Footprint.lean](../../Erdos1011/Footprint.lean).

## 3. Why the two caps suffice

Every valid row has indispensable side vertices by minimality of the joint transversal. Its left family must see all $k$ colors on some label in each proper $k$-coloring of the core. Otherwise color each left vertex with a missing color and give the right side a new color. Selecting one representative of each color gives the rainbow test.

**Order $h$.** The deletion is automatically minimum, since removing two independent sides must leave chromatic number at least $k$. If a core of this order passes the rainbow test, append one independent side consisting of all independent $k$-sets as labels, at most $J$ vertices. This graph requires $k+1$ colors. Apply the Mycielski construction once. The original side with the new apex and the side of all shadows have sizes at most $J+1$ and $h+J$. The correction is at least $-B$, even ignoring all edges in its positive term. This argument also proves that the existence of a core of order $h$ passing the test is equivalent to $g=h$. See [Rainbow.lean](../../Erdos1011/Rainbow.lean).

A leading row of order $h$ therefore satisfies $M\le K_h-C\le A$. At and after $h+2M$ this row attains its balanced value and dominates all other rows at the same shift. Earlier, any active row of order $h$ has total side size at most $n-h<2M$. Thus a cap of $2A$ on each side suffices throughout, even before the leading row fits.

**Order $d$.** A winning row must have $c\ge-L$ by comparison with the double Mycielski graph. If neither side admits an exchange that increases its size with the other fixed, the claim gives $M\le K_d+L$. Otherwise the same base has a pair of disjoint independent sides with neither size decreased and total increased. The residual order must be $h$. Padding the improved pair to the query order loses no edges, because the expression maximized over the two numbers of extra vertices is increasing in each gain. Reducing this padded graph again gives an order-$h$ row at least as good at this very order. The preceding argument covers it. This last step avoids assuming that an arbitrary maximizing row was already given with a minimum deletion.

## 4. Reading the answer

Every leading row survives. The preceding argument preserves the maximum at **each** order, so it preserves the first order of every attained excess level. [Compact.lean](../../Erdos1011/Compact.lean) proves this directly by taking a winning retained row at the earliest order. Thus the same integer inverse produces the same first-order array for a given upper level.

If $g=h$, the extra length of that array above $L+d^2+1$ is at most $P_h$ by $C+M\le K_h$. The original count using all subsets gives the other bound $2^h$. At $H_h$ the leading row fits in balance and its excess $C+\lfloor(n-h)/2\rfloor$ is at least $d^2$. The upper bound on the excess in the paper shows it wins forever. If $g=d$, every row has shift $d$ and correction at most $C$. The leading row balances by $H_d$. In either case every reachable stored level has appeared by the indicated horizon. [Horizon.lean](../../Erdos1011/Horizon.lean) proves both conclusions.

## Checks and scope

Run the [main reproduction commands](README.md#reproduction) and optionally `python3 notes/1011/screencheck.py` with NetworkX installed. The latter uses the existing transversal enumerator and compares the maxima with and without screening. At four colors it keeps one of three candidate cores and checks orders 45 through 183. At five colors it keeps one of four cores and checks orders 186 through 1,822. All 120 numerical signatures at five colors survive. These small cases test the core filter and arithmetic. Their family caps are too large to discard any valid row.

The rainbow construction, expansion charges and private-color representatives build on Cinna Davis and OpenAI Codex, [Two possible quadratics, Sections 1–4](https://itsdavis.com/solved-conjectures/results/erdos-1011/support/) and [Vertex covers, Sections 1–3](https://itsdavis.com/solved-conjectures/results/erdos-1011/covers/). Their set-pairs argument gives a sharper support estimate for selected optimal records. Here the private sets are counted by projection to a common small universe. The aim is to bound generation for the entire clipped formula and prove preservation of the first-order data in Lean. No priority for the rainbow criterion, private representatives, eventual quadratics or a finite algorithm is claimed.

The limits bound candidate sizes and stored integers. An enormous number of candidate families can satisfy the size bound. The result gives no practical general evaluation of $h$, $g$ or $C$.
