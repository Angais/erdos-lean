# Three Fourier radii and representations by triples

Let $A$ be a set of nonnegative integers. Write $r(n)$ for the number of ordered triples in $A^3$ summing to $n$, with repetitions allowed. Suppose there is a constant $k\ge0$ such that for every $N\ge0$ the number of unrepresented integers in $[0,N)$ is at most
$$
 \rho N+k,\qquad \rho=2\cdot10^{-7}.
$$
Every asymptotic basis of order three satisfies this assumption, as does every set for which the upper natural density of unrepresented integers is strictly below $\rho$. In the latter case the additive constant absorbs the finitely many initial exceptions.

**Theorem.** For each real $H\ge 0$, some integer $L$ satisfies

$$
\sum_{0\le n<L} r(n)^2 > 60.02 L+H .
$$

In particular, arbitrarily large $N$ satisfy $\sum_{n=0}^N r(n)^2>60.02(N+1)$. The upper mean square $K=\limsup_{N\to\infty}N^{-1}\sum_{n=0}^N r(n)^2$ is at least $60.02$.

This gives a partial result on [Erdős problem 1192](https://www.erdosproblems.com/1192). The problem asks for an asymptotic basis with finite upper mean square for each order at least two. The theorem constrains the constant for order three. Whether any finite constant suffices at that order remains open.

## Comparison

C. M. Hong's [*Signed Sums and the Square Mean of Additive Bases*](https://hexagonmath.org/pdf/2612.07887v1), dated 24 December 2026, gives $K\ge60$ at order three in Theorem 1, pp. 1–2. [Theorem 4, p. 4](https://hexagonmath.org/pdf/2612.07887v1#page=4), gives $K>60.01$, even when the integers without representations have upper density at most $10^{-7}$. The result here raises the explicit threshold by $0.01$ throughout that class. It also covers every upper omission density strictly below $2\cdot10^{-7}$.

Hong compares signed counts at two scales. Here three values of a polynomial on concentric circles give a different obstruction. Their mixed fourth moments must satisfy bounds from counting the trivial equalities of pair sums. A pointwise inequality shows these bounds are incompatible with small sixth moments.

## Argument

Suppose the asserted inequality fails for some $H$. Let $E$ be the set of unrepresented integers and take $k$ as above, increasing it to an integer if necessary. Choose $d>0$ with $d(k+1+H)\le 10^{-16}$ and put $q_u=1-3u^3$. Choose $L$ with $q_d^L\le10^{-8}$ and truncate $A$ to $S=A\cap[0,L)$. The truncation still covers every integer in $[0,L)\setminus E$ and can only decrease each representation count.

Let $F(z)=\sum_{a\in S} z^a$ and $M=10^{22}$. Average over all $m$-th roots of unity, with $m=M+3L$. Write this average as $\mathbb E$. For $d\le u\le10d$ put

$$
Y_u(z)=u|F(q_u z)|^2,\quad X_u=\mathbb E Y_u=uF(q_u^2),\quad
B_{uv}=\mathbb E Y_uY_v,\quad C_u=\mathbb E Y_u^3.
$$

All degrees used in orthogonality are smaller than $m$. Let $r_S$ count triples in $S$. Orthogonality and finite Abel summation give

$$
C_u=u^3\sum_n r_S(n)^2 q_u^{2n}
\le u^3\left(\frac{60.02}{1-q_u^2}+H\right)\le 10.00334 .
$$

If $0\le p\le q_d$, $1-p\le 6t^3$ and $0<t\le10d$, then $tF(p)\ge0.9999999$. Indeed a representation with distinct entries yields at least six ordered representations. Any other representation has the form $2a+b$ after permutation. Finite Abel summation applied to the indicator of $E$ gives
$$
 \sum_{n<L,\ n\in E}p^n\le\rho\sum_{n<L}p^n+k.
$$
Hence
$$
 6(1-\rho)\sum_{n<L}p^n\le F(p)^3+6F(p)^2+6k.
$$
Multiplying by $(1-p)/6$ gives
$$
 (1-\rho)(1-p^L)\le(tF(p))^3+6t(tF(p))^2+6t^3k.
$$
If $tF(p)<0.9999999$, the right side is at most $(0.9999999)^3+6\cdot10^{-8}$, strictly below $(1-\rho)(1-10^{-8})$. This is impossible since $p^L\le10^{-8}$. In particular $X_u\ge0.9999999$.

### A common window

Set $W(z)=M^{-1}\sum_{j=0}^{M-1}z^j$ and $w=|W|^2$. Then $0\le w\le1$ and $\mathbb Ew=1/M$. The inner product of $W(z)F(q_uz)^3$ with $\sum_{j<m}q_u^jz^j$ equals $W(q_u)F(q_u^2)^3$. The second polynomial has squared norm at most $(1-q_u^2)^{-1}$. Cauchy–Schwarz gives

$$
\mathbb E[wY_u^3]\ge \frac{1-q_u^2}{u^3} W(q_u)^2 X_u^6
\ge 5.99999 .
$$

Here $W(q_u)\ge1-M(1-q_u)\ge0.9999999$. The same $w$ works at all radii.

Put $G(x)=x(x-2)^2$. For $x\ge0$ one has $5x^2\le10^{-6}x^3+1.25\cdot10^{14}$. Using also $G(x)\ge0$ gives

$$
C_u-4B_{uu}+4X_u=\mathbb E G(Y_u)
\ge 0.999999\mathbb E[wY_u^3]-1.25\cdot10^{14}/M
\ge5.99997.
$$

### Mixed moments

In $|F(q_u z)F(q_v z)|^2$ the equality $a+b=c+e$ survives averaging. Separate the cases $(c,e)=(a,b)$ and $(c,e)=(b,a)$, correcting their overlap. The result is

$$
B_{uv}=X_u X_v+uv\big(F(q_uq_v)^2-F((q_uq_v)^2)+R_{uv}\big),
$$

where $R_{uv}$ is the sum of $q_u^{a+c}q_v^{b+e}$ over the remaining equalities. Consequently $0\le R_{uv}\le R_{uu}$ if $u\le v$. In particular $B_{uu}\ge2X_u^2-uX_u+u^2R_{uu}$. Combining this with the preceding estimates gives

$$
X_u\le1.0003,\qquad u^2R_{uu}\le0.00086 .
$$

Take $u_1=4d,\ u_2=6d,\ u_3=9d$. Write $B_{ij}$ for $B_{u_i u_j}$ and likewise for $X,Y,C$. The resulting bounds are

$$
B_{12},B_{23}\ge1.889,\qquad B_{13}\le1.672 .
$$

For the first two pairs use $t=5.193d$ and $7.7895d$, respectively. Both satisfy $u_i^3+u_j^3\le2t^3$ and $u_i u_j\ge0.8895t^2$. Thus $tF(q_{u_i}q_{u_j})\ge0.9999999$. For the last pair take $t=7.34d$. Then $q_{u_1}q_{u_3}\le q_t^2$ by the arithmetic-geometric mean inequality, and $u_1u_3\le0.669t^2$. The off-diagonal term costs at most $(9/4)\cdot0.00086$.

### The three-radii inequality

For $x,y,z\ge0$, let $r=\max(x,y,z)$ and put

$$
T=xy+yz-xz-2y,\qquad D=G(x)+G(y)+G(z)-T/5+y/100.
$$

One has $T\le y(r-2)$. This is immediate when $x+z\le r$. Otherwise $xz\ge r(x+z-r)\ge y(x+z-r)$. Thus

$$
D\ge G(r)-y(r-2)/5+y/100\ge y(r-2-1/10)^2\ge0.
$$

Also $D\ge\sum_{s\in(x,y,z)}(s^3-5s^2)$, with the three coordinates counted separately. Multiply this bound by $w$ and use $D\ge0$ on the remainder. For $(x,y,z)=(Y_1,Y_2,Y_3)$ the common window yields

$$
\mathbb E D\ge0.999999\sum_i\mathbb E[wY_i^3]-3.75\cdot10^{14}/M\ge17.9999.
$$

On the other hand,

$$
\mathbb E D=\sum_i(C_i-4B_{ii}+4X_i)
-\frac{B_{12}+B_{23}-B_{13}-2X_2}{5}+\frac{X_2}{100}.
$$

Substitution of the bounds above, using $B_{ii}\ge2X_i^2-10^{-6}X_i$ and $X_i^2\ge2X_i-1$, gives a value strictly below $17.9999$. This contradiction proves the theorem.

## Verification

The [Lean file](../../ErdosNotes/P1192.lean) proves both conclusions about finite sums. The hypothesis `sparseBasis` allows any exceptional set satisfying the stated prefix bound for an integer $k$. Taking the actual set of omissions recovers the hypothesis above. The upper-density observation follows by the definition of the limsup. The namespace is `ThreeRadii`. Its definitions `basis` and `reps` implement eventual coverage and the ordered count. Each triple corresponds to a vector with three coordinates in the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/1192.lean). Each coordinate of a triple summing to $n$ automatically lies in $[0,n]$.

Run this command from the repository root with its pinned Lean and Mathlib versions.

```sh
lake env lean -j1 ErdosNotes/P1192.lean
```

Use `ThreeRadii.unbounded_excess_sparse` and `ThreeRadii.mean_square_triples_sparse` for the general result, and `ThreeRadii.unbounded_excess` and `ThreeRadii.mean_square_triples` for asymptotic bases. All four use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The limsup inequality follows directly from the second declaration.

## Acknowledgment

OpenAI Codex agents developed the argument, formalized the proofs and checked the results for Angaisb\_. The submitter identified the model as GPT-6.3 Astra. No human peer review is claimed.
