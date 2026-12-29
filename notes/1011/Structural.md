# A lower-chromatic host at every order

Write $h(j)$ for the least order of a triangle-free graph of chromatic
number at least $j$. Let $r\ge3$, $k=r-2$. Fix a triangle-free graph
$W$ of order $h$ with $\chi(W)\ge k$, and put $d=h+1$.

**Host theorem.** Whenever the extremal class at order $n$ is nonempty,
some maximum-edge member has a partition into $S,L,R$ such that $L,R$
are nonempty independent sets,
$$
  \chi(G[S])=r-2,\qquad
  |S|\le \min\{\lfloor (r-2)n/r\rfloor,7d\}.
$$
If $n\ge11d$, take any maximum-edge member and any pair of disjoint
nonempty independent sets with maximum combined size. The complement
$S$ of the two sets satisfies
$$
  \chi(G[S])=r-2,\qquad |S|\le\min\{8d/3,2d+7d^2/n\}.
$$

One can take $h=h(k)$. Iterating Mycielski's construction from the empty
graph gives the elementary alternative $h=2^k-1$. With the classical
bound $h(k)=O(k^2\log k)$, the host bound is polynomial in $r$.
See [Tyomkyn and Uzzell, §4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf/).

## Proof at unrestricted order

Choose an edge maximizer and, among such graphs on the fixed vertex set,
maximize the degree of one fixed vertex $x$. Suppose it needs more than
$r$ colours. Replacing a vertex $v$ by a nonadjacent twin of another
vertex $u$ preserves triangle-freeness and leaves the graph without $v$
untouched. In particular at least $r$ colours are still necessary. For
nonadjacent $u,v$ the change in edge count is $d(u)-d(v)$, so reversing
their roles shows that their degrees are equal. This is the usual Zykov
replacement.

Every neighbor $u$ of $x$ must then see every vertex $v$ outside
$N(x)$. Otherwise the same replacement preserves edge count and increases
the degree at $x$. The set $N(x)$ is independent. If the complement
contains an edge, its endpoint and $x$ have equal positive degrees, so
some neighbor of $x$ completes a triangle with that edge. Thus the
graph is bipartite, a contradiction. Our maximizer has chromatic number
exactly $r$.

Delete the two largest colour classes of a proper $r$-colouring. They are
nonempty and together have at least $2n/r$ vertices. The residual graph
has chromatic number $r-2$, since a colouring with fewer would extend by
two new colours. This proves the theorem for $n\le 7d$.

## Comparison and density

For $n>7d$, let $G$ be any edge maximizer, with $m$ edges. We use the
double Mycielski comparison from
[Davis](https://itsdavis.com/solved-conjectures/results/erdos-1011/proof/).
First form the Mycielskian $J$ of $W$, on $2h+1$ vertices with
$3e(W)+h$ edges. Put $a=\lfloor(n-d)/2\rfloor$, $b=n-d-a$. Form a
second Mycielskian using all $2h+1$ shadows, adding $a-(2h+1)$ vertices
on the same side as the shadows and using $b-h$ independent copies of
the apex. Each copy sees the whole side of size $a$. Inside $J$ the
additional vertices see exactly the $h$ first-step shadows, which form
an independent set. This triangle-free graph has chromatic number at
least $r$ and edge count
$$
  3e(J)+a(b-h)+(a-2h-1)h=ab+9e(W)-2h^2+2h .
$$
Since $4ab\ge(n-d)^2-1$, we have
$$
  n^2+24d\le17+4m+2dn+7d^2.
$$

Choose disjoint independent $L,R$, both nonempty, of maximum combined
size in $G$. Write $S=V(G)\setminus(L\cup R)$, $s=|S|$, $l=|L|$,
$q=|R|$, and $F=G[S]$. For every edge $uv$ its endpoints'
neighbourhoods are disjoint independent sets, so $d(u)+d(v)\le n-s$.
Summing over edges gives $4m^2/n\le\sum_x d(x)^2\le m(n-s)$. Hence
$$
  ns\le 2dn+7d^2.
$$
In particular $s\le3d$ for $n>7d$, and $3s\le 8d$ for $n\ge11d$.

## Edge accounting

We recall the estimate
$$
 e(G)\le lq+e(F)+s\alpha(F)
$$
from [Cinna Davis, §3](https://itsdavis.com/solved-conjectures/results/erdos-1011/proof/).
Here is a proof by tight sets. Every independent set $I\subseteq S$ has at
least $|I|$ neighbors in either side. Otherwise one can exchange $I$ for
its neighbors in the deficient side, increasing $l+q$. Choose a minimal
$D\subseteq L$ retaining these inequalities on the left. Each $p\in D$
belongs to the neighborhood in $D$ of an independent tight set $I_p$.
For $U\subseteq S$ let $f(U)=|N_D(U)|-|U|$. This function is submodular
by inclusion-exclusion. As $U\cap I_p$ is independent,
$$
 f(U\cup I_p)\le f(U)+f(I_p)-f(U\cap I_p)\le f(U).
$$
Taking the union of these tight sets yields $|D|\le s$.

For each vertex of $R$, its neighbors in $S$ form an independent set.
Their neighbors in $D$ give at least as many missing pairs to that vertex
of $R$. Similarly the missing pairs between $L\setminus D$ and $R$
pay for all edges from $L\setminus D$ to $S$. The remaining edges from
$D$ to $S$ number at most $s\alpha(F)$, proving the estimate.

## The large orders

Suppose $n\ge11d$ but $\chi(F)\ge r-1$, so $E=e(F)>0$. Let $A$ be a
maximum independent set of $F$ of size $\alpha$. As $F-A$ still needs at
least $r-2$ colours, use whichever of $W$ and $F-A$ has smaller order
as the comparison witness. Write $D=1+\min(h,s-\alpha)$. In particular
$2\le D\le d$ and $\alpha+D\le s+1$. The density argument now gives
$$
 n^2+24D\le17+4m+2Dn+7D^2,\qquad 3s\le8D.
$$

Put $a=\max(l,q)$, $b=\min(l,q)$. As $n\ge11D$ and $s\le8D/3$, we
have $a\ge s$. Keep $F$ and add one independent side of size $a$
containing a shadow of each original vertex adjacent to its original's
neighbors in $F$. Join each of the other $a-s$ vertices on that side to
$A$. Add $b$ independent vertices adjacent to the whole first side and
to no vertex of $F$. The result is triangle-free. It contains the
Mycielskian of $F$, so it needs at least $r$ colours. Indeed, recolour
each original having the apex colour with its shadow's colour, which
properly colours $F$ without the apex colour. By maximality and the
preceding edge estimate,
$$
  ab+3E+(a-s)\alpha\le m\le ab+E+s\alpha.
$$
Since $a\ge(n-s)/2$, this yields $4E\le(5s-n)\alpha$ and $n<5s$.
Using $4ab\le(n-s)^2$ gives
$$
  4m\le(n-s)^2+(9s-n)\alpha\le(n-s)^2+(9s-n)(s+1-D).
$$
Combining with the lower bound for $4m$ gives
$$
  24D+3ns+9sD+n\le 17+3Dn+7D^2+10s^2+9s.
$$
Here $n\ge11D$, $s\ge2D$ and $9s\le24D$. Bounding $n(s-D)$ from
below by $11D(s-D)$ and cancelling terms yields
$$
  11D+42sD\le17+40D^2+10s^2.
$$
But $42sD\ge40D^2+10s^2$ on $2D\le s\le8D/3$, by concavity of
the difference and evaluation at the two endpoints. This contradicts
$D\ge2$. Hence $\chi(F)\le r-2$ with equality by the two-colour
extension argument. Since $s\le 8d/3$ unconditionally, the relative bound
follows from $r\ge3$ and $n\ge11d$.

## The intermediate orders

Suppose $7d<n<11d$. Choose $G,L,R$ with $l+q$ maximum over **all**
edge maximizers, and arrange $l\ge q$. We claim that $G-L$ is
$(r-1)$-colourable. Indeed, otherwise replace every vertex in $L$ by
one with neighbourhood exactly $R$. Triangle-freeness persists, as
does the chromatic lower bound by the unchanged subgraph $G-L$. Every
old vertex of $L$ had degree at most $q$, since its independent set of
neighbours in $S$ had at least that many neighbours in $R$ and all
those pairs were missing. Thus the new graph still maximizes the edge
count. But every vertex of the nonempty set $S$ could be added to $L$,
contradicting the choice of $G,L,R$.

Use a new colour for $L$ and delete the two largest colour classes in
this proper $r$-colouring. As before the new core has chromatic number
$r-2$ and order at most $(1-2/r)n$. The two classes together contain
at least $l$ vertices. The new core therefore has order at most
$n-l\le(n+s)/2\le7d$, as claimed.

## Scope and precedent

[Tyomkyn and Uzzell, Remark 4.6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf/)
credit Simonovits with observing the existence of an exact algorithm for the
triangle case. [Davis, §2](https://itsdavis.com/solved-conjectures/results/erdos-1011/proof/)
already gives a finite formula valid at **every** order, with deletion size
at most $5(h(r-2)+1)$. That formula permits arbitrary chromatic number in
the deletion and tests the chromatic number of an enlarged graph.
The distinction here is simultaneous control of the host's colour index,
its strict size reduction even at small orders, and its order-independent
bound. The present absolute cap is larger than the one in that earlier
formula. The earlier threshold series credits Cinna Davis and OpenAI Codex.

The Lean proofs are in `Erdos1011.Partition`, `Erdos1011.Expansion`,
`Erdos1011.Dense`, `Erdos1011.Padded`, `Erdos1011.Small`, `Erdos1011.Sharp`, and `Erdos1011.Seven`.
The claim about classical asymptotic growth of $h(k)$ is background
and is not needed by those proofs.
