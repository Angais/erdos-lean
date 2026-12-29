# Unit distances in high even dimensions, for every number of points

**Angaisb_ · 29 December 2026 · A partial result on [Erdős Problem 1085](https://www.erdosproblems.com/1085) · [PDF](paper.pdf)**

How many pairs among $n$ distinct points of $\mathbb R^d$ can be exactly one unit apart? Write $f_d(n)$ for this maximum. Pairs are unordered, and distances below one are allowed. We determine $f_d(n)$ for **every $n$ in every even dimension $d\ge28$**. We also obtain exact intervals in smaller and odd dimensions, reaching $6d-4$ points in every odd dimension $d\ge17$. The general problem remains open, including its planar and three-dimensional cases.

It is convenient to count *exceptional pairs*, those at distance different from one. For a finite set $P$ let $e(P)$ count these pairs, and let

$$
 E_d(n)=\binom n2-f_d(n)=\min_{|P|=n}e(P).
$$

## 1. Results

**Theorem 1.** Suppose $d\ge28$ is even. For $n\ge2d$ take $h\ge1$ with $2hd\le n\le(2h+2)d$. Then

$$
 E_d(n)=
 \begin{cases}
 4hn-h(4h+3)d & 2hd\le n\le(2h+1)d,\\
 (4h+1)(n-(h+1)d) & (2h+1)d\le n\le(2h+2)d.
 \end{cases} \tag{1}
$$

The formulas agree at common endpoints. The same values hold when all points are required to lie on a sphere of radius $1/\sqrt2$, in **every positive even dimension**, for $n\ge2d$.

For unrestricted points the known values at $n\le2d$ complete the answer. In this range the minimum is zero for $n\le d+1$, one for $n=d+2$, and $n-d$ for $d+3\le n\le2d$.

**Theorem 2.** Let $\varepsilon=d\bmod 2$. The following intervals also allow odd dimensions.

$$
\begin{aligned}
 E_d(n)&=4n-7d && (d\ge5,\ 2d\le n\le3d-\varepsilon),\\
 E_d(n)&=5n-10d+\varepsilon && (d\ge8,\ 3d-\varepsilon\le n\le4d-2\varepsilon).
\end{aligned} \tag{2}
$$

For instance, $f_5(14)=70$, $f_6(18)=123$ and $f_{11}(42)=760$. Farther along, Theorem 1 gives $f_{100}(3700)=6\,711\,750$.

### Prior work

The construction in (1) is a Lenz configuration. [Swanepoel in Proposition 9 and Corollary 2](https://arxiv.org/abs/0707.0213) gives the optimum among Lenz configurations in even dimensions at least six and proves unrestricted optimality for all sufficiently large $n$ depending on the dimension. Theorem 1 gives the unrestricted value for every $n$ in the indicated dimensions. For comparison with Proposition 9, write $p=d/2$, $R=n\bmod 2d$, and let $t_p(n)$ count edges of the balanced complete $p$-partite graph. For $n\ge2d$ our formula is equivalently $f_d(n)=t_p(n)+n-\min\{R,p,2d-R\}$.

At the other end, [Erdős Problem a Day](https://erdosproblemaday.com/report/1085) treated $n\le2d$. [Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-1085-unit-distances-finite-band/blob/70a25c8b55710308cba180fa7aa1b57d0aab1f46/paper.tex) proved the first formula in (2) for $2d\le n\le(5d-3)/2$ and conjectured the interval through $3d-\varepsilon$ for $d\ge6$. Theorem 2 proves that conjecture and includes dimension five. Theorem 4 in §10 extends the exact values through $6d$ in every even $d\ge14$, through $5d-3$ in every odd $d\ge15$, and through $6d-4$ in every odd $d\ge17$. We use his squared-distance matrix and his construction for the first interval. See the [review of that earlier result](https://erdosproblemaday.com/submission/yknhcq) and the [problem tracker](https://erdosproblemaday.com/problem/1085).

### Proof outline

The two pieces in (1) have integer slopes. This lets us complete a set of unit vectors to antipodal pairs without worsening the quantity under study. A bound for distinct lines then proves every required inequality on the sphere. For arbitrary points, deleting vertices of high exceptional degree leaves a sparse matrix. We bound it using a row basis chosen by weights at low slopes and by the number of columns supported on one position at high slopes. The latter argument is what lets us pass to arbitrarily large $n$.

## 2. Directions and the sphere

For $h\ge1$ let $L$ be $4h$ or $4h+1$. Put

$$
 C_L=\frac{L(L+3)}4.
$$

Thus $C_{4h}=h(4h+3)$ and $C_{4h+1}=(h+1)(4h+1)$. The two expressions in (1) are $Ln-C_Ld$ at these slopes.

**Lemma 1.** For $b$ distinct lines through zero in $\mathbb R^d$ let $a$ count nonorthogonal pairs. For each integer $s\ge0$,

$$
 a\ge 2sb-s(s+1)d+\varepsilon\max(s-1,0). \tag{3}
$$

**Proof.** First omit the parity correction. Join nonorthogonal lines by edges. Choose a subset $I$ maximizing $3|I|-2a(I)$, where $a(I)$ counts internal edges. Removing one vertex shows that each vertex of $I$ has at most one neighbor there. Adding one shows that every vertex of the complement $W$ has at least two neighbors in $I$. Each component of $I$ consists of one line or two distinct lines, and the spans of distinct components are mutually orthogonal. Therefore $|I|\le d$. Starting with the trivial bound at $s=0$, apply the preceding bound at $s-1$ to $W$ to get

$$
 a\ge a(W)+2|W|\ge 2s|W|-s(s-1)d\ge 2sb-s(s+1)d.
$$

At $b=2d$ equality $a=2d$ forces $d$ even. Indeed the same argument with $s=2$ gives $|I|=|W|=d$, no internal edges in either class, and exactly two neighbors in $I$ for every member of $W$. Choose unit representatives. These classes are orthonormal bases and each vector in $W$ has exactly two nonzero coordinates in the first basis. The supports of two such vectors are equal or disjoint, since intersection in a single position contradicts orthogonality. They cover all $d$ coordinates, proving the assertion.

For the correction in odd dimension, perform $s$ successive splits, retaining the chosen classes and continuing on their complements. At the split with parameter $j$, the excess over the uncorrected bound is the excess at $j-1$ on $W$ plus

$$
 2j(d-|I|)+a(I)+\sum_{w\in W}(\deg_I w-2).
$$

Each class that is not a full orthonormal basis costs at least one in the first two terms. Each pair of full orthonormal bases costs at least one further unit in the last sum at the earlier split, since their union cannot attain $a=2d$. If $q$ classes are full orthonormal bases, the total excess is at least $s-q+\binom q2\ge s-1$. This proves (3).

**Lemma 2.** For $n$ points on a sphere of radius $1/\sqrt2$,

$$
 e(P)\ge Ln-C_Ld+\varepsilon(L-4). \tag{4}
$$

**Proof.** Translate the center to zero and multiply by $\sqrt2$. Two points at unit distance become orthogonal unit vectors. Consider $Ln-e$, now with $e$ counting nonorthogonal pairs. If a vector $v$ is present without $-v$ and has $k$ nonorthogonal neighbors, add $-v$ when $k\le L-1$, increasing the edge count by $k+1$. Otherwise remove $v$, decreasing the edge count by $k$. Neither operation decreases $Ln-e$. Each reduces the number of unpaired vectors by one.

With every vector paired, we have $n'=2b$ vectors and $e'=b+4a$, with $a$ as in Lemma 1. Ignoring parity for a moment, (3) gives

$$
 e'\ge(8s+1)b-4s(s+1)d.
$$

For $L=4h$, taking $s=h$ and $s=h-1$ gives lower bounds $b-hd$ and $7(hd-b)$ for $e'-Ln'+C_Ld$. Their maximum is nonnegative. For $L=4h+1$, taking $s=h$ and $s=h+1$ gives $(h+1)d-b$ and $7(b-(h+1)d)$, again sufficient in even dimension.

In odd dimension each bound gains $4\max(s-1,0)$. At $L=4h$, if $b\ge hd$ use $s=h$. Otherwise use $s=h-1$ and $hd-b\ge1$. At $L=4h+1$, if $b\ge(h+1)d$ use $s=h+1$. Otherwise use $s=h$ and $(h+1)d-b\ge1$. In every case the excess is at least $L-4$. Undoing the operations preserves the bound.

## 3. From arbitrary points to a sparse matrix

Use the graph joining pairs at distance different from one. Deleting a vertex of degree at least $L$ never decreases $Ln-e$. To obtain an upper bound on this quantity we may thus assume maximum degree at most $L-1$. If the remaining points lie on the prescribed sphere, use (4). Otherwise set

$$
 M_{ij}=1-\|x_i-x_j\|^2,\qquad r=\operatorname{rank} M\le d+2.
$$

The rank bound follows by expanding the squared distances. This symmetric matrix has diagonal one, off-diagonal entries strictly below one, and at most $L$ nonzero entries per row or column.

**Lemma 3.** Every three or fewer columns of $M$ are linearly independent. The same holds for rows.

**Proof.** If $My=0$ and $\sum y_i=1$, put $c=\sum y_i x_i$. The equations give

$$
 \|x_j-c\|^2=1-\sum_i y_i\|x_i\|^2+\|c\|^2
$$

for all $j$. Their weighted average is $\sum_i y_i\|x_i\|^2-\|c\|^2$, so all these squared distances are $1/2$, contrary to assumption. Scaling shows that every kernel vector sums to zero. A nonzero kernel vector supported on at most three positions can be negated so that just one coordinate $y_i$ is positive. Then $(My)_i=\sum_j(M_{ij}-1)y_j>0$, impossible.

For any basis $B$ of rows, restricting columns to $B$ preserves all relations among columns, since all other rows are linear combinations of those retained. Call each row index in $B$ a position. Let $p$ count columns supported on one position and $q$ count those supported on two. The $p$ positions occupied by singleton columns are distinct. At most two columns use any given pair of positions as their entire support. A column with support of size two must use a position not occupied by a singleton, or three columns would lie in a two-dimensional coordinate subspace. Thus if $Z$ is the number of nonzero entries in the retained rows,

$$
 q\le L(r-p),\qquad Z\ge2n-p,\qquad Z\ge3n-2p-q. \tag{5}
$$

## 4. Small slopes and a weighted basis

**Lemma 4.** Under the matrix hypotheses in §3,

$$
 Ln-e\le B_L(d+2),\qquad B_L=\frac{(L^2-L-1)(L+1)}{4L-6}. \tag{6}
$$

**Proof.** Set $w_i=L-1-\deg(i)$ and $D=\sum_i w_i=(L-1)n-2e$. Choose a basis $B$ of rows greedily in decreasing order of $w_i$, and put $W=\sum_{i\in B}w_i$. We claim $2D\le LW$.

For each integer $t\ge1$ let $S=\{i:w_i\ge t\}$. Its rows have rank $b=|S\cap B|$. Retain $b$ independent columns of the row restriction $M[S,P]$. Its rows remain independent in sets of up to three since the retained columns span the rest. In particular at most $b$ rows have support of size one. Every column has at most $L-1$ nonzeros on $S$, because its index either belongs to $S$ and has degree at most $L-2$, or lies outside $S$ so the diagonal is omitted. Hence $2|S|-b\le(L-1)b$. Sum over $t$ to prove the claim.

On the full basis $B$, let $T$ be the $r-p$ positions unoccupied by singleton columns. Every column of support size two uses at least one entry from $T$. We can set aside one further entry from each row $j\in T$.

* If column $j$ has support of size at least three, set aside its diagonal entry.
* If column $j$ has support of size two contained in $T$, set aside its diagonal entry and use the other position for the required entry.
* Otherwise column $j$ has support $\{i,j\}$ with $i\notin T$. By symmetry column $i$ has entries at $i,j$ and hence must have support of size at least three. Otherwise the two columns and the singleton at $i$ would be dependent. Set aside the entry in row $j$ of column $i$.

All entries set aside are distinct and every column of support size two still has an available entry in $T$. Thus $q\le(L-1)(r-p)$. From (5) with $Z=Lr-W$ we now have

$$
 Z\ge2n-p,\qquad Z\ge3n+(L-3)p-(L-1)r.
$$

Multiplying the first inequality by $L-3$ and adding the second gives

$$
 (2L-3)n+(L-2)W\le(L^2-L-1)r.
$$

Consequently

$$
 Ln-e=\frac{(L+1)n+D}{2}
 \le B_Lr-\frac{L-4}{8L-12}W\le B_L(d+2).
$$

### One boundary value

We also need the estimate $20n-e\le115d$ at $d=28$, where (6) alone falls short. Any position occupied by a singleton can occur in at most $r-p$ two-position supports, since each must use a different unoccupied position. Thus $2q\le(L+p)(r-p)$. Multiply $2n+W\le Lr+p$ by $L-2$ and add twice $3n+W\le Lr+2p+q$. With $2D\le LW$ this gives

$$
 \begin{aligned}
 4(Ln-e)&\le 2(L+1)n+LW\\
 &\le L^2r+(L+2)p+2q\\
 &\le L(L+1)r+(r+2)p-p^2\\
 &\le L(L+1)(d+2)+(d+4)^2/4.
 \end{aligned}
$$

At $L=20$, $d=28$ we obtain $20n-e\le3214<3220=115d$.

## 5. Large slopes and exchange of basis rows

**Lemma 5.** Suppose $d\ge28$, $L\ge24$, $3L\ge2(d+2)$ and $P$ satisfies the matrix hypotheses in §3. Then $2n<Ld$. Under the same matrix hypotheses, at $28\le d\le30$ and $L=21$ we have $2n<(L+1)d$.

**Proof.** Suppose $2n\ge Ld+c$, where $c=0$ in the main case and $c=d$ in the special case. The first two inequalities below hold in both cases. We use the third when $d\ge30$ or $L=21$.

$$
 2(d+2)\le3L+4,\qquad 2(d+2)+20<4L+3c,\qquad
 16L+9d+63<Ld+9c.
$$

For the last one in the main case, $L(d-16)\ge24(d-16)>9d+63$ at $d\ge30$. All three are direct at $L=21$ and $c=d$ for $28\le d\le30$.

Choose a basis $B$ of rows maximizing $p$. Think of the $q$ columns supported on two positions as edges on $B$, including multiplicities. Write $a_i$ for their incidence count at position $i$, and $s_i$ for the indicator that a singleton column uses $i$. There are at most $2-s_i-s_j$ edges with endpoints $i,j$, by independence of any three columns.

By (5), $3n\le Lr+2p+q$ and $q\le L(r-p)$. Since $2n\ge L(r-2)+c$, we obtain $2(L-2)p\le Lr+6L-3c$. If $2p\ge r+10$ this implies $4L+3c\le2r+20$, impossible. Thus $2p\le r+9$.

### Counting singleton columns twice

Write $A_i=\min\{L,a_i+2s_i\}$ and $F=\sum_{i\in B}(L-A_i)$. Then

$$
 Lr\le F+2q+2p,\qquad F+2q+4p\le Lr+r+9. \tag{7}
$$

The first follows by summing $A_i\le a_i+2s_i$. If all such inequalities are equalities, the second is just $2p\le r+9$. Otherwise some occupied position has $a_i=L-1$, since $a_i+s_i\le L$. All these $L-1$ edges meet different unoccupied positions. Thus $L-1\le r-p$, giving $3p\le3r-3L+3\le r+7$. Since $A_i\ge a_i+s_i$, we get $F+2q+p\le Lr$, as required. Using $3n\le Lr+2p+q$ in (7) gives

$$
 F+6n\le3Lr+r+9.
$$

### Basis exchange

For a row $v$ let $T_v$ be the support of its expansion in the row basis and let $u_v$ count singleton columns on which row $v$ is nonzero. Any $i\in T_v$ may be replaced by $v$ in this basis. Every column with two positions incident to $i$ and zero on $v$ becomes a singleton. At most $u_v-s_i$ old singleton columns can be lost, since a singleton at position $i$ survives. By maximality of $p$, row $v$ is nonzero on at least $a_i+s_i-u_v$ of the $a_i$ columns.

For $i,j\in T_v$ distinct these two counts overlap in at most $2-s_i-s_j$ columns. There are at most $L-u_v$ nonzero entries on columns of support two. Thus

$$
 A_i+A_j\le a_i+a_j+2s_i+2s_j\le L+u_v+2.
$$

Also $\sum_{v\notin B}u_v\le(L-1)p$, since each singleton column has one nonzero entry on $B$ and at most $L$ in all.

### An average over integer thresholds

Take an integer $s$ with $L+1\le2s$ and $s<L$. Call position $i$ good if $A_i>s$. Retain the singleton and two-position columns supported entirely on good positions. Of these keep only indices $v$ with $v\in B$ or $L+u_v+1\le2s$. Call this set of indices $Q$. For $v\in Q$ at most one good position occurs in $T_v$, by the preceding inequality or by using the row's own basis representation.

It follows that in the principal submatrix $M[Q,Q]$ each row is a multiple of one good basis row restricted to $Q$, since only good positions contribute and the diagonal one excludes zero. No three such rows can be proportional. Indeed symmetry and the diagonal one imply that distinct proportional rows have their mutual entry equal to $1$ or $-1$. The first is forbidden, so the two rows are negatives of each other and a third is impossible.

Thus $|Q|$ is at most twice the number of good positions. Each other position $i$ can account for at most $a_i+s_i\le A_i$ discarded columns. Combining the counts yields

$$
 p+q\le2r+\sum_{i:A_i\le s}\max\{0,A_i-2\}
 +|\{v\notin B:2s<L+u_v+1\}|. \tag{8}
$$

Choose an integer $k$ between $0$ and $L-3$ with distribution

$$
 \Pr(k<u)=\min\left\{1,\frac{2u}{L+u-2}\right\}
 \quad(u=0,1,\ldots).
$$

This is well defined since the right side increases from zero to one by $u=L-2$. Set $s=\lfloor(L+k+2)/2\rfloor$. For $2A_i\le L+2$ the contribution of position $i$ to the sum in (8) is at most $L-A_i$. Otherwise

$$
 \Pr(A_i\le s)=\Pr(k\ge2A_i-L-2)=\frac{L-A_i}{A_i-2}.
$$

Thus the expected sum is at most $F$. Each discarded row in the last term of (8) satisfies $k<u_v$, with probability at most $2u_v/(L-1)$. The expected last term is therefore at most $2p$. We conclude that $p+q\le2r+F+2p$.

By (7) and $2p\le r+9$ this gives $Lr\le6r+3F+18$. Using $F+6n\le3Lr+r+9$ and $2n\ge Ld+c$ yields

$$
 9Ld+9c\le8Lr+9r+45\le8L(d+2)+9(d+2)+45,
$$

which contradicts the third numerical inequality when $d\ge30$ or $L=21$.

### Dimensions 28 and 29

It remains to consider $d\in\{28,29\}$ and $L\ge24$. Here $r\le31$ and $2p\le r+9$, so $p\le20$. We refine (8) by counting the $p$ singletons a second time. At each occupied position with $A_i\le s$ we have $A_i=a_i+2$, since $s<L$. Thus the earlier allowance of $A_i$ discarded columns already pays for the second copy there.

At an occupied good position, the incident edges use distinct unoccupied positions. Thus $s<A_i\le r-p+2\le33-p$. Put $U=40-2p\ge0$. Every occupied good position satisfies $2s\le64-2p\le L+U$. We can therefore increase the left side of (8) to $2p+q$ by adding $p$ auxiliary entries of weight $U$ to the last count on the right, each counted when $2s<L+U+1$.

The sum of the original and auxiliary weights is at most

$$
 (L-1)p+p(40-2p)\le22(L-1).
$$

Indeed $p\le20$ and $p(63-2p)\le63^2/8<22\cdot23$, which covers $L=24$ and hence all larger $L$. Averaging as before gives $2p+q\le2r+F+44$. Combining this with $F+2q+4p\le Lr+r+9$ and $3n\le Lr+2p+q$ yields

$$
 9n\le(4L+3)r+53.
$$

Since $2n\ge Ld$ and $r\le d+2$, this implies $(d-16)L\le6d+118$. Yet $24(d-16)>6d+118$ for $d\ge28$. This finishes the proof of Lemma 5.

## 6. Combining the slopes

**Theorem 3.** For $d\ge28$, every finite set of $n$ points, and every $L$ of the form $4h$ or $4h+1$ with $h\ge1$,

$$
 e(P)\ge Ln-C_Ld+\eta_d(L),\qquad
 \eta_d(L)=
 \begin{cases}
  \varepsilon\min\{1,L-4\} & d<60,\\
  \varepsilon(L-4) & d\ge60.
 \end{cases} \tag{9}
$$

This gives lower bounds on exceptions in odd dimension even beyond the exact intervals in Theorem 2.

**Proof.** Proceed in the order $4,5,8,9,\ldots$. Delete vertices of degree at least $L$ and use Lemma 2 if the remaining points lie on the prescribed sphere. In the other case we again write $n,e$ for the size and edge count of the remainder.

If $4L+7\le3d$ and $d<60$, or $3L<2(d+2)$ and $d\ge60$, Lemma 4 suffices. We use

$$
 C_Ld-B_L(d+2)=
 \frac{d(3L-2)(L-1)-4(L^3-2L-1)}{8L-12}.
$$

Substitution of $3d\ge4L+7$ gives at least $(L^2-3L+26)/3$ in the numerator, so the gap is positive. For $d\ge60$ we have $3d\ge4L+16$, giving at least $(28L^2-48L+44)/3$ in the numerator, so the gap exceeds $L-4$. In both cases Lemma 4 and integrality suffice.

Outside these ranges either $(d,L)=(28,20)$, or $28\le d\le30$ and $L=21$, or $L\ge24$ and $3L\ge2(d+2)$. Indeed for $d\ge33$ the inequality $3L\le2d+3$ implies $4L+7\le3d$. For smaller dimensions it suffices to check the designated slopes through $21$. The boundary estimate of §4 covers $(28,20)$. For all remaining cases use Lemma 5. Let $K$ be the preceding slope. If $L=4h$, then $K=L-3$, $C_L-C_K=3L/2$ and $2n<Ld$ gives $n+1\le Ld/2$. If $L=4h+1$, then $K=L-1$, $C_L-C_K=(L+1)/2$ and $n+1\le (L+1)d/2$ since $2n<(L+1)d$ and $(L+1)d$ is even. In either case

$$
 (L-K)(n+1)\le(C_L-C_K)d,\qquad
 \eta_d(L)-\eta_d(K)\le L-K.
$$

Applying (9) at $K$ to the remaining points yields

$$
 Ln-e\le C_Kd-\eta_d(K)+(L-K)n\le C_Ld-\eta_d(L).
$$

Restoring all deleted vertices preserves the bound.

## 7. Configurations attaining the bounds

For even $d$ split the space into $d/2$ mutually orthogonal coordinate planes. In each plane take $h$ disjoint orbits of four unit vectors under quarter-turns. Vectors in different orbits in one plane are never orthogonal. Divide all vectors by $\sqrt2$, so unit distances correspond exactly to orthogonality before scaling.

Initially $n=2hd$ and each plane contributes $\binom{4h}2-4h$ exceptions. In each plane add up to four vectors in consecutive order from a fresh orbit. The successive increases in the number of exceptions are

$$
 4h,\quad 4h,\quad 4h+1,\quad 4h+1.
$$

Add the first two vectors in each plane before starting on the other two in any plane. The initial count equals $4hn-h(4h+3)d$ at $n=2hd$. The first $d$ additions have cost $4h$ each and the next $d$ have cost $4h+1$ each. This attains (1) at every intermediate cardinality. The matching lower bounds follow from Theorem 3 in the unrestricted case and Lemma 2 on the sphere.

For odd $d$ take the even construction in dimension $d-1$ with $h=1$ and include the two signed unit vectors on the last coordinate axis before scaling. This adds just one exceptional pair. Starting at $2d$ points with $d$ exceptions, we may now add $d-1$ points at cost four each, then $d-1$ further points at cost five each, giving the constructions for (2).

### Small cardinalities

On the sphere the minimum for $n\le2d$ is $\max\{0,n-d\}$. Deleting one endpoint of each exceptional edge leaves mutually orthogonal vectors, hence at most $d$ of them. The signed coordinate vectors scaled as above attain the bound by taking one vector from each axis before taking any opposite.

For unrestricted points, a regular simplex realizes every pair up to $d+1$ points. At $d+2$ points one exception is necessary by the dimension of a simplex, and one suffices by reflecting a vertex of a regular simplex across its opposite facet.

Suppose $d+3\le n\le2d$ and $e\le n-d-1$. Deleting one endpoint of each edge leaves at least $d+1$ mutually equidistant points. There cannot be more, so $e=n-d-1$ and the exceptional graph is a matching, since two edges with a common vertex could be covered by one deletion. Choose one endpoint of each matched pair and all isolated vertices to form a regular unit simplex. Every remaining point must be the reflection of its partner across the opposite facet, as the distances to the $d$ vertices on that facet prescribe just two possibilities. There are at least two such points. Center the simplex at zero, with vertices $v_i$. The reflection of $v_i$ is $-(1+2/d)v_i$, since the opposite facet has centroid $-v_i/d$. Two reflections therefore have distance $1+2/d$, contradicting the matching. Thus $e\ge n-d$, attained by the scaled signed coordinate vectors. This finishes Theorem 1.

## 8. The second interval starting in dimension eight

We prove $e(P)\ge5n-10d+\varepsilon$ for $d\ge8$ and every $n$. Delete vertices of current degree at least five and apply Lemma 2 in the spherical case. In the remaining case use the weighted basis of §4 with $L=5$. We sharpen its counts.

**First count.** In a level set $S$ of §4, retain the $b$ independent columns. Each contains at most four nonzero entries. The rows with a single entry occupy distinct positions among these columns. Write $A$ for the set of occupied positions. Each row with two entries must use a position outside $A$, since any three rows are independent.

Give each nonzero entry weight three, plus one if it is in a column outside $A$. Add a further four for each singleton row. Every row now has weight at least seven. The total is at most $12b+4(b-|A|)+4|A|=16b$. Summing $7|S|\le16b$ over levels gives

$$
 7D\le16W. \tag{10}
$$

**Second count.** The proof of Lemma 4 gives $q\le4(r-p)$ and

$$
 Z\ge2n-p,\qquad Z\ge3n+2p-4r.
$$

Twice the first bound plus the second gives $7n+3W\le19r$. Moreover if any restricted column has at least three nonzero entries, the first bound improves by one, so $7n+3W+2\le19r$.

By (10),

$$
 5n-e=3n+D/2\le (57r-W)/7\le57(d+2)/7.
$$

For $d\ge10$ the last expression is at most $10d-1$, and for $d=9$ it is strictly below $90$. Integrality gives the desired bound.

For $d=8$ a violation would give $5n-e\ge81$, hence $r=10$ and $W\le3$. At $W=1,2,3$ the bound on $7n+3W$ gives respectively $n\le26,26,25$, while $D/2$ is an integer at most $1,2,3$ by (10). All three cases give $5n-e\le80$. At $W=0$ we have $D=0$, so $n\ge27$ and every vertex has degree four. Any row basis now has weight zero. Choose three rows meeting a fixed column among its five nonzero entries. They are independent by Lemma 3, so we may extend them to a basis. For this basis $7n+2\le19r$, contradicting $191>190$. This proves the claimed bound and hence the second identity in (2).

## 9. The first interval starting in dimension five

It remains to show $e(P)\ge4n-7d$ for all $d\ge5$. Delete vertices of degree at least four and again use Lemma 2 for the sphere. We need only deal with the matrix in §3 when the graph has maximum degree three. Its connected components give separate diagonal blocks, and Lemma 3 holds within each block.

### Propagating zeros

Consider a component with $m$ vertices, $a$ edges and minimum degree $\delta$. Let $k$ be its block nullity. To bound $k$ above by $b$ it suffices to select $b$ coordinates such that a kernel vector vanishing there vanishes identically.

One may mark a coordinate zero at a cost of one, meaning it is selected. If a marked vertex has only one unmarked neighbor, its row equation marks that neighbor for free. Also, a vertex all of whose neighbors are marked can itself be marked for free, since the diagonal is one. With at most three unmarked vertices remaining, stop by Lemma 3. The choice of coordinates and all propagation steps depend only on the graph.

For $m\ge2$, begin at a vertex of degree $\delta$. Pay for that vertex and $\delta-1$ neighbors. Its last neighbor is then free, marking $\delta+1$ vertices for a total of $\delta$. While more are needed, connectedness gives a marked vertex with an unmarked neighbor. All marked vertices already have at least one marked neighbor, so at most two of its neighbors are unmarked. Pay for one if necessary and force the last. Each additional payment therefore marks at least two more vertices. Thus

$$
 k\le \delta+\left\lceil\frac{\max(0,m-\delta-4)}2\right\rceil. \tag{11}
$$

The same continuation bound applies after any start in which every marked vertex has a marked neighbor. On a cycle two adjacent marked vertices suffice to propagate around the cycle.

### A nullity count

Within this section put $D=m-2k$ for each component.

For $m\le3$, $k=0$. For $m\ge4$, combine $k\le m-3$ from column independence (needed when $m=4$) with (11) to obtain

$$
 k\le
 \begin{cases}
 \lfloor m/2\rfloor-1 & \delta=1,\\
 \lfloor (m-1)/2\rfloor & \delta=2,\\
 \lfloor m/2\rfloor & \delta=3.
 \end{cases}
$$

In particular $D\ge0$, with $D=0$ possible only on a cubic component. A component with $D=1$ is a singleton or has odd order and minimum degree at least two. Every nonsingleton component satisfies $a\ge2k+1$. Indeed a component with a leaf has $a\ge m-1$ and $D\ge2$, one with $\delta=2$ has $a\ge m$ and $D\ge1$, and a cubic component has $a=3m/2$.

We record two refinements.

**Odd components.** If $D=1$ and $m\ge9$, no two degree-two vertices can be adjacent or share a neighbor. To see this, marking four vertices for cost two or six for cost three, with every marked vertex having a marked neighbor, would give $k\le(m-3)/2$ by the same continuation argument.

* For adjacent degree-two vertices, mark both. If their remaining neighbors are distinct, force both. If the remaining neighbor is common, force it and then its external neighbor, which exists by connectedness.
* Now suppose two nonadjacent degree-two vertices $v,w$ share a neighbor $a_0$. Write their other neighbors as $b,c$. We may assume no adjacent degree-two vertices, so $a_0$ has a third neighbor $x$. Mark $a_0,b$, which forces $v$ by its diagonal. If $b=c$, this also forces $w$. If $x=b$, then $a_0$ forces $w$ once $v$ is marked. If $x=c$, interchange $v,w$ before starting. Otherwise $b,c,x$ are distinct. Pay for $x$, then force $w$ and $c$.

Thus in such a component every degree-two vertex uses two distinct degree-three neighbors, and these pairs are disjoint. If $h$ counts degree-three vertices, this gives $m\le3h/2$.

**Even sparse components.** If $m\ge12$ is even and $a\le m$, then $D\ge4$. Such a component is a tree or a connected graph with just one cycle. If a leaf has a parent of degree two or a parent adjacent to at least two leaves, mark the parent for cost one. Its leaf neighbors are free by the diagonal, and its last neighbor, if any, is forced. This marks at least three vertices, so $k\le1+(m-6)/2=m/2-2$. In a tree the parent of an endpoint of a longest path qualifies. In a graph with one cycle, the parent of a leaf farthest from the cycle qualifies if that distance is at least two. Otherwise every off-cycle vertex is a leaf on the cycle. Mark two consecutive cycle vertices and propagate around the cycle, marking attached leaves for free whenever their parents are marked. Here $k\le2$.

**Excluding a counterexample.** Suppose $e<4n-7d$. Write $j=n-2d$ and $K=\sum k$. Then

$$
 K\ge n-d-2,\qquad \sum D=n-2K\le4-j,\qquad e-n\le3j-6. \tag{12}
$$

Since $4n\ge7d$ and $d\ge5$, we have $K>0$. Hence $e\ge2K+1\ge2n-2d-3$, giving $e-n\ge j-3$. It follows that $2\le j\le4$.

* **$j=4$.** All components are cubic, giving $e-n=n/2\ge7$, contrary to (12).
* **$j=3$.** Since $n$ is odd, one component has $D=1$ and the rest are cubic. A singleton would give $e-n=(n-1)/2-1>3$. Otherwise all vertices have degree at least two. The total number of degree-three vertices is $2(e-n)\le6$. The odd component has order $m\ge n-6\ge7$. If $m=7$, the other components already use at least six degree-three vertices, so the odd component is a cycle, incompatible with $D=1$. If $m\ge9$, the odd-component bound, together with the cubic components, gives $n\le3\cdot6/2=9$, impossible.
* **$j=2$.** Here $n\ge12$, $e\le n$ and the total deficit is even and at most two. It cannot be zero since then everything is cubic. If one component has $D=2$, all others are cubic. Even one cubic component contributes at least two to $e-n$, while any connected component contributes at least $-1$. Thus there is only one component, excluded by the even sparse bound. Otherwise two components have $D=1$ and all others are cubic. If neither is a singleton, all vertices have degree two since $e\le n$, giving two cycles of orders at most five by $k\le2$, too few vertices. Two singletons would give $e-n=(n-2)/2-2>0$. With exactly one singleton there is no cubic component because its contribution is at least two. The other component has size at least eleven, minimum degree two and at most two degree-three vertices, contradicting the odd-component bound.

This proves the first inequality and, with the construction of §7, finishes Theorem 2.

## 10. Two further intervals

**Theorem 4.** Write $\varepsilon=d\bmod 2$. The next two intervals also have exact values.

$$
\begin{aligned}
 E_d(n)&=8n-22d+7\varepsilon && (d\ge14,\ 4d-2\varepsilon\le n\le5d-3\varepsilon),\\
 E_d(n)&=9n-27d+10\varepsilon && (d\ge14,\ d\ne15,\ 5d-3\varepsilon\le n\le6d-4\varepsilon).
\end{aligned} \tag{13}
$$

For the version restricted to the sphere of radius $1/\sqrt2$, both identities hold in all dimensions $d\ge2$.

### A strengthening for lines in odd dimension

Return to the notation of Lemma 1. We claim that for odd $d\ge3$,

$$
 a\ge4b-6d+2,\qquad
 a\ge4b-6d+3\quad\text{if } b\ge3d-1. \tag{14}
$$

First consider equality at $s=1$, that is, $a=2b-2d$. The maximizing set $I$ in Lemma 1 must be an orthogonal basis, its complement $W$ an orthogonal family, and every member of $W$ uses exactly two coordinates in that basis. These supports are disjoint or equal, with at most two lines on each. In particular at $b=2d-1$ there are $(d-1)/2$ disjoint coordinate planes, each carrying two coordinate axes and two further perpendicular lines, and one spare axis. Each of the four lines in a plane has its perpendicular already present.

Any new line has at least four neighbors among these $2d-1$ lines. Each nonzero projection onto a plane gives at least three, and using the spare axis gives one more. A new line contained in just one plane meets all four directions there nonorthogonally. A line contained in the spare axis is already present.

Suppose the first bound of (14) fails. Delete vertices of degree at least four until the maximum degree is at most three. The violation persists. Splitting as in Lemma 1 now yields two families each of induced maximum degree one, so $b\le2d$. The $s=1$ bound gives $b\ge2d$. At $b=2d$, Lemma 1 forces $a=2d+1$. There is a vertex of degree three. Its deletion leaves $2d-1$ lines with exactly $2d-2$ edges, and we just saw that restoring this line costs at least four. This proves the first bound.

For the second bound we need only exclude equality in the first at $b\ge3d-1$. In such equality no vertex has degree above four, by deleting it and applying the first bound. Therefore $4b-6d+2=a\le2b$, forcing $b=3d-1$ and a 4-regular graph.

Choose a largest mutually orthogonal subset $I$ and put $W=V\setminus I$, where $V$ is the family of lines. Every member of $W$ has at least one neighbor in $I$, so the induced graph on $W$ has maximum degree three. Splitting it as in Lemma 1 gives $|W|\le2d$. Hence $|I|$ is either $d$ or $d-1$.

**An orthogonal basis.** Suppose first that $|I|=d$, and use $I$ as the coordinate axes. The $2d-1$ lines in $W$ have at least two nonzero coordinates each, and a total of $4d$ such coordinates since every axis has degree four. At most two of these lines have support size above two. Every axis thus belongs to the support of a line with exactly two coordinates.

Fix such a line $x$ on axes $i,j$, and let $k$ count the lines of $W$ using both $i$ and $j$, including $x$. There are $2(4-k)$ lines using just one of these two axes. They all meet $x$ nonorthogonally. Counting also the two axes themselves gives $k\ge3$.

If $k=3$, the other two lines using both axes are perpendicular to $x$ since its four neighbors are accounted for. Neither can have support $\{i,j\}$. Indeed, if one did, the same count for it would force the third line perpendicular to both, contrary to its use of $i,j$. Thus the other two lines are the only ones of larger support, each using three axes. The fourth line on $i$ must have support $\{i,\ell\}$ for some $\ell\ne j$. Applying the same count to this fourth line forces both larger supports to contain $\ell$ and both lines to be perpendicular to the fourth line. They would be distinct lines in the orthogonal complement of two independent directions within a three-dimensional space, impossible.

Therefore $k=4$ for every line of support two. Whenever $i,j$ occur in such a support, all four lines on $i$ also use $j$, so no other support of size two can contain $i$ without $j$. The axes partition into pairs, contradicting odd $d$.

**One fewer axis.** Suppose $|I|=d-1$. There are $2d$ lines in $W$ and $4(d-1)$ edges between $I$ and $W$. At least four members of $W$ have just one neighbor in $I$. If two of these were orthogonal and had the same neighbor, replacing that neighbor by both gives a larger orthogonal set. If two were orthogonal and had different neighbors, adjoining both to $I$ gives $d+1$ lines of induced maximum degree one, impossible by linear independence.

Thus the lines with just one neighbor in $I$ are pairwise nonorthogonal. There are exactly four, since each has only three remaining neighbors. These four have no neighbors elsewhere in $W$. All other members of $W$ have exactly two neighbors in $I$ by the edge count, hence exactly two among themselves. This leaves $2(d-2)$ lines with $2(d-2)$ edges, perpendicular to a span of dimension at least two. This contradicts the parity assertion of Lemma 1 in dimension $d-2$.

This proves (14).

### From lines to points

On the sphere in odd dimension use the antipodal completion of Lemma 2. For $b$ paired directions, the excess over $8(2b)-22d$ is at least $7(2d-b)$ from $s=1$, and at least $b-2d+8$ from (14). The maximum is at least seven. The excess over $9(2b)-27d$ is at least

$$
 \begin{cases}
  3d-b+8 & b\le3d-2,\\
  3d-b+12 & 3d-1\le b\le3d+1,\\
  7(b-3d) & b\ge3d+2,
 \end{cases}
$$

using (14) in the first two ranges and $s=3$ in the last. Each is at least ten. The even-dimensional spherical bounds follow from Lemma 2.

For arbitrary points apply the deletion argument of §3. Outside the spherical case use Lemma 4. For $L=8,9$ the right sides in (6) are $495(d+2)/26$ and $71(d+2)/3$, respectively. Both are less than $C_Ld+1$ for $d\ge14$. At odd $d\ge15$ the first is less than $22d-6$, and at odd $d\ge17$ the second is less than $27d-9$. Integrality gives the two lower bounds for $e$ in (13).

To attain them use §7 with $h=2$, including the two extra axis points when the dimension is odd. The number of exceptions in the odd case is exactly one plus that for $n-2$ points in dimension $d-1$, giving the corrections seven and ten. This proves Theorem 4.

## 11. Formal statements and reproducibility

The main claims have corresponding Lean 4 statements in the namespace `Erdos1085`. The mathematical argument above is self-contained. Some intermediate proofs in Lean take a different route, especially the small graph cases. The formalization uses Lean and Mathlib 4.36.0.

### Where to check the statements

* In [AllMain.lean](../../Erdos1085/AllMain.lean), `all_exact` gives Theorem 1 in the notation of the extremal function. The theorem `all_maximum` in that file and `spherical_maximum` in `AllSphere.lean` state the unrestricted and spherical maxima using Mathlib definitions. They count ordered pairs, giving twice the number used here.
* In `AllBasic.lean`, `small_exact` gives the values through $2d$. In `BandMain.lean` and `SecondMain.lean`, `band_exact` and `extended_band` cover Theorem 2.
* In `HighBound.lean`, `all_slopes` gives Theorem 3. The threshold average is in `HighTail.lean` and the resulting dimension bound in `HighFinal28.lean`.
* In `GeneralOddEight.lean` and `GeneralOddNine.lean`, `odd_eight_band`, `even_nine_band` and `odd_nine_band` combine the appropriate intervals through Theorem 4.

Run `lake build Erdos1085` from the Lean project root. For supplementary tests run `python3 check.py` from the directory containing this note. The script constructs points by taking quarter-turn orbits of primitive directions $(1,k)$ in each coordinate plane. It checks distances by exact integer dot products before normalization. It also compares (1) with the balanced multipartite expression, verifies the examples and tests the numerical thresholds. The proofs do not depend on these tests.

### Sources and attribution

* Konrad J. Swanepoel, [Unit distances and diameters in Euclidean spaces](https://arxiv.org/abs/0707.0213), Proposition 9 and Corollary 2. See also the [published article](https://doi.org/10.1007/s00454-008-9082-x).
* [Erdős Problem a Day, working report on Problem 1085](https://erdosproblemaday.com/report/1085), 29 July 2026, for the near-simplex range.
* Fernando Moreno Ruiz, [Unit distances among $n$ points in $\mathbb R^d$ for $2d\le n\le(5d-3)/2$](https://github.com/f3rnandomoreno/erdos-1085-unit-distances-finite-band/blob/70a25c8b55710308cba180fa7aa1b57d0aab1f46/paper.tex), 23 December 2026, Theorem 1, Lemma 2 and §6. The present formalization extends his [Lean development](https://github.com/f3rnandomoreno/erdos-1085-unit-distances-finite-band/tree/5b1e0759b69c69567188dbc48ae88612b1838ee4/lean).
* The definitions use the counting conventions in [Google DeepMind's Formal Conjectures, Problem 1085](https://github.com/google-deepmind/formal-conjectures/blob/1888ddd409b7063999cf825847611f92f786f481/FormalConjectures/ErdosProblems/1085.lean). See the [source notices](../../Erdos1085/NOTICE) for the source revisions and license notices.

Angaisb_ is the submitter's public alias. OpenAI Codex agents working under the submitter's direction developed the arguments, drafted the text and prepared the Lean extension. The submitter identified the model as GPT-6.3 Astra. No external peer review is implied.
