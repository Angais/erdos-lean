# How large must a denominator be?

Let $S$ be a finite set of integers in $[N,H]$ with $\sum_{d\in S}1/d=1$.
The height of the expansion is its largest denominator. The following entries
are lower bounds for $|S|$ under the indicated height restrictions.

| $N$ | Height at most $N^2$ | Height at most $N^3$ | Larger ceiling $H$ | Minimum number of terms proved for this ceiling |
|---:|---:|---:|---:|---:|
| 100 | 185 | 183 | 60,000,000 | 181 |
| 300 | 552 | 545 | 5,000,000,000 | 539 |
| 1,000 | 1,823 | 1,802 | 100,000,000,000,000 | 1,780 |

For example, any expansion at cutoff 1,000 with at most 1,779 terms requires
a denominator strictly larger than $10^{14}$. This applies to every such
expansion, including one that attains the unrestricted minimum. A bound on
the number of terms at a given height does not by itself give the same
bound on the unrestricted minimum $k(N)$.

## Argument

Choose integers $N\le B\le H$ and $W>0$. Define $I=[N,B]\cap\mathbb N$ and
$w(d)=BW/d-W$. On $I$ the score is nonnegative, and past $B$ it is negative.
Since the reciprocals in $S$ sum to one,

$$
\sum_{d\in I\triangle S}|w(d)|
 =\sum_{d\in I}w(d)-\sum_{d\in S}w(d)
 =\sum_{d\in I}\frac{BW}{d}-|I|W-BW+|S|W.
$$

We bound the left side from below by assigning one element of the symmetric
difference to each of several primes. The possibility that two or more
primes are assigned the same element matters for large heights.

### A multiple outside the comparison interval

Let $D$ be a positive common multiple of $1,\ldots,a$, and suppose a prime $p$
satisfies $\sum_{i=1}^{a}D/i<p$. If $S$ contains a multiple of $p$, it
contains one at least $p(a+1)$. Indeed, if every such multiple were $pi$
with $i\le a$, their reciprocals would sum to $Z/(pD)$ with
$0<Z\le\sum_{i=1}^a D/i<p$. The remaining reciprocals have a common
denominator $Q$ coprime to $p$, for example their product of denominators.
Clearing $pDQ$ in the unit-sum equation gives $p\mid QZ$, a contradiction.
This is `Erdos295.late_multiple`.

### A bound for simultaneous assignments

Select primes $p\ge M$ whose first multiple $x_p=p\lceil N/p\rceil$
at or beyond $N$ lies in $I$. Require $B<p(a+1)$ and the preceding
inequality for every selected prime. If $x_p$ is missing from $S$, assign
$p$ to $x_p$. Otherwise assign it to a multiple $d\in S$ with
$d\ge p(a+1)>B$. Each assigned element is in $I\triangle S$ and is
divisible by its assigned primes.

Take $M^2>B$ and $M^{r+1}>H$. If an element $d$ receives $s$ distinct
primes, their product divides $d$, so $M^s\le d\le H$ and $s\le r$.
For $s\ge2$ we have $d\ge M^2$, hence $|w(d)|\ge W-BW/M^2$.

Let $C$ be a nonnegative integer with
$rC\le W-(\lfloor BW/M^2\rfloor+1)$. Assign to $p$ the integer charge

$$
c_p=\min\left\{
\left\lfloor\frac{BW}{x_p}\right\rfloor-W,\,
W-\left(\left\lfloor\frac{BW}{p(a+1)}\right\rfloor+1\right),\,
C\right\}.
$$

For a single prime the first two entries cover the two choices of element.
For several primes the sum of their charges is at most $rC\le|w(d)|$.
Summing over the assigned elements therefore gives
$\sum_p c_p\le\sum_{d\in I\triangle S}|w(d)|$. All integer roundings
weaken the lower bound. We obtain

$$
|S|W\ \ge\ T
 = BW+(B+1-N)W+\sum_p c_p
 -\sum_{d=N}^{B}\left(\left\lfloor\frac{BW}{d}\right\rfloor+1\right).
$$

## Exact certificate parameters

All rows use $W=10^7$ and all primes in $[M,B]$. The last column is
$\lceil T/W\rceil$. The proof verifies each listed prime, its first
multiple and the size of the small-cofactor sum. Completeness of the
list is unnecessary for the inequality.

| $N$ | $H$ | $B$ | $M$ | $r$ | $a$ | $D$ | $C$ | Primes | $T$ | Bound |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 10000 | 290 | 101 | 1 | 4 | 12 | 9715714 | 36 | 1843267179 | 185 |
| 100 | 1000000 | 288 | 101 | 2 | 4 | 12 | 4858837 | 36 | 1828130244 | 183 |
| 100 | 60000000 | 286 | 89 | 3 | 4 | 12 | 3212978 | 38 | 1801654016 | 181 |
| 300 | 90000 | 874 | 301 | 1 | 6 | 60 | 9903533 | 88 | 5517779281 | 552 |
| 300 | 27000000 | 866 | 301 | 2 | 6 | 60 | 4952208 | 88 | 5443540825 | 545 |
| 300 | 5000000000 | 849 | 266 | 3 | 6 | 60 | 3293336 | 90 | 5382829329 | 539 |
| 1000 | 1000000 | 2890 | 1001 | 1 | 6 | 60 | 9971157 | 250 | 18221816871 | 1823 |
| 1000 | 1000000000 | 2863 | 1001 | 2 | 6 | 60 | 4985713 | 248 | 18014931404 | 1802 |
| 1000 | 100000000000000 | 2798 | 631 | 4 | 6 | 60 | 2482431 | 293 | 17790089191 | 1780 |

## The largest sum below one at cutoff 100

Among sets of at most 171 integers at least 100 with reciprocal sum strictly
below one, the largest possible sum is attained on
$A=\{100,\ldots,272\}\setminus\{264,271\}$. This is
`Erdos295.maximum_below_one_100`. Its deficit is greater than $1/1{,}700{,}000$.
Combined with the height bound at $H=60{,}000{,}000$, this excludes expansions
of length at most 172. Deleting any denominator above that height would leave
at most 171 reciprocals with a smaller positive deficit. The unrestricted
lower bound is `Erdos295.unrestricted_100` for sets and
`Erdos295.length_100` for strictly increasing sequences.

Lean checks the extremum by branching on inclusion of the next possible
denominator $x$, starting at 100. Put $D=\operatorname{lcm}(100,\ldots,281)$
and $Q=\sum_{d\in A}D/d$. Each branch keeps integer lower and upper bounds
$L,U$ for the partial sum multiplied by $D$. Including $x$ adds
$\lfloor D/x\rfloor$ to $L$ and $\lceil D/x\rceil$ to $U$. Excluding it
leaves both unchanged. Each branch then advances $x$ by one.

With room for at most $m$ further terms, the branch closes when $L\ge D$
or $U+\sum_{j=0}^{m-1}\lceil D/(x+j)\rceil\le Q$. In the second test
the largest available sum is bounded by the consecutive block starting
at $x$. The search starts with $L=U=0$ and $m=171$. The depth limit of
182 controls evaluation only. At the limit the same tests must close
the branch, so there is no restriction on the size of the denominators.

## Reproduction and related work

From the repository root, run `lake env lean -j1 ErdosNotes/P295Height.lean`.
The general statement is `Erdos295.capped_lower`. The nine specializations
are named `Erdos295.bounded_N_H` with the decimal values substituted for
`N` and `H`. For instance, `Erdos295.bounded_1000_100000000000000`
is the final row. The three theorems `Erdos295.forced_height_100`,
`Erdos295.forced_height_300` and `Erdos295.forced_height_1000`
state the largest-ceiling consequences directly for strictly increasing
sequences on `Fin m`. Lean checks the finite inequalities by kernel reduction.

Run `python3 notes/295/check_height.py` for an independent arithmetic
check. It reconstructs the prime bands by a sieve, compares them with
the Lean lists and recomputes all nine rows using integers and exact
rational bounds.

[Tienxion’s reviewed lower bounds](https://github.com/tienxion/ai-erdos/blob/f617fef443d3cdd94d23243f664d4c3b4d990881/erdos295_reviewed_lower_bounds.pdf)
give a harmonic loss identity in equation (8), a prime argument with bounded
cofactors in Section 2 and a shared-prime argument in Section 4.
Jacob Branch's
[finite exclusion for the first harmonic crossing](https://github.com/oakplank/mathematics/blob/0fa3675bbfed2e9a782a3db31e9aafd4e8479165/erdos/295/harmonic-crossing/saturation-range.md)
already uses a three-way minimum for primes with one reference multiple
and a bound of three primes per inserted denominator in a small-range test.
Prime cancellation and harmonic loss also appear in
[The cost of cancelling a prime in a short Egyptian fraction expansion](https://github.com/ClaireBookworm/sci-publications/blob/main/sci/publications/2a/2a75385c99a2fd9b4586b88fc4377c48be8309710d83544fe750cbab7985deb2/README.md).
For the treatment of primes sharing a denominator see
[the quadratic-ceiling analysis](https://github.com/ClaireBookworm/sci-publications/blob/main/sci/publications/2f/2f8df3aba75a4171f3f1a583bf56c1fa525a4cae84493365c65628b7dd7ec813/README.md)
and [Shared prime factors force extra terms below a cubic height](https://sciscape.io/p/3efbf42277f54efbf1cba34aba5ebb88bed58ffa1eef29b9614e93f417493cba).
The contribution here is a finite inequality with an explicit multiplicity
parameter and kernel-checked instances at these cutoffs.
