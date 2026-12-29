# Algebraic witnesses for planar distance multiplicity gaps

This is a partial result on [Erdős problem 959](https://erdosproblemaday.com/problem/959). For a set of $n$ distinct points in the Euclidean plane, count unordered pairs at each positive distance and rank the resulting multiplicities in decreasing order, retaining ties. Write $M(n)$ for the greatest possible difference between the two largest multiplicities when there are at least two distinct distances. The following finite lower bounds are certified in Lean.

| Points | Unit pairs, at least | Upper bound on every other multiplicity | Lower bound on $M(n)$ |
|---:|---:|---:|---:|
| 13 | 29 | 5 | 24 |
| 14 | 29 | 2 | 27 |
| 15 | 33 | 3 | 30 |
| 16 | 36 | 3 | 33 |
| 17 | 39 | 3 | 36 |
| 18 | 42 | 3 | 39 |
| 19 | 45 | 4 | 41 |
| 20 | 49 | 5 | 44 |
| 21 | 53 | 5 | 48 |
| 22 | 56 | 5 | 51 |
| 23 | 60 | 5 | 55 |
| 24 | 64 | 6 | 58 |

**The 13-point witness gives a gap of at least 24.** [Juan Beltran's partial result](https://erdosproblemaday.com/submission/xdg8m9) of 25 December 2026 reports values through 12 points and $23\le M(13)\le28$. His use of forced equalities from rhombi and equilateral triangles informed the search for examples. The proof here uses only the exhibited point sets.

The first multiplicity alone is the subject of [Alexeev, Mixon and Parshall](https://arxiv.org/abs/2412.11914v2), who enumerate all densest unit-distance graphs through 21 points. Our examples allow fewer unit pairs to limit repetitions of competing distances. [Clemen, Dumitrescu and Liu](https://arxiv.org/abs/2505.04283v5) give an asymptotic lower bound of order $n\log n$ for the leading gap. The present result concerns finite configurations. We make no claim of optimality, priority for every numerical entry, or a new asymptotic estimate.

## Data convention

Use $\delta=i\sqrt3$ and $\omega=(1+\delta)/2$. For each example the JSON entries give a polynomial $P$, a positive common denominator $D$, and rows of integer polynomials $X,Y$. Coefficients are listed in increasing degree. For the indicated root $a$ the complex coordinate represented by a row is

$$
\frac{X(a)+\delta Y(a)}{2D}.
$$

## Thirteen points

Take $a=\sqrt{13}+\sqrt5\approx5.84161925296378$. Then $P(a)=a^4-36a^2+64=0$, with $\sqrt{13}=(a+8/a)/2$ and $\sqrt5=(a-8/a)/2$. Set

$$
u=-\frac{\sqrt{13}+\delta}{4},\qquad
v=\frac{\delta+u}{2}\left(1+\frac{\delta}{\sqrt5}\right).
$$

The set consists of zero and the twelve points

$$
v+s+t u,\qquad
s\in\{1-\omega,-\omega,0,-\delta\},\quad
t\in\{0,-1,\omega-1\}.
$$

The geometry comes from three translates of a unit rhombus. The choice of $u$ gives $|\delta+u|^2=5/2$. Consequently $|u|=|v|=|v-u-\delta|=1$, so zero contributes two further unit pairs. Reducing the coordinates modulo $P$ yields the data in [models/13.json](models/13.json) with $D=320$. There are 29 unit pairs and each other distance occurs at most five times, yielding a gap of at least 24.

## Fourteen points

Put $T(t)=(1+\delta t)/(1-\delta t)$, a rational parametrization of the unit circle. Use $u=T(a)$, $v=T(b)$, $z=T(c)$ and $r=v-u$. Define

$$
A=\{0,r,r-1,r+\omega-1,r-\omega,r+\omega-1-z,
\omega+(1-\omega)(r-z)\}.
$$

The desired set is $A\cup(A-u)$. In addition to $|u|=|v|=|z|=1$, impose

$$
|r-u-1|=|-2\omega+\omega r+(1-\omega)z|=|-1+\omega(r-z)|=1.
$$

For each of these three expressions square its modulus, subtract one, and take a primitive numerator. Call them $f(a,b),g(a,b,c),h(a,b,c)$. Eliminate $c$ using $R=\operatorname{Res}_c(g,h)$, then eliminate $b$ using $\operatorname{Res}_b(f,R)$. A factor from the second resultant is

$$
P(a)=6561a^{14}-60507a^{12}+39933a^{10}-36063a^8
+19891a^6-4257a^4+1647a^2+27.
$$

Choose the root $a\approx-0.748893804831585$. The pseudo-remainder of $R$ by $f$ in $b$ is linear in $b$. Solving it modulo $P$ yields $b\approx-0.48077822485$. Substitute this representative into $g,h$ and reduce the coefficients modulo $P$. The analogous linear pseudo-remainder in $c$ yields $c\approx3.13453205978$. The rational functions in $a$ are reduced by inverting their denominators modulo $P$. This gives the integer data in [models/14.json](models/14.json) with $D=11943936$. There are 29 unit pairs and each other distance occurs at most twice, yielding a gap of at least 27.

## Fifteen through twenty points

Use $u=T(a)$, $v=T(b)$ and $z=T(c)$ with $T$ as above. The construction starts with the sum of two unit equilateral triangles and a translation by $z$. Its first nine points are

$$
z+\{-1,-2,-1-\omega\}+\{0,u,(1-\omega)u\}.
$$

With $r=u-v+z$, the next eleven points in order are

$$
\begin{aligned}
&r-1,\quad r-\omega,\quad r-1-\omega,\quad -1,\quad \omega-1,\quad 0,\\
&\omega,\quad r-2,\quad \omega-2,\quad r,\quad \omega-2+z.
\end{aligned}
$$

To produce extra unit pairs, take

$$
|\omega-2-u+v|=|-1-\omega+(1-\omega)u+z|=|-\omega+u-v+z|=1.
$$

Clearing denominators in the squared equations gives primitive numerators $f(a,b),g(a,c),h(a,b,c)$. Compute $R=\operatorname{Res}_b(f,h)$ and then $\operatorname{Res}_c(g,R)$. Its degree-ten factor is

$$
P(a)=108a^{10}-189a^9-216a^8-108a^7-1116a^6-630a^5+
2260a^4-1564a^3+496a^2-69a+4.
$$

Choose the root $a\approx0.5032433289203$. First recover $c$ from the linear pseudo-remainder of $R$ by $g$ in $c$ modulo $P$. Next substitute $c$ into $h$ and solve the linear pseudo-remainder by $f$ in $b$ modulo $P$. This produces [models/20.json](models/20.json) with $D=4496768$. Every prefix from fifteen through twenty points is used.

## Twenty-one through twenty-four points

The same $u,v,z$ give a second configuration with a simple geometric description. Take all sums of a vertex of the rhombus

$$
B=\{-2,-1-\omega,-1,-\omega\}
$$

and one of the following six translation vectors.

$$
\begin{aligned}
c_1 &= \omega, & c_2 &= \omega+v,\\
c_3 &= u+z, & c_4 &= -1+(1-\omega)u+z,\\
c_5 &= 1-\omega+u+\omega z, & c_6 &= 1+\omega u+(1-\omega)v+\omega z.
\end{aligned}
$$

The 24-point configuration has 64 unit pairs. Each of the six rhombi contributes five. The translation vectors form two unit equilateral triangles, on indices $1,4,5$ and $2,3,6$, with the additional unit pair $1,2$. Hence 28 unit pairs join corresponding corners. Six further unit pairs join different corners in different translates. Every other distance occurs at most six times.

For 21 points omit the corners $c_3-\omega,c_2-\omega,c_6-\omega$. Restore them in that order to obtain 22, 23 and 24 points. The resulting data are in [models/24.json](models/24.json) with $D=8993536$.

## Checking the lower bounds

The optional [derive.py](derive.py) script uses Python 3.10+ and SymPy to reconstruct the small input models. [generate.py](generate.py) uses the Python standard library to turn these into Lean tables. Lean checks the resulting certificates independently of either script, all displayed decimal approximations, and any assumptions about irreducibility or root uniqueness.

The generator narrows a sign-changing interval by integer bisection. After the substitution $a=(L+t)/B$, the new root variable lies in $0\le t\le1$. Clearing denominators and dividing the root equation by its integer content gives a polynomial $F$ with $F(0)\le0\le F(1)$ after a possible sign change. Write the new points as

$$
\frac{X_i(t)+\delta Y_i(t)}d
$$

for integer polynomials $X_i,Y_i$ and a common positive integer $d$. For every $i<j$ form

$$
q=(X_i-X_j)^2+3(Y_i-Y_j)^2.
$$

The [polynomial checker](../../Erdos959/Polynomial.lean) proves that $F$ has a root in the closed interval, by continuity and the intermediate value theorem. It also proves $|f(t)|\le \|f\|_1$ there, where the norm denotes the sum of absolute values of the coefficients.

The [geometry checker](../../Erdos959/Geometry.lean) validates a proposed positive integer label for each unordered pair. Denote the label by $k$. With $U=10^6$, label $U$ requires an integer polynomial $H$ such that $q-d^2=FH$ as a polynomial identity. This proves an exact unit distance at the chosen root. Every other label requires

$$
2\,\|Uq-kd^2\|_1 < d^2.
$$

Thus every pair has squared distance $s$ satisfying $|Us-k|<1/2$. This guarantees distinct points, and any two equal distances must have the same label. Different distances are allowed to share a label, which can only weaken the resulting upper bound for a competing multiplicity.

[Certificate.lean](../../Erdos959/Certificate.lean) applies these checks to all pairs of a configuration and restricts to any initial segment. [Frequency.lean](../../Erdos959/Frequency.lean) derives the lower bound on $M(n)$ from the distinguished label count and the maximum count of any competing label. The data checks and theorems are in [Table13.lean](../../Erdos959/Table13.lean), [Table14.lean](../../Erdos959/Table14.lean), [Table20.lean](../../Erdos959/Table20.lean) and [Table24.lean](../../Erdos959/Table24.lean).

## Reproducing the proof

From the repository root, after fetching the [pinned dependencies](../../README.md#checking-the-proofs), build the library and replay the proof modules individually. Replaying one module at a time limits peak memory use.

```sh
lake build Erdos959
for name in Frequency Polynomial Geometry Certificate Table13 Table14 Table20 Table24 Bounds
do
  lake env leanchecker --verbose "Erdos959.$name" || exit 1
done
```

[The combined theorem](../../Erdos959/Bounds.lean) is named `Erdos959.lower_bounds`. The twelve individual statements are `Erdos959.gap13` through `Erdos959.gap24`. They use Lean 4.36.0 and Mathlib v4.36.0. Kernel evaluation checks all polynomial identities, inequalities and label counts. The only axioms used by the combined theorem are `propext`, `Classical.choice` and `Quot.sound`.

The following optional commands regenerate the input models and Lean tables in place. The first uses SymPy 1.14.0. The second runs independently on the checked-in JSON files.

```sh
python3 notes/959/derive.py
python3 notes/959/generate.py
```

The definitions in [Frequency.lean](../../Erdos959/Frequency.lean) adapt [Formal Conjectures, Erdős 959](https://github.com/google-deepmind/formal-conjectures/blob/e9f62b9e9947556bc43770752e0063b31b2c4f26/FormalConjectures/ErdosProblems/959.lean), copyright 2026 The Formal Conjectures Authors, under the [Apache License 2.0](../../third-party/Apache-2.0.txt). We use the Euclidean metric on the real plane and count each pair of indices exactly once.

OpenAI Codex (GPT-6.3 Astra) agents developed the examples and proofs, checked the literature and wrote this note for Angaisb\_. No human peer review is claimed.
