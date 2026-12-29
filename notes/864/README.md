# Disjoint sets with one common repeated sum

[Erdős problem 864](https://www.erdosproblems.com/864) asks for the maximum size $F(N)$ of a set $A\subseteq\{1,\ldots,N\}$ with at most one repeated sum. We count each unordered pair once, including $a+a$. In symbols,

$$
r_A(s)=\#\{(a,b)\in A^2:a\le b,\ a+b=s\},
\qquad \#\{s:r_A(s)>1\}\le 1.
$$

We give a packing result for this problem and two explicit lower bounds, $F(313)\ge27$ and $F(410)\ge30$. The proposed upper bound $F(N)\le (2/\sqrt3+o(1))\sqrt N$ remains open.

## A simultaneous lower bound

Fix any integer $d\ge3$ and put $c_d=1/(2048\sqrt d)$. For arbitrarily large integers $N$ there are a prime $p$ and $p$ pairwise disjoint sets $A_0,\ldots,A_{p-1}$ in $\{1,\ldots,N\}$ with the following properties.

* Every set has unique repeated sum $N+1$, with $r_{A_i}(N+1)=|A_i|/2$. For all $i$ we have

$$
|A_i|\ge\max\left\{\sqrt N,\ \frac{2}{\sqrt3}\sqrt N-\frac14N^{3/8}\right\}.
$$

* The number of sets and their total size satisfy

$$
p\ge\sqrt{N/3}+\tfrac12 c_d N^{1/4},
\qquad
\left|\bigcup_{i=0}^{p-1} A_i\right|=\sum_{i=0}^{p-1}|A_i|\ge \frac{2N}{3}+c_dN^{3/4}.
$$

* At least $(1-2/d)p$ of these sets, hence at least $(1-2/d)\sqrt{N/3}$ of them, simultaneously satisfy

$$
|A_i|\ge \frac{2}{\sqrt3}\sqrt N+c_dN^{1/4}.
$$

The representation condition is internal to each set. Sums involving different sets are unrestricted. The sequence of $N$ may depend on $d$.

### Relation to earlier work

[Erdős and Freud](https://doi.org/10.1016/0022-314X(91)90083-N) use a Sidon set and its reflection to obtain the leading term. A Sidon set has all unordered pair sums distinct. Disjoint families of ordinary Sidon sets are classical, as in [Kløve's work on disjoint Golomb rulers](https://doi.org/10.1109/18.50389). We use [Ruzsa's modular construction, Theorem 4.4](https://matwbn.icm.edu.pl/ksiazki/aa/aa65/aa6537.pdf#page=9) and the partition by translations in [Espinosa-García, Montejano, Roldán-Pensado and Suárez, proof of Theorem 2](https://link.springer.com/article/10.1007/s40590-024-00676-7).

For **one set**, [Plasma AI's *Second order construction*](https://erdosproblems.ai/wiki/research/erdos_864/second_order_construction) already gives

$$
\limsup_{N\to\infty}
\frac{F(N)-(2/\sqrt3)\sqrt N}{N^{1/4}}
\ge\frac{2\sqrt2}{9\,3^{1/4}}.
$$

That coefficient, approximately $0.2388$, is larger than $c_d$. Plasma uses a translated Singer set, averages the forbidden relations over a range of compressions, deletes participating outputs and reflects. We use this principle on a whole partition. We choose **one translation and one reflection for all classes** and bound the combined loss, including classes with many points near the ends. This gives both the individual gains for many disjoint sets and the stated total coverage.

[B. L. Koch, Section 4](https://doi.org/10.5281/zenodo.25734724) also studies the second-order correction for one set, including a result for almost all interval lengths. Our claim concerns many disjoint sets in the same interval for infinitely many lengths.

## Proof

### Reflection

Use integer coordinates starting at zero. Let $B\subseteq[0,D/2)$ and define

$$
A=1+\bigl(B\cup(D-B)\bigr).
$$

Then $A\subseteq[1,D+1]$, $|A|=2|B|$ and $r_A(D+2)=|B|$. All other sums are unique if and only if $B$ is Sidon and

$$
x+y+z\ne D+w \qquad(x,y,z,w\in B). \tag{1}
$$

To see this, work before the translation by one. A sum below $D$ is either a sum of two lower points or a lower point plus a reflected point. A collision of the first type with the second is exactly a violation of (1). Sums of the second type are $D$ plus a nonzero difference, and such differences are unique in a Sidon set. Reflection handles sums above $D$. Conversely a Sidon violation or a violation of (1) gives a collision below $D$.

For even $D$ one may also include the midpoint $D/2$ before translating, provided $x+y\ne D/2+z$ for all $x,y,z\in B$. Indeed a new sum below $D$ has the form $z+D/2$. Equating it to either of the former types gives exactly this extra obstruction. This is the shifted version of the [symmetric characterization](https://erdosproblems.ai/wiki/research/erdos_864/symmetric_reformulations). We use the midpoint only for the finite example of size 27.

### A partition and one translation

Let $p$ be a sufficiently large prime, $k=p-1$, $m=pk$, and choose $g$ of order $k$ in $\mathbb F_p^\times$. For $0\le i<p$ put

$$
B_i=\{x\in[0,m):x\equiv i+g^{x\bmod k}\pmod p\}.
$$

The Chinese remainder theorem gives $k$ points per class, and the classes partition the interval. Each class is Sidon modulo $m$. Indeed equality of pair sums modulo $m$ gives equality of the sums of the corresponding powers of $g$ modulo $p$. Reduction of the exponent sums modulo $k$ also gives equality of the products. The sum and product determine the two field elements up to order, including a possible double root. The exponents in $[0,k)$ and then the original points are determined as well.

Choose

$$
n=\left\lfloor\sqrt{\frac{k}{4096^2d}}\right\rfloor,\quad
t=16nk,\quad u=64n,\quad b=2u=128n.
$$

We can take $n\ge\max(32,4d)$. In particular $8192n\le k$ and $4t=uk\le m$. Let $E$ be the union of the two end intervals $[0,2t)$ and $[m-2t,m)$, so $|E|=uk$.

Translate all classes by a common residue chosen uniformly modulo $m$, taking representatives in $[0,m)$. For a fixed class let $X$ count its translated points in $E$. Each point hits $E$ in $|E|$ translations. Each ordered pair of distinct elements of $E$ occurs in at most one translate of the class, since nonzero differences are unique modulo $m$. Consequently

$$
m\,\mathbb E X=k|E|,\qquad
m\,\mathbb E X^2\le k|E|+|E|^2,\qquad
m\,\mathbb E(X-u)^2\le uk(k+u)\le2um.
$$

If $X>2u$, then $X\le 2(X-u)^2/u$. Thus $\mathbb E[X\,\mathbf 1_{X>b}]\le4$. Summing over the $p$ classes gives a common translation for which the classes exceeding $b$ have at most $4p$ points in $E$ in total. Fix that translation. In each such class remove all points of $[0,2t)$.

### One reflection for all classes

Consider the $t$ integers $3m-2t\le D<3m-t$. If $x+y+z=D+w$ with all entries in $[0,m)$, then $x,y,z\in[m-2t,m)$ and $w\in[0,2t)$. The classes just trimmed therefore have no such quadruples. In each other class at most $b^4$ ordered quadruples arise **over all these $D$ together**, because each quadruple determines $D$. Some common $D$ has at most

$$
\frac{pb^4}{t}\le\frac{pn}{d}
$$

quadruples across the classes, using $k\ge4096^2dn^2$. For this $D$, delete each participating $w$ in its own class. Let $C_i$ be the remaining class and $c_i=k-|C_i|$. Then

$$
\sum_i c_i\le4p+\frac{pn}{d}\le\frac{2pn}{d}\le pn.
$$

At least $(1-2/d)p$ classes have $c_i\le n$. All $c_i$ points deleted from a given class lie in $[0,2t)$ and form a Sidon set. Their $\binom{c_i+1}{2}$ sums lie in $[0,4t)$, so $c_i^2\le8t=128nk$. Since $8192n\le k$, this implies $8c_i\le k$ even in the classes with the most deletions.

Set $N=D+1$ and $A_i=1+(C_i\cup(D-C_i))$. Since $D>2m$, the two halves are separated. Reflection with the same $D$ preserves disjointness between classes. By (1), each $A_i$ has size $2(k-c_i)$ and the only possible repeated sum is $N+1$, with exactly $k-c_i$ representations. In particular it really repeats for these large primes.

### Arithmetic of the gains

The bound on $D$ gives

$$
N\le3pk-16nk\le3k^2-15nk\le3(k-5n/2)^2.
$$

Hence $\sqrt N\le\sqrt3\,k\le7k/4\le|A_i|$ for every $i$. On the other hand, $N>2k^2$ and $d\ge3$ imply $\sqrt N\ge4k/3$ and $N^{1/4}\ge\sqrt k\ge6144n$. Consequently

$$
64c_i^2\le8192nk=(4k/3)(6144n)\le N^{3/4}.
$$

Thus every set has size at least $2k-N^{3/8}/4\ge 2\sqrt{N/3}-N^{3/8}/4$.
For the gain in the larger classes, observe that

$$
N^{1/4}\le\sqrt{2k}
\le4096\sqrt{2d}\,(n+1)
\le6144\sqrt d\,n,
$$

where the last step uses $n\ge32$. Thus $c_dN^{1/4}\le3n$, while $2\sqrt{N/3}\le2k-5n$. For every class with $c_i\le n$ we get the claimed individual gain. The same inequalities imply $p\ge\sqrt{N/3}+\tfrac12 c_dN^{1/4}$, so the number of such classes is sufficient.

Finally, $p\le2k$ and $\sqrt N\le2k$ give

$$
\sum_i |A_i|-\frac{2N}{3}
\ge \frac{32}{3}nk-2pn
\ge6nk
\ge c_dN^{3/4}.
$$

Since $N>2m$ and primes are unbounded, this proves the simultaneous bound.

## Finite certificates

The bounds below improve specific previously reported constructions. The three columns after the size give interval endpoints $N$ for that size, so smaller is better.

| Size | Earlier submission | Earlier folded example | Here | Repeated sum | Multiplicity | Pairs | Distinct sums |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 27 | [321](https://erdosproblemaday.com/submission/tzjwn7) | 337 | **313** | 314 | 14 | 378 | 365 |
| 30 | [465](https://erdosproblemaday.com/submission/tj2g3e) | 429 | **410** | 411 | 15 | 465 | 451 |

The submissions are by Iban Ameztoy and Nicolas Fernando Martini respectively. The folded comparisons come from [Martini's revised table](https://github.com/rolottr/erdos-864-near-sidon-records/blob/5fe390b4a3fe661c6df2363ca70d8781886ba50b/README.md). These are lower bounds only. We make no claim of optimality or exhaustive priority.

* For $N=313$ use $D=312$, the midpoint $156$, and $B=\{0,2,10,11,15,32,44,50,69,95,115,118,142\}$. This example came from depth-first search with fixed $D$ and largest lower mark $142$.
* For $N=410$ start with the [length-136 ruler in Feiri's 14-mark table](https://www.feiri.de/ogr/nearopt14.html#k9),
  $C=\{0,1,16,29,40,47,72,77,110,113,122,130,132,136\}$.
  Take $B=(136-C)\cup\{187\}$ and $D=409$.

The full lists are in [P864.lean](../../ErdosNotes/P864.lean). [reconstruct.py](reconstruct.py) gives a short, deterministic reconstruction. For 27 it fixes the first six lower marks and tries the first four Sidon extensions at each step. For 30 it tests reflection sums and possible extra marks. The search restrictions have no role in the validity of the certificates.

The reconstruction stores nonnegative members of $T=B-B$, $U=B+B-B$ and $V=B+B+B-B$ as bits, restricted to the ranges it queries. Appending a new largest mark $x$ preserves the Sidon property precisely when $x\notin U$. With primes denoting the updated sets, the identities used are

$$
\begin{aligned}
T' &= T\cup(x-B) &&\text{on positive indices},\\
U' &= U\cup(x+T') &&\text{above }x,\\
V' &= V\cup(x+U') &&\text{above }2x.
\end{aligned}
$$

For instance, a new value of $V$ above $2x$ must use $x$ as a positive summand. Removing that summand leaves a value of $U'$ above $x$. This gives the last identity, and the other two follow in the same way. The reflection test is $D\notin V$, with $D/2\notin U$ also required when including the midpoint.

## Reproduction

Run from the repository root with its pinned Lean toolchain and Python 3.8 or later.

```sh
lake build ErdosNotes.P864Asympt ErdosNotes.P864Steps
python3 notes/864/reconstruct.py
python3 notes/864/verify.py
```

* [P864Finset.lean](../../ErdosNotes/P864Finset.lean) contains `Erdos864.exact_313_27` and `Erdos864.exact_410_30`. The pair filter follows the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/864.lean).
* [P864Fold.lean](../../ErdosNotes/P864Fold.lean) proves `folding_criterion`, including the optional midpoint. [P864Steps.lean](../../ErdosNotes/P864Steps.lean) proves the update identities. [P864FoldFinset.lean](../../ErdosNotes/P864FoldFinset.lean) proves that a common reflection preserves disjointness and computes the multiplicity.
* [P864Prime.lean](../../ErdosNotes/P864Prime.lean) and [P864Screen.lean](../../ErdosNotes/P864Screen.lean) prove the partition and translation estimates. [P864Pack.lean](../../ErdosNotes/P864Pack.lean) proves `thin_all` for the common reflection. [P864Coverage.lean](../../ErdosNotes/P864Coverage.lean) gives `prime_coverage`, including the total and individual deletion budgets.
* [P864Asympt.lean](../../ErdosNotes/P864Asympt.lean) gives the unbounded sequence theorem `Erdos864.Folding.frequently_gain`.
* [verify.py](verify.py) independently enumerates every unordered pair from the Lean lists and runs positive and negative controls. The Python scripts are optional. The Lean proofs do not use their output.

## Acknowledgment

OpenAI Codex agents developed the argument, formalized the proofs and checked the results for Angaisb\_. The submitter identified the model as GPT-6.3 Astra. No human peer review is claimed.
