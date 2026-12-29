# A lower bound of 7/11 for the linear coefficient in Erdős problem 1183

**Angaisb_ · 29 December 2026 · Computer-assisted partial result**

Let $f(n)$ be the largest integer $m$ such that every red–blue colouring of $2^{[n]}$ admits a monochromatic family of at least $m$ sets closed under both binary union and binary intersection. The empty subset of $[n]$ is among the sets being coloured. This is [part I of Erdős problem 1183](https://erdosproblemaday.com/problem/1183).

**Theorem.** For every nonnegative integer $n$,

$$
14(n+1)\le 22 f(n)+3N,
\qquad N=\operatorname{need}(64,64).
$$

In particular, $\liminf_{n\to\infty} f(n)/n\ge 7/11$. The constant $N$ is an enormous iterated Ramsey bound defined below. We also show that for every $\varepsilon>0$ and all sufficiently large $n$, one colour admits every exact integer size up to $(7/11-\varepsilon)n$. The order of growth of $f(n)$ remains open.

[Ali Uyar](https://doi.org/10.5281/zenodo.25228116) obtained $53/88$ by using binary words for rank colourings and transferring a finite prefix estimate by Ramsey theory. [Nicolás Fernando Martini](https://erdosproblemaday.com/submission/vxzmxe) obtained $611/1000$ in a Lean formalization. We use this framework, account for the shared boundary directly in the stopping criterion, and allow a join to insert a set obtained from a coatom on one side and an atom on the other. For a six-rank example, the new construction certifies eight members where the three original rules certify at most seven. Our estimate concerns simultaneous closure under both operations. For the separate union-only problem see [Bhattacharjee, Mandal and Bhattacharya](https://arxiv.org/abs/2610.02833).

## 1. A join that inserts one more set

Call a family on $U$ *bounded* here if it contains both $\varnothing$ and $U$. In a bounded sublattice an **atom** is a minimal nonempty member, and a **coatom** is a maximal proper member.

Let $L,R$ be bounded sublattices on **disjoint, nonempty** ground sets $U,V$. Choose an atom $A_L$ and a coatom $C_L$ of $L$, and similarly $A_R,C_R$ of $R$. Form the usual joined family

$$
J=L\cup\{U\cup Y:Y\in R\}.
$$

It has $|L|+|R|-1$ members. The only overlap is $U$, and members from different pieces are comparable. We may also add

$$
X=C_L\cup A_R.
$$

This set contains an element of $V$ and omits an element of $U$, so it is new. For $Z\in L$, its meet with $X$ is $Z\cap C_L\in L$. Its join with $X$ is either $X$ or $U\cup A_R$, since $C_L$ is a coatom. For $Y\in R$, the join of $U\cup Y$ with $X$ belongs to the upper piece, while their meet is either $C_L$ or $X$ since $A_R$ is an atom. This proves closure. The old $A_L$ remains an atom and $U\cup C_R$ remains a coatom even after insertion. Indeed $X$ cannot be contained in $A_L$ or contain $U\cup C_R$.

We record the width $w=|U|$, atom size $a=|A_L|$, coatom deficit $b=|U\setminus C_L|$, family size $s$, and set of ranks $T$. Our bounded recipes are as follows.

* An edge of width $d\ge1$ has just the bottom and top, with $a=b=d$ and $T=\{0,d\}$.
* Doubling by a fresh block of $d\ge1$ points takes each set with and without that entire block. Its width becomes $w+d$, its size $2s$, and its ranks $T\cup(T+d)$. The block itself is an atom and the old top a coatom, so $a=b=d$.
* Joining left and right adds their widths, keeps $a_L$ and $b_R$, and has ranks $T_L\cup(w_L+T_R)$. With the extra set, also include rank $w_L-b_L+a_R$. Its size is $s_L+s_R-1$ without the insertion and $s_L+s_R$ with it.

For example, join four edges of widths $1,1,3,3$ from left to right, inserting at each join. The chain ranks are $0,1,2,5,8$, and the three extra sets have ranks $1,4,5$. This gives eight sets using the six ranks $\{0,1,2,4,5,8\}$. A recipe need only have all its ranks allowed. Multiple sets of the same rank are permitted.

The gap in this example is strict for the scores in the certificate. For the mask $311=2^0+2^1+2^2+2^4+2^5+2^8$, joining a chain at rank 1 to a chain doubled by 3 gives score seven. The file [Separation.lean](Separation.lean) checks a table of upper bounds on the 19 masks reached recursively from 311. Each entry dominates the chain score, the sum of the two scores at every cut after charging the merge, and the score from each doubling. Cuts and shifts of nine or more have an empty upper mask. Structural induction therefore bounds every score from the three elementary rules by seven on mask 311. The extra set at each of the three joins above increases the achievable score to eight. This comparison concerns the recipe scores only.

## 2. A finite lemma on binary words

For each binary word $w$ of length 65 there exists a prefix of length $2\le \ell\le65$ with the following property. Write $T_i=\{j<\ell:w_j=i\}$ for $i\in\{0,1\}$, indexing ranks from zero. On $\ell-1$ points there are sublattices $F_i$ with ranks in $T_i$ such that

$$
11\big(|F_0|+|F_1|-1\big)\ \ge\ 14(\ell-1). \tag{1}
$$

The empty family is allowed for one colour. The computational proof uses a full binary tree. At a node of word length $\ell$ we either give two witnessing recipes satisfying (1) or branch on the next letter in both ways. By swapping the colours it suffices to start at the prefix $0$.

Here are the additional rules, valid on an arbitrary allowed rank set $T$. For $T\ne\varnothing$ they yield families on $\max T$ points, which can always be embedded into a larger ground set by leaving unused coordinates.

* A prefix chain gives one member at each rank of $T$, and the empty family if $T$ is empty.
* At $j\in T$, join families constructed for $T\cap[0,j]$ and $\{t-j:t\in T,\ t\ge j\}$. On the upper side adjoin the full first $j$ points to every member, using fresh points for the rest. The two sides overlap in at most one set, so the sum of their sizes minus one is a lower bound. Members from different sides are comparable.
* For $d>0$, construct a family on the allowed ranks $T\cap(T-d)$ and double it by a fresh block of $d$ points. This doubles the size, including when the base family is empty.
* A bounded construction from Section 1 may be shifted up by $h\ge0$ by adjoining the same $h$ fresh points to every set. Check that every shifted rank belongs to $T$.

The proof tree has **304,755 leaves** and 304,754 internal nodes after fixing the first letter. Its longest word has 65 letters. There are 123,723 leaves that use the bounded recipes, and 16,835 leaves where the certified sizes give equality in (1). The search uses dynamic programming to produce candidates. The proof checks the exhibited recipes only, so the search need not be optimal. In the formal checker the depth bound, coverage and inequalities are all consequences of the recursive certificate predicates. A separate Python audit verifies that the dyadic intervals for the prefixes partition all $2^{64}$ possibilities for the remaining letters.

## 3. Transfer to arbitrary colourings

Let $N$ be large enough that any colouring of the subsets of an $N$-point set contains 64 points on whose subsets the colour depends only on cardinality. One explicit choice follows from repeated finite Ramsey selection. For completeness, put $R_0(t)=t$. For $s\ge0$ define $R_{s+1}(t)$ for $t\ge1$ by iterating $x\mapsto 1+R_s(x)$ from $0$ a total of $2t-1$ times, and put $R_{s+1}(0)=0$. This bounds the two-colour Ramsey number for $(s+1)$-sets. Choose a point and thin the remaining pool so that every further $s$-set with that point has the same colour. Repeat to obtain $2t-1$ points with labels. Any $t$ with the same label suffice, as the first point in any $(s+1)$-set determines its colour. A vacuous step may be assigned either label. Define $\operatorname{need}(0,k)=k$ and $\operatorname{need}(j+1,k)=R_{j+1}(\operatorname{need}(j,k))$. Thinning in descending order of subset sizes shows that $N=\operatorname{need}(64,64)$ suffices.

Start from the empty base $B$. While the unused pool $[n]\setminus B$ has at least $N$ points, apply this selection to the colouring $Y\mapsto c(B\cup Y)$ on unused points. The resulting 64 points give a binary word of length 65. Take a prefix and families as in (1) on the first $\ell-1$ selected points, adjoin $B$ to every set in both families, then enlarge $B$ by exactly those $\ell-1$ points. Unused selected points return to the pool.

For each colour, take the union of its families over all rounds. This is a sublattice because every earlier member is contained in every later member. At a boundary, the only possible common set is the new base. It can have only one colour, so the paired count loses at most one. Each round therefore adds at least $14(\ell-1)/11$ to the paired count, by (1). There are $q<N$ points left over. Include a maximal chain through the remaining coordinates above the final base, splitting its $q+1$ sets by colour. Within each part, every two sets are comparable. The same boundary argument applies, so one may start the count with this final chain and charge each of the preceding rounds one shared member. The total paired size is at least

$$
\frac{14}{11}(n-q)+q+1.
$$

The larger family has at least half the total. Multiplying by $22$ gives $22 f(n)\ge14n+11-3q\ge14(n+1)-3N$, as claimed.

## 4. Prescribing an exact size

The same coefficient holds if we specify the size of the sublattice. For every $\varepsilon>0$ and all sufficiently large $n$, every colouring admits a single colour that contains a sublattice of **each** size $m\le (7/11-\varepsilon)n$. The family may depend on $m$.

To see this, fix the larger of the two families from the construction and write $G$ for it. In this colour, each nonterminal piece contains at most $M=2^{71}$ sets, using the formal checker's uniform 72-rank bound. The last piece is part of a chain. Every member of a piece is contained in every member of every later piece.

It suffices to realize any $m$ with $m+M^2\le |G|$. Take whole pieces from the beginning until the next nonterminal piece would overshoot $m$, or until the final chain is reached. Stop upon attaining exactly $m$. If the final chain is reached first, take exactly as many of its new sets as needed. Otherwise the deficit $r$ satisfies $0<r<M$. Group all remaining distinct sets by the first remaining piece in which they occur, excluding those already selected, and split the terminal chain into singleton groups. Each group has at most $M$ members, and at least $M^2+r$ distinct sets remain. Thus at least $r$ groups are nonempty. Take one set from each of $r$ different groups. These sets are comparable with one another and contain every set already selected, so closure is preserved.

The bound on $|G|$ absorbs the fixed loss $M^2$ for all sufficiently large $n$. This proves the claimed exact-size version. The uniform integer form in `Erdos1183.Upstream.prescribed_sizes` guarantees the same conclusion for all $m$ such that

$$
22(m+2^{142})+3N\le 14(n+1)+21.
$$

The term $21$ accounts for rounding $|G|$ up to an integer. The asymptotic theorem is `Erdos1183.Upstream.eventually_prescribed_sizes`.

## 5. Verification

Run the following commands at the repository root with its pinned Lean toolchain. The build checks the proof using the committed Lean sources. The Python helper limits concurrent builds. With enough memory, the equivalent Lean-only command is `lake build Erdos1183`.

```sh
python3 scripts/build1183.py --batch 2
lake env lean notes/1183/Controls.lean
lake env lean notes/1183/Separation.lean
```

The main statements in [LowerBoundCert.lean](../../Erdos1183/LowerBoundCert.lean) are `Erdos1183.Upstream.f_lower_bound`, `f_lower_bound_real` and `f_lower_bound_eventually` in the same namespace. The last statement gives the eventual bound $(7/11-\varepsilon)n\le f(n)$ for every $\varepsilon>0$. The file prints the axioms of these three statements and both prescribed-size results. [Controls.lean](Controls.lean) checks examples where the checker should accept or reject a proposed witness.

The 131 generated subtree modules contain 6,724 chunks, with 3,203 shared subexpressions defined in `Words.lean`. The top-level tree combines their proofs in `Certificate.lean`. The independent Python audit reads those modules and checks the numerical statements using sets of ranks. With stride one it also constructs actual set families and tests every pair of members of both families at every leaf for closure.

```sh
python3 notes/1183/audit.py Erdos1183/CertChunks --sample 1
```

This independent reconstruction passed on all 304,755 leaves. To reproduce the certificate in a separate directory, use a C++17 compiler supporting unsigned 128-bit integers and Python 3.10 or later.

```sh
tmp=$(mktemp -d)
clang++ -O3 -std=c++17 notes/1183/portal.cpp -o "$tmp/portal"
"$tmp/portal" > "$tmp/portals.tsv"
python3 notes/1183/generate.py "$tmp/portals.tsv" "$tmp/raw" --portal --chunk 200 --module 2400
python3 notes/1183/shorten.py "$tmp/raw" "$tmp/regenerated" --limit 80
diff Erdos1183/Words.lean "$tmp/regenerated/Erdos1183/Words.lean"
diff -r Erdos1183/CertChunks "$tmp/regenerated/Erdos1183/CertChunks"
diff Erdos1183/Certificate.lean "$tmp/regenerated/Erdos1183/Certificate.lean"
```

The formalization adapts [Martini's Apache-2.0 Lean project](https://github.com/rolottr/erdos-1183-sublattice-bounds/tree/a1c81ca81ad44fcfa26f567f0010a88f257502d1). The generated recipes, the additional construction and the scripts in this note were developed with OpenAI Codex (GPT-6.3 Astra). This is an AI-assisted submission without a claim of human peer review.
