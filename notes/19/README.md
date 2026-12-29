# Erdős–Faber–Lovász with abelian symmetries by line size

**A partial result for [Erdős problem 19](https://erdosproblemaday.com/problem/19).** The theorem applies at every positive order under an explicit symmetry condition. The unrestricted problem remains open.

## Statements

For $n\ge1$, let $A_0,\ldots,A_{n-1}$ be $n$ sets of size $n$, meeting pairwise in at most one vertex. Make each $A_i$ a clique and take the union of their edges. Write $I(v)$ for the set of indices of cliques containing $v$.

**Clique theorem.** For each $k\ge3$ label the clique indices by a finite abelian group so that every translate of every incidence pattern $I(v)$ of size $k$ occurs as some $I(w)$. The group and the labeling may both depend on $k$. Then the chromatic number of the union is $n$. Vertices in just two cliques are unrestricted.

In particular, if the indices are labeled modulo $n$ it suffices to check the shift by one. This includes every configuration admitting a permutation of the vertices cycling the $n$ cliques. The hypothesis concerns the incidence patterns. The coloring need not respect the symmetry.

**Line theorem.** Let $F$ be a family of subsets of a finite nonempty point set $X$. Its members, called lines, have at least two points each. Assume linearity, meaning that two distinct lines meet in at most one point. A proper coloring of the lines separates every two distinct lines that meet. Join two points in the *point graph* when they are distinct and lie on a common line. Let $D$ be its maximum degree and $F_k$ the family of lines of size $k$.

Suppose that for every $k\ge3$ there is an abelian group structure on $X$ under which $F_k$ is closed under translations. These group structures may be unrelated. The two-point lines can be arbitrary. Then the line chromatic index satisfies the [Berge–Füredi bound](https://doi.org/10.5802/crmath.739)

$$\chi'(F)\le D+1\le |X|.$$

**Variant for incomplete orbits.** Fix a single abelian group $G$ on $X$. Even if only some of the large translates are present, assume the family of all translates of all members of $F$ is linear. Write

$$B(F)=\bigcup_{L\in F}\{a-b:a,b\in L,\ a\ne b\}.$$

Then $\chi'(F)\le |B(F)|+1\le |G|$. When all lines are closed under translations, the point graph is regular of degree $|B(F)|$. With missing translates, $|B(F)|$ can exceed $D$.

## Context

[Colbourn and Colbourn (1982)](https://doi.org/10.1155/S0161171282000775) proved the cyclic uniform Steiner 2-design case. [Juan Beltran's computational submission](https://erdosproblemaday.com/submission/4dsd3b) reports mixed cyclic spaces through order 44, with the site's review covering orders through 33. [Kang, Kelly, Kühn, Methuku and Osthus](https://annals.math.princeton.edu/2023/198-2/p02) proved the unrestricted conjecture for all sufficiently large orders.

[Further results on Erdős–Faber–Lovász conjecture](https://doi.org/10.1016/j.akcej.2019.03.003) proposes a method for configurations with at most $n/2$ shared vertices in every clique. That condition holds whenever every shared vertex belongs to at least three cliques, since each such vertex accounts for at least two other cliques. The mixed example below lies outside that condition. A [recent preprint of Murff and Arsiwalla](https://arxiv.org/abs/2612.39835) gives the Berge–Füredi bound for finite linear $k$-uniform hypergraphs with $k\ge4$ without requiring symmetry.

We follow the orbit approach and allow mixed line sizes, arbitrary finite abelian groups and incomplete pair coverage. The key issue is that several orbits can each require one color more than their contribution to the point degree. We combine two projective-plane orbits with the larger plane's palette. We then combine the different line sizes in decreasing order, reusing the existing colors on one matching at each step. The proof uses no enumeration of designs or cutoff on the order.

## Proof

### 1. Reduction to lines and the difference count

Use the clique indices as points and the sets $I(v)$ of size at least two as lines. Two different vertices cannot give lines sharing two indices, since those two cliques would share an edge. In particular these lines identify their vertices uniquely. A proper line coloring with $n$ colors assigns distinct colors to the shared vertices in each clique. Extend this assignment independently to a bijection on each clique using the remaining colors on its private vertices. Conversely, every proper graph coloring restricts to a proper line coloring. A single clique forces at least $n$ colors.

Fix $k\ge3$. Work with $F_k$ in its own group. Its point graph has degree $D_k=|B(F_k)|$ at every point. Indeed, the neighbors of $x$ are exactly $x+B(F_k)$, since a line containing $a,b$ can be translated by $x-b$. Write $S_L=B(\{L\})$. Every translate of $L$ gives the same differences. Distinct orbits give disjoint sets of differences, because any two lines realizing the same nonzero difference have translates through both zero and that difference. These translates must coincide by linearity. Thus $D_k$ is the sum of $|S_L|$ over orbit representatives in $F_k$.

### 2. A single large orbit

Fix $L\in F_k$. If a nonzero translation fixes $L$, it fixes every translate of $L$. Two translates containing $x$ then also share the translated point, so they must coincide. One color suffices.

Otherwise all translates have distinct indices. The $k(k-1)$ nonzero ordered differences are distinct. Indeed, if $a-b=c-d\ne0$, the translates $L-b$ and $L-d$ share zero and this difference. They agree, so $b=d$ and $a=c$. Two distinct translates meet exactly when their indices differ by a member of $S_L$. Their intersection graph is the Cayley graph with connection set $S_L$ and degree $s=k(k-1)$.

Unless $S_L\cup\{0\}$ is a subgroup, some two distinct elements of $S_L$ differ by an element outside $S_L$. Every vertex then has two nonadjacent neighbors. By [Brooks' theorem](https://doi.org/10.1017/S030500410002168X), $s$ colors suffice. The Lean proof gives the following direct argument for this Cayley graph.

Suppose $V$ is a smallest uncolorable induced subgraph. All neighbors of each vertex of $V$ belong to $V$, or we could delete that vertex and reinsert it greedily. Choose $x\in V$ with nonadjacent neighbors $a,b$ and give them the same color. A smallest obstruction $W\subseteq V\setminus\{x,a,b\}$ to extending this assignment must contain every neighbor of its vertices except possibly $a,b$, again by greedy insertion. If $z\in W$ sees $a$, choose $t\in S_L$ so that $z+t,x+t$ both avoid $a,b$. At most four values are excluded, and $s\ge6$. The walk

$$z,\ z+t,\ a+t,\ x+t,\ x$$

avoids $a,b$ since $t\ne0$ and $a,b$ are nonadjacent. Hence $x\in W$, a contradiction. The same argument applies to $b$. With no edge to either precolored vertex, $W$ can be colored by minimality of $V$. Thus the precoloring extends, and $x$ sees two equal colors and can be inserted last.

Call the remaining case **exceptional**. Here $H=S_L\cup\{0\}$ is a subgroup of size $q=k(k-1)+1$ and the stabilizer of $L$ is trivial. After translating $L$ to contain zero, it lies in $H$. Within $H$, its translates form a projective plane of order $k-1$. Each pair of points lies on exactly one line by the difference property, and any two lines meet by that same property. The $q$ lines require $q$ colors. Every other coset of $H$ carries an identical copy.

### 3. Two exceptional orbits

Their subgroups $H,K$ meet only in zero, by disjointness of nonzero differences. Each coset of $H+K$ is a separate grid with unique coordinates $r+x+y$ for a fixed representative $r$ and $(x,y)\in H\times K$. In every row is a copy of the plane on $H$, and in every column a copy of the plane on $K$.

We prove a more general statement for the Cartesian product of two finite projective planes $P,Q$ on $q\ge p$ points respectively. Suppose $P$ admits a family of $q$ incidence-preserving permutations acting sharply transitively on both points and lines. This means that each fixed point, and each fixed line, runs through all possible images exactly once. Translations of $H$ have this property. Then the product has line chromatic index **exactly $q$**.

First label the lines $m$ of $Q$ by distinct points $f(m)$ of $P$. For a point $y$ of $Q$, let $S_y$ be the labels of its incident lines. Any two distinct $S_y$ meet in exactly one point. Each has at most $r+1$ points, where $r$ is the order of $P$. A set of this size or smaller meeting every line of $P$ must itself be a line. Indeed, at any outside point, the $r+1$ lines through it partition the set into nonempty parts. Each part is a singleton. The line through two selected points therefore contains no outside point and exhausts the set.

We can eliminate all coincidences $S_y=L$ with a line $L$ of $P$. Exchange a point $a$ of $L$ with a point $b$ outside it in the labeling. The new $S'_y$ retains two points of $L$ and contains $b$, so it is no line. For $z\ne y$, if $S'_z$ is a line $M$, then $M\ne L$ since $M$ meets $S'_y$ just once. It meets both $L$ and $S'_y$ exactly once, so $a\in M$ iff $b\in M$. The exchange fixed $M$ as a set, and $S_z$ already equaled $M$. Consequently the exchange eliminates a coincidence and creates none.

After finitely many exchanges choose for each $y$ a line $A_y$ of $P$ disjoint from $S_y$. Index colors by the permutations $\sigma$ of the given family. Give color $\sigma$ to

- line $\sigma(A_y)$ in each row $y$,
- the copy of each line $m$ of $Q$ in column $\sigma(f(m))$.

Sharp transitivity colors each grid line exactly once. For a fixed color the column positions for distinct $m$ are distinct. A cross intersection would force $y\in m$ and $f(m)\in A_y$, which is impossible. A single row forces $q$ colors. This proves the exact bound and colors both exceptional orbits using $\max(|H|,|K|)$ colors.

### 4. Combining the different line sizes

First color $F_k$ for a fixed $k\ge3$. Use disjoint palettes across groups of orbits. Each ordinary orbit costs at most its number of nonzero differences. Pair off exceptional orbits. A pair with plane sizes $p,q$ uses $\max(p,q)\le (p-1)+(q-1)$ colors. If one remains, it costs just one more than its number of differences. Hence $F_k$ admits a coloring with $D_k+1$ colors.

Now process the sizes in **decreasing order**. Suppose the lines of size greater than $k$ already have a coloring with $r+1$ colors, where $r$ is their common point degree. For the empty family take $r=0$. Each point lies on at most $\lfloor r/k\rfloor$ of these old lines, because each contributes at least $k$ distinct neighbors. Thus an incoming line of size $k$ sees at most $k\lfloor r/k\rfloor\le r$ old colors at its points. At least one of the $r+1$ old colors remains available.

Start $F_k$ with $D_k+1$ fresh colors. The last fresh color is a matching. Recolor each line in that matching with one available old color. These choices are independent since the lines are disjoint. The combined family now uses at most $r+D_k+1$ colors and has regular point degree $r+D_k$, since at each point the old and new lines contribute disjoint sets of neighbors by linearity. This proves the induction step.

Finally the two-point lines form a simple graph of maximum degree $d$. Give it $d+1$ new colors by [Vizing's theorem](https://kostochk.web.illinois.edu/math581/viz4.pdf). The same matching argument with $k=2$ reuses old colors on the last color class. If the combined large lines have common point degree $r$, the full maximum degree is $D=r+d$. The total is at most $(r+1)+d=D+1$.

The combination argument itself needs no symmetry. It suffices that each $F_k$ with $k\ge3$ has regular point degree $D_k$ and admits $D_k+1$ colors. For the variant, adjoin all translates of all lines. This leaves $B(F)$ unchanged. If this enlarged family is linear, apply the fully invariant case and restrict the coloring.

### 5. Alternative construction and savings under full invariance

The formalization also gives a second construction when one common abelian group preserves the entire line family. This version directly coordinates the two-point graph with the last exceptional orbit.

The two-point lines form a regular simple graph with degree $d$. Suppose one exceptional orbit on cosets of $H$ remains, with $|H|=q$. No two-point line can lie inside a coset, since its endpoints already share a plane line. Let $A$ be the set of differences realized by two-point lines. Thus $A=-A$, $A\cap H=\varnothing$ and $|A|=d$.

For a coset $U$ and $a\in A$, the edges $x\mapsto x+a$ form a perfect matching from $U$ to $U+a$. Make it one edge in a multigraph on the cosets, identifying its two orientations $(U,a)$ and $(U+a,-a)$. Its degree is $d$. The multiplicity between $U$ and $V$ is at most $q$, since the differences from $U$ to $V$ lie in a single coset of $H$.

Apply the [multigraph form of Vizing's theorem](https://kostochk.web.illinois.edu/math581/viz4.pdf) to color these matchings with $d+q$ colors. Assign each original edge its matching's color. Every point of a coset sees the same $d$ colors. Assign the unused $q$ colors bijectively to the plane lines in that coset. This costs $d+(q-1)+1$ colors. When there is no plane left, the same argument with $H=\{0\}$ gives the ordinary graph bound $d+1$.

The result again costs at most $D+1$ colors in total. Pairing two exceptional orbits of plane sizes $p,q$ saves $\min(p,q)-2$ colors, giving an overall bound $D+3-\min(p,q)$. A line of size $k$ with a nontrivial translation stabilizer saves at least $k-2$ colors because its orbit uses one color for at least $k-1$ differences.

### Example with three line sizes

Take $G=\mathbb Z/7\mathbb Z\times\mathbb Z/13\mathbb Z$, a cyclic group of order 91. Use all translates of $\{0,1,3\}$ in every row of length 7 and of $\{0,1,3,9\}$ in every column of length 13. In each factor the nonzero ordered differences occur exactly once. Add all pairs differing in both coordinates as two-point lines.

Every pair of points lies on exactly one line. Each point belongs to three triples, four quadruples and $6\cdot12=72$ pairs. Hence the corresponding clique has 79 shared vertices, more than half of 91. The plane orbits together use 13 colors and the two-point lines at most 73, giving **at most 86 colors for the lines**. The private vertices then extend a coloring to all 91 colors of the clique problem.

**Why different labelings matter.** Modify just one row by swapping coordinates 0 and 1 in its triples, leaving the quadruples and pairs unchanged. This preserves linearity. The triples still have a cyclic symmetry after this relabeling, and the quadruples retain their original cyclic symmetry. The theorem gives a 91-coloring for the modified family.

There is no common transitive symmetry of the two larger line sizes. Indeed, the components of the point graph of the triples are precisely the rows, and those of the quadruples are the columns. Every common automorphism must therefore permute the rows and apply a single permutation of columns to every row. Twelve rows have the same set of triples and the thirteenth has a different one. For example, the swap sends $\{1,2,4\}$ to $\{0,2,4\}$, which was absent. The unique different row must be fixed setwise, ruling out transitivity.

## A separate bound for two arbitrary projective planes

The same formalization proves a bound without any automorphism hypothesis. For two finite projective planes on $q$ and $p$ points, the line chromatic index of their Cartesian product is between $\max(q,p)$ and $q+p-7$. If either plane has order two, the bounds agree.

To see the upper bound, in each plane choose four lines with no three concurrent and label them $2,4,5,6$. Such a choice can be made by taking two lines through each of two points, omitting the line joining the points. Denote the intersection of side lines $i,j$ by $ij$. Label three further lines by joining the following pairs of intersections.

| Label | First point | Second point |
| --- | --- | --- |
| 0 | 45 | 62 |
| 1 | 24 | 56 |
| 3 | 25 | 46 |

At any point the incident labels are contained in a translate of $T=\{0,1,3\}$ modulo 7. The six intersections give exactly the six nonzero translates. Other points on the four sides have only one label, and points off the sides can have only labels from $T$. Choose shifts $t(x),u(y)$ witnessing these containments in the two factors.

In row $y$ assign color $i-u(y)-5$ to line $i$, and in column $x$ assign color $t(x)-j$ to line $j$. Within each row or column the seven colors are distinct. Agreement at $(x,y)$ would imply $(i-t(x))+(j-u(y))=5$, whereas $5\notin T+T$. Use separate palettes of $q-7$ and $p-7$ further colors for the remaining row and column lines.

## Formal verification

[The Lean entry point](../../ErdosNotes/P19.lean) contains the clique and point-degree results. All declarations below are in the namespace `Erdos19`.

| Result | Lean declaration |
| --- | --- |
| Different group structures for different multiplicities | `EFLConfig.erdos19_by_size` |
| Degree bound with independent symmetries | `berge_furedi_abelian_by_size` |
| Combining regular uniform subfamilies without a group hypothesis | `berge_furedi_by_size`, `absorb_matching` |
| All cyclic orders and the relaxed incidence condition | `EFLConfig.erdos19_cyclic`, `EFLConfig.erdos19_cyclic_partial` |
| All finite abelian groups | `EFLConfig.erdos19_abelian`, `EFLConfig.erdos19_abelian_partial` |
| Equivalence with proper line coloring | `EFLConfig.chromatic_iff_lines` |
| Degree bound with arbitrary two-point lines | `berge_furedi_partial` |
| Extension without a group hypothesis | `absorb_graph`, `berge_furedi_regular_large` |
| Degree bound for fully invariant families | `berge_furedi`, `point_degree` |
| Linear translation closure and arbitrary two-point lines | `abelian_efl_completion`, `abelian_efl_partial_degree` |
| Exact cost of two exceptional orbits | `exceptional_two_exact` |
| Quantitative improvements | `pair_savings`, `nonfree_savings` |
| Projective plane products | `sharp_exact`, `translated_exact`, `product_upper`, `product_lower`, `fano_exact` |
| Multigraph edge coloring | `vizing` |

The [proof modules](../../ErdosNotes/P19) derive the required Cayley coloring and multigraph edge-coloring bounds in Lean. In particular, `edges_plane` takes a multigraph coloring theorem as an explicit input and `AllSizes.lean` supplies its proof `vizing`. The main result in [BySize.lean](../../ErdosNotes/P19/BySize.lean) combines the orbits using the matching proof in [Absorb.lean](../../ErdosNotes/P19/Absorb.lean). Neither the clique result nor the translation-family bounds assume a coloring conjecture.

From the repository root, using the pinned Lean and Mathlib versions, run

```sh
lake build ErdosNotes.P19
lake env lean ErdosNotes/P19.lean
lake env lean --run notes/19/Replay.lean
```

The [replay check](Replay.lean) starts with the external imports and uses Lean’s kernel replay API on all declarations of the problem 19 modules. It rejects project axioms and checks that no project declaration was already loaded into the starting environment. The axiom checks for the main results report only `propext`, `Classical.choice` and `Quot.sound`. Small finite checks of the seven-line pattern use kernel reduction. The theorem for all orders uses no database of cases.

The definitions in [Bridge.lean](../../ErdosNotes/P19/Bridge.lean) adapt [Formal Conjectures, problem 19](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/19.lean) under the [Apache 2.0 license](../../third-party/Apache-2.0.txt). The proof imports no open conjecture from that project.

OpenAI Codex, identified by the submitter as GPT-6.3 Astra, developed the argument, formalization and note under the submitter's direction. Separate model contexts checked the work. This is a machine-checked partial result with no claim of human peer review or priority.
