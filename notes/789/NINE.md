# A 78-element obstruction to a separating nine-subset

For [Erdős problem 789](https://www.erdosproblems.com/789), call a finite set of integers **separating** if two nonempty subsets with equal sums always have equal sizes. Let $h(n)$ denote the largest size of a separating subset guaranteed in every $n$-element set of integers. This agrees with [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/789.lean). The upper bound also holds under the stricter convention that includes the empty subset in the comparison.

## Result

The following 78-element set has largest separating subset of size 8.

```text
-70 -63 -60 -54 -46 -45 -44 -42 -36 -35 -34 -33 -30
-28 -27 -23 -22 -21 -20 -19 -18 -17 -16 -15 -14 -13
-12 -11 -10  -9  -8  -7  -6  -5  -4  -3  -2  -1   0
  1   2   3   4   5   6   7   8   9  10  11  12  13
 14  15  16  18  19  20  21  23  24  25  27  28  30
 32  33  35  36  40  42  45  49  50  52  56  60  70
```

It follows that $h(n)\le8$ for $n\le78$, since any smaller set drawn from this one also contains no separating nine-subset. The [24 December 2026 submission by backlands420](https://erdosproblemaday.com/submission/jd5mks) gave $h(n)\le8$ up to $n=74$ and $h(n)\le9$ up to $n=88$. Thus the present obstruction improves that table at 75, 76, 77 and 78. We make no claim of optimality among all hosts or any improvement of the asymptotic bounds.

The eight elements $-44,-35,-17,-8,1,10,19,28$ all equal 1 modulo 9. Two of their subsets with equal sums must have sizes congruent modulo 9, hence equal. This accounts for the lower bound on this host even under the convention allowing empty subsets.

## Checking all nine-subsets

Let $S$ be a partial selection of at most eight elements. Record all pairs

$$
(d,c)=\left(\sum_{a\in S}\varepsilon_a a,
                \sum_{a\in S}\varepsilon_a\right),
\qquad \varepsilon_a\in\{-1,0,1\}.
$$

Start with $(0,0)$ and, on selecting $x$, take the union of the old pairs and their translates by $(x,1)$ and $(-x,-1)$. The three alternatives correspond exactly to the three choices of $\varepsilon_x$.

Suppose $(x,c)$ has already been recorded. Partition the support of the signs into the positive part $P$ and negative part $N$. Then

$$
\sum_{a\in P} a = x + \sum_{a\in N} a,
\qquad |P| - |N|=c .
$$

When $c\ne1$, the two sides use different numbers of elements. If $P$ is nonempty this immediately disqualifies every completion containing $x$. If $P$ is empty and $|N|<8$, every nine-element completion has at least one unused term. Adding it on both sides gives the required collision of nonempty subsets. Thus we may discard $x$ as soon as any recorded pair $(x,c)$ has $c\notin\{1,-8\}$. The exception $c=-8$ covers the sum of all nine elements against the empty sum.

Branch on skipping or taking one remaining candidate. After taking it, update the pairs and discard disqualified candidates by the preceding rule. Stop unsuccessfully whenever the number of remaining candidates is less than the number of elements still needed. This search has no surviving nine-subset. Each discard is valid in every possible completion, so this proves the upper bound. The Lean proof verifies the pruning rule and the complete finite computation. A separate C++ check compares nonempty subset sums directly.

## Discovery

Starting with the published 74-element witness, we ranked potential extra integers by how many separating nine-subsets each created when added alone. We retained a small pool of such candidates. In this enlarged pool we computed the family of separating nine-subsets. A trial host must omit at least one element of each of these subsets. Local swaps between selected and omitted elements aimed to drive the number of unhit subsets to zero at a prescribed size. Repeating the process produced the displayed set. The proof checks this final set directly and uses no optimality claim about the search.

## Verification

The Lean theorems are [Erdos789.bound_78 and Erdos789.sharp_for_host](../../ErdosNotes/P789.lean). The first gives the universal upper bound, while the second determines the optimum on the displayed host. The independent checker prints zero admissible nine-subsets. Run the following commands at the repository root.

```sh
python3 scripts/build789.py --batch 2
c++ -std=c++17 -O3 notes/789/check.cpp -o ./check789
./check789 9 < notes/789/host78.txt
```

See also [the two exact intervals for six and seven](README.md).
