import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Signed integer examples for Erdős problem 792

We exhibit sets of nonzero integers with both signs. The pairs below give the
cardinality of each host and the exact size of a largest sum-free subset.

* (31, 12)
* (34, 13)
* (39, 15)
* (42, 16)
* (45, 17)

For instance, `upper45` and `attain45` establish the two bounds on the given
host. The inequalities in `result45` and `blocks45` bound the extremal functions
from above. With smaller examples from the literature, these give
`fStar n ≤ (17 * n + 54) / 45` for every n other than 15, with natural number
division. See `uniform_except`, `uniform_all` and `uniform_zero`.

The zero-allowed definition follows
https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/792.lean

The saturation theorems prove that adjoining any new nonzero integer
increases the maximum sum-free cardinality of each host by exactly one.
The elementary averaging lower bound supplies a comparison for the upper bounds.
The asymptotic size of the excess over one third of n remains open.

The search computation uses only natural numbers and lists. The certificate is
checked by kernel reduction. The search order can be changed without affecting soundness.
-/

namespace Erdos792

/-- Both summands range over the same set. They can coincide. -/
def SumFree (S : Finset ℤ) : Prop := ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S

/-- If an integer z is chosen, set bit C + z of p and bit C - z of q.
The invariant only needs the implication from a set bit to membership. -/
def track (C p q : Nat) (S : Finset ℤ) : Prop :=
  (∀ i, p.testBit i → (i : ℤ) - C ∈ S) ∧ (∀ i, q.testBit i → (C : ℤ) - i ∈ S)

def inside (C : Nat) (S : Finset ℤ) (x : Nat) : Bool := decide ((x : ℤ) - C ∈ S)

/-- The selected candidate has code x = C + X. Bits at 2C + Y in the three shifted
masks represent X + Z = Y, X - Z = Y and Z - X = Y for chosen integers Z. -/
def block (C p q x : Nat) : Nat := ((p ||| q) <<< x) ||| (p <<< (2 * C - x))

/-- Also rule out X + X = Y and Y + Y = X. Here y is the code C + Y. -/
def keep (C x b y : Nat) : Bool :=
  !(b.testBit (C + y) || 2 * x == C + y || 2 * y == C + x)

/-- Check an upper bound k on the remaining choices. When too few entries remain,
the branch succeeds. Otherwise exclude the next element, then include it and
remove the resulting forbidden entries. Exhausted fuel only accepts a trivial bound. -/
def run (C : Nat) : Nat → Nat → Nat → List Nat → Nat → Bool
| 0, _, _, xs, k => xs.length.ble k
| n + 1, p, q, xs, k =>
    if xs.length.ble k then true else
    match xs, k with
    | [], _ => true
    | _, 0 => false
    | x::ys, j + 1 =>
      run C n p q ys (j + 1) &&
      run C n (p ||| (1 <<< x)) (q ||| (1 <<< (2 * C - x)))
        (ys.filter (keep C x (block C p q x))) j

theorem track_add {C p q x : ℕ} {S : Finset ℤ}
    (pq : track C p q S) (hx : x ≤ 2 * C) (xm : (x : ℤ) - C ∈ S) :
    track C (p ||| (1 <<< x)) (q ||| (1 <<< (2 * C - x))) S := by
  constructor
  · intro i hi
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at hi
    rcases hi with a | b
    · exact pq.1 i a
    · subst i
      exact xm
  · intro i hi
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at hi
    rcases hi with a | b
    · exact pq.2 i a
    · rwa [show (C : ℤ) - i = (x : ℤ) - C by omega]

/-- In a sum-free set containing the selected entries and X, no other member
is removed by the filter. Each of the five cases exhibits an impossible sum. -/
theorem keep_member {C p q x y : ℕ} {S : Finset ℤ}
    (sf : SumFree S) (pq : track C p q S) (hx : x ≤ 2 * C)
    (xm : (x : ℤ) - C ∈ S) (ym : (y : ℤ) - C ∈ S) :
    keep C x (block C p q x) y = true := by
  have contra : ∀ a b c : ℤ, a ∈ S → b ∈ S → c ∈ S → a + b ≠ c :=
    fun a b c ha hb hc eq => sf a ha b hb (eq.symm ▸ hc)
  simp only [keep, Bool.not_eq_true', ← Bool.not_eq_true, block,
    Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  intro bad
  rcases bad with (((⟨h, e | e⟩ | ⟨h, e⟩) | e) | e)
  · exact contra _ _ _ xm (pq.1 _ e) ym (by omega)
  · exact contra _ _ _ ym (pq.2 _ e) xm (by omega)
  · exact contra _ _ _ xm ym (pq.1 _ e) (by omega)
  · exact contra _ _ _ xm xm ym (by omega)
  · exact contra _ _ _ ym ym xm (by omega)

/-- Relative to any fixed sum-free set S, the number of entries belonging to S
is at most the certified budget. -/
theorem run_sound {C n p q k : ℕ} {xs : List ℕ} {S : Finset ℤ}
    (sf : SumFree S) (pq : track C p q S)
    (cap : ∀ v ∈ xs, v ≤ 2 * C) (computed : run C n p q xs k = true) :
    xs.countP (inside C S) ≤ k := by
  induction n generalizing p q xs k with
  | zero =>
    rw [run, Nat.ble_eq] at computed
    exact List.countP_le_length.trans computed
  | succ n ih =>
    rw [run.eq_def] at computed
    simp only at computed
    split at computed
    · rename_i h
      rw [Nat.ble_eq] at h
      exact List.countP_le_length.trans h
    · cases xs with
      | nil => simp
      | cons x ys =>
        cases k with
        | zero => contradiction
        | succ k =>
          change (_ && _) = true at computed
          rw [Bool.and_eq_true] at computed
          rw [List.countP_cons]
          have hx := cap _ (List.mem_cons_self (a := x) (l := ys))
          have hys : ∀ y ∈ ys, y ≤ 2 * C := fun y hy => cap _ (List.mem_cons_of_mem _ hy)
          split
          · rename_i hxS
            simp only [inside, decide_eq_true_eq] at hxS
            have hh := ih (track_add pq hx hxS)
              (fun y hy => hys y (List.mem_filter.mp hy).1) computed.2
            rw [List.countP_filter] at hh
            have same : ys.countP (fun y => inside C S y && keep C x (block C p q x) y) =
                ys.countP (inside C S) := by
              apply List.countP_congr
              intro y _
              simp only [inside, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨And.left, fun ym => ⟨ym, keep_member sf pq hx hxS ym⟩⟩
            rw [same] at hh
            exact Nat.succ_le_succ hh
          · rw [Nat.add_zero]
            exact ih pq hys computed.1

def values (C : ℕ) (xs : List ℕ) : Finset ℤ :=
  (xs.map (fun x : ℕ => (x : ℤ) - C)).toFinset

/-- This conclusion refers to all sum-free subsets, with repetitions in the two summands allowed. -/
theorem bound {C k : ℕ} {xs : List ℕ} (cap : ∀ v ∈ xs, v ≤ 2 * C)
    (computed : run C xs.length 0 0 xs k = true) :
    ∀ S ⊆ values C xs, SumFree S → S.card ≤ k := by
  intro S sub sf
  have pq : track C 0 0 S := by simp [track]
  have h := run_sound sf pq cap computed
  rw [List.countP_eq_length_filter] at h
  have sub' : S ⊆ values C (xs.filter (inside C S)) := by
    intro x hx
    have hu := sub hx
    unfold values at hu ⊢
    rw [List.mem_toFinset, List.mem_map] at hu ⊢
    obtain ⟨y, hy, rfl⟩ := hu
    exact ⟨y, List.mem_filter.mpr ⟨hy, by simpa [inside] using hx⟩, rfl⟩
  apply (Finset.card_le_card sub').trans
  unfold values
  apply (List.toFinset_card_le _).trans
  simpa only [List.length_map] using h

open scoped Pointwise

/-- The sum-free predicate on sets of integers. This agrees with Formal Conjectures. -/
def IsSumFree (S : Set ℤ) : Prop := Disjoint (S + S) S

theorem sum_free {S : Finset ℤ} (h : IsSumFree (S : Set ℤ)) : SumFree S := by
  intro a ha b hb hc
  exact Set.disjoint_left.mp h (Set.mem_add.mpr ⟨a, ha, b, hb, rfl⟩) hc

/-- The function of Erdős #792, with zero allowed in the input. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ A : Finset ℤ, A.card = n →
    ∃ B : Finset ℤ, B ⊆ A ∧ IsSumFree (B : Set ℤ) ∧ m ≤ B.card}

/-- The nonzero variant, allowing either sign. -/
noncomputable def fStar (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ A : Finset ℤ, A.card = n → 0 ∉ A →
    ∃ B : Finset ℤ, B ⊆ A ∧ IsSumFree (B : Set ℤ) ∧ m ≤ B.card}

theorem deduce {k n : ℕ} {A : Finset ℤ} (ha : A.card = n) (hn : 0 ∉ A)
    (hb : ∀ S ⊆ A, SumFree S → S.card ≤ k) :
    fStar n ≤ k ∧ f (n + 1) ≤ k := by
  have empty : IsSumFree ((∅ : Finset ℤ) : Set ℤ) := by simp [IsSumFree]
  constructor
  · apply csSup_le
    · exact ⟨0, fun B _ _ => ⟨∅, Finset.empty_subset B, empty, Nat.zero_le _⟩⟩
    · intro m hm
      obtain ⟨S, hsub, hsf, hsize⟩ := hm A ha hn
      exact hsize.trans (hb S hsub (sum_free hsf))
  · apply csSup_le
    · exact ⟨0, fun B _ => ⟨∅, Finset.empty_subset B, empty, Nat.zero_le _⟩⟩
    · intro m hm
      have ha' : (insert 0 A).card = n + 1 := by rw [Finset.card_insert_of_notMem hn, ha]
      obtain ⟨S, hsub, hsf, hsize⟩ := hm _ ha'
      have hs := sum_free hsf
      have hzero : (0 : ℤ) ∉ S := fun h => hs 0 h 0 h (by simpa using h)
      exact hsize.trans (hb S ((Finset.subset_insert_iff_of_notMem hzero).mp hsub) hs)

/-- A nonzero integer host of size n in which each sum-free subset has size at most k. -/
def HasHost (n k : ℕ) : Prop :=
  ∃ A : Finset ℤ, A.card = n ∧ 0 ∉ A ∧ ∀ S ⊆ A, SumFree S → S.card ≤ k

/-- Dilating the second host makes the union disjoint. Only the relations internal
to each host are needed to bound a sum-free subset of the union. -/
theorem HasHost.add {n m k l : ℕ} (a : HasHost n k) (b : HasHost m l) :
    HasHost (n + m) (k + l) := by
  obtain ⟨A, hA, nzA, a⟩ := a
  obtain ⟨B, hB, nzB, b⟩ := b
  let t : ℤ := ↑(A.sup Int.natAbs + 1)
  have ht : t ≠ 0 := by
    unfold t
    omega
  have inj : Function.Injective (fun y : ℤ => t * y) :=
    fun _ _ h => Int.eq_of_mul_eq_mul_left ht h
  have ny {y : ℤ} (hy : y ∈ B) : y ≠ 0 := by
    intro e
    exact nzB (e ▸ hy)
  have dis : Disjoint A (B.image (fun y => t * y)) := by
    rw [Finset.disjoint_left]
    intro x hx hy0
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy0
    have low := Nat.le_mul_of_pos_right t.natAbs (Int.natAbs_pos.mpr (ny hy))
    have high := Finset.le_sup (f := Int.natAbs) hx
    rw [Int.natAbs_mul] at high
    unfold t at low high
    simp only [Int.natAbs_natCast] at low high
    omega
  refine ⟨A ∪ B.image (fun y => t * y), ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective B inj, hA, hB]
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact nzA h
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
    exact Int.mul_ne_zero ht (ny hy) e
  · intro S hs sf
    let T := B.filter (fun y => t * y ∈ S)
    have hT : T.card ≤ l := by
      apply b T (Finset.filter_subset _ _)
      intro x hx y hy hz
      have h := (Finset.mem_filter.mp hz).2
      rw [Int.mul_add] at h
      exact sf _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 h
    have hU : (S ∩ A).card ≤ k := by
      apply a _ (Finset.inter_subset_right)
      intro x hx y hy hz
      exact sf _ (Finset.mem_inter.mp hx).1 _ (Finset.mem_inter.mp hy).1
        (Finset.mem_inter.mp hz).1
    have cover : S ⊆ (S ∩ A) ∪ T.image (fun y => t * y) := by
      intro x hx
      rw [Finset.mem_union]
      rcases Finset.mem_union.mp (hs hx) with ha | hb
      · exact Or.inl (Finset.mem_inter.mpr ⟨hx, ha⟩)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact Or.inr (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hx⟩, rfl⟩)
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hU (Finset.card_image_le.trans hT)))

theorem HasHost.repeat {n k : ℕ} (h : HasHost n k) (m : ℕ) :
    HasHost (n * m) (k * m) := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero]
    refine ⟨∅, rfl, Finset.notMem_empty 0, ?_⟩
    intro S hS _
    exact (Finset.card_le_card hS).trans (by simp)
  | succ m ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact ih.add h

theorem HasHost.bounds {n k : ℕ} (h : HasHost n k) :
    fStar n ≤ k ∧ f (n + 1) ≤ k := by
  obtain ⟨A, hA, hz, hb⟩ := h
  exact deduce hA hz hb

/-!
## Checking the five examples
-/

/-- Prove a search node from two smaller searches. Pulling a few top levels into
separate lemmas keeps the kernel's reduction cache small. The first premise sets a
cutoff for splitting. At most 26 candidates are left at each terminal check. -/
private theorem branch {C n p q x k : ℕ} {ys : List ℕ}
    (_large : 26 ≤ ys.length)
    (l : run C n p q ys (k + 1) = true)
    (r : run C n (p ||| (1 <<< x)) (q ||| (1 <<< (2 * C - x)))
      (ys.filter (keep C x (block C p q x))) k = true) :
    run C (n + 1) p q (x :: ys) (k + 1) = true := by
  rw [run.eq_def]
  simp only
  split
  · rfl
  · rw [Bool.and_eq_true]
    exact ⟨l, r⟩

/-- A signed, nonzero witness on 31 elements. -/
def A31 : Finset ℤ :=
  ([-22, -20, -16, -14, -11, -10, -8, -7, -6, -5, -4, -3, -2, 1, 2, 4, 6, 8, 9, 10, 12,
    14, 15, 16, 17, 18, 20, 28, 30, 32, 34] : List ℤ).toFinset

/-- Auxiliary search order, using the offset 34. -/
private def codes31 : List ℕ :=
  [50, 30, 36, 28, 48, 46, 29, 26, 49, 12, 44, 43, 42, 27, 24, 62, 68, 32, 38, 18, 31,
   14, 40, 52, 66, 54, 23, 20, 35, 64, 51]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certified31 : run 34 codes31.length 0 0 codes31 12 = true := by
  repeat' first
    | (apply branch; · decide +kernel)
    | decide +kernel

theorem upper31 : ∀ S ⊆ A31, SumFree S → S.card ≤ 12 := by
  have heq : A31 = values 34 codes31 := by decide +kernel
  rw [heq]
  exact bound (by decide +kernel) certified31

theorem attain31 : ∃ S ⊆ A31, SumFree S ∧ S.card = 12 := by
  refine ⟨([-20, -14, -11, -8, -5, -2, 1, 4, 10, 16, 28, 34] : List ℤ).toFinset, ?_, ?_, ?_⟩
  · decide +kernel
  · unfold SumFree
    decide +kernel
  · decide +kernel

theorem host31 : HasHost 31 12 :=
  ⟨A31, by decide +kernel, by decide +kernel, upper31⟩

theorem result31 : fStar 31 ≤ 12 ∧ f 32 ≤ 12 := host31.bounds

theorem blocks31 (m : ℕ) : fStar (31 * m) ≤ 12 * m ∧ f (31 * m + 1) ≤ 12 * m :=
  (host31.repeat m).bounds

#print axioms upper31
#print axioms attain31
#print axioms host31
#print axioms result31
#print axioms blocks31

/-- A signed, nonzero witness on 34 elements. -/
def A34 : Finset ℤ :=
  ([-20, -16, -12, -10, -8, -6, -4, -2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 17, 18, 19, 20, 21, 22, 24, 28, 30, 34, 40] : List ℤ).toFinset

/-- Auxiliary search order, using the offset 40. -/
private def codes34 : List ℕ :=
  [60, 54, 42, 36, 51, 30, 57, 48, 45, 24, 58, 52, 53, 59, 55, 49, 28, 62, 46, 38, 61,
   68, 34, 64, 74, 43, 44, 50, 20, 41, 80, 32, 70, 47]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certified34 : run 40 codes34.length 0 0 codes34 13 = true := by
  repeat' first
    | (apply branch; · decide +kernel)
    | decide +kernel

theorem upper34 : ∀ S ⊆ A34, SumFree S → S.card ≤ 13 := by
  have heq : A34 = values 40 codes34 := by decide +kernel
  rw [heq]
  exact bound (by decide +kernel) certified34

theorem attain34 : ∃ S ⊆ A34, SumFree S ∧ S.card = 13 := by
  refine ⟨([-20, -8, -2, 1, 4, 7, 10, 13, 19, 22, 28, 34, 40] : List ℤ).toFinset, ?_, ?_, ?_⟩
  · decide +kernel
  · unfold SumFree
    decide +kernel
  · decide +kernel

theorem host34 : HasHost 34 13 :=
  ⟨A34, by decide +kernel, by decide +kernel, upper34⟩

theorem result34 : fStar 34 ≤ 13 ∧ f 35 ≤ 13 := host34.bounds

theorem blocks34 (m : ℕ) : fStar (34 * m) ≤ 13 * m ∧ f (34 * m + 1) ≤ 13 * m :=
  (host34.repeat m).bounds

#print axioms upper34
#print axioms attain34
#print axioms host34
#print axioms result34
#print axioms blocks34

/-- A signed, nonzero witness on 39 elements. -/
def A39 : Finset ℤ :=
  ([-25, -20, -18, -16, -14, -12, -10, -9, -8, -6, -5, -4, -3, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 24, 27, 30, 32, 36, 40] : List ℤ).toFinset

/-- Auxiliary search order, using the offset 40. -/
private def codes39 : List ℕ :=
  [34, 51, 56, 31, 55, 35, 58, 52, 32, 30, 44, 60, 57, 53, 26, 50, 62, 42, 47, 46, 37,
   67, 41, 70, 49, 15, 36, 20, 48, 72, 28, 64, 61, 22, 24, 43, 45, 76, 80]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certified39 : run 40 codes39.length 0 0 codes39 15 = true := by
  repeat' first
    | (apply branch; · decide +kernel)
    | decide +kernel

theorem upper39 : ∀ S ⊆ A39, SumFree S → S.card ≤ 15 := by
  have heq : A39 = values 40 codes39 := by decide +kernel
  rw [heq]
  exact bound (by decide +kernel) certified39

theorem attain39 : ∃ S ⊆ A39, SumFree S ∧ S.card = 15 := by
  refine ⟨([-25, -9, -5, -3, 1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 27] : List ℤ).toFinset, ?_, ?_, ?_⟩
  · decide +kernel
  · unfold SumFree
    decide +kernel
  · decide +kernel

theorem host39 : HasHost 39 15 :=
  ⟨A39, by decide +kernel, by decide +kernel, upper39⟩

theorem result39 : fStar 39 ≤ 15 ∧ f 40 ≤ 15 := host39.bounds

theorem blocks39 (m : ℕ) : fStar (39 * m) ≤ 15 * m ∧ f (39 * m + 1) ≤ 15 * m :=
  (host39.repeat m).bounds

#print axioms upper39
#print axioms attain39
#print axioms host39
#print axioms result39
#print axioms blocks39

/-- A signed, nonzero witness on 42 elements. -/
def A42 : Finset ℤ :=
  ([-25, -21, -20, -18, -16, -14, -12, -10, -9, -8, -6, -5, -4, -3, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 30, 32, 36, 40, 42] : List ℤ).toFinset

/-- Auxiliary search order, using the offset 42. -/
private def codes42 : List ℕ :=
  [34, 54, 36, 57, 53, 49, 52, 74, 32, 33, 28, 55, 50, 72, 51, 69, 48, 30, 46, 78, 62,
   44, 47, 68, 63, 17, 64, 38, 59, 22, 37, 26, 24, 45, 60, 84, 43, 58, 21, 66, 39, 82]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certified42 : run 42 codes42.length 0 0 codes42 16 = true := by
  repeat' first
    | (apply branch; · decide +kernel)
    | decide +kernel

theorem upper42 : ∀ S ⊆ A42, SumFree S → S.card ≤ 16 := by
  have heq : A42 = values 42 codes42 := by decide +kernel
  rw [heq]
  exact bound (by decide +kernel) certified42

theorem attain42 : ∃ S ⊆ A42, SumFree S ∧ S.card = 16 := by
  refine ⟨([-25, -21, -9, -5, -3, 1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 27] : List ℤ).toFinset, ?_, ?_, ?_⟩
  · decide +kernel
  · unfold SumFree
    decide +kernel
  · decide +kernel

theorem host42 : HasHost 42 16 :=
  ⟨A42, by decide +kernel, by decide +kernel, upper42⟩

theorem result42 : fStar 42 ≤ 16 ∧ f 43 ≤ 16 := host42.bounds

theorem blocks42 (m : ℕ) : fStar (42 * m) ≤ 16 * m ∧ f (42 * m + 1) ≤ 16 * m :=
  (host42.repeat m).bounds

#print axioms upper42
#print axioms attain42
#print axioms host42
#print axioms result42
#print axioms blocks42

/-- A signed, nonzero witness on 45 elements. -/
def A45 : Finset ℤ :=
  ([-30, -26, -24, -22, -20, -16, -15, -14, -13, -12, -11, -10, -8, -6, -5, -4, -3, -2,
    -1, 2, 4, 6, 8, 10, 11, 12, 14, 16, 17, 18, 19, 20, 22, 24, 25, 28, 30, 32, 34, 36,
    38, 40, 48, 50, 60] : List ℤ).toFinset

/-- Auxiliary search order, using the offset 60. -/
private def codes45 : List ℕ :=
  [54, 50, 80, 76, 52, 64, 78, 90, 74, 48, 84, 58, 82, 77, 49, 98, 34, 85, 66, 30, 70,
   94, 62, 55, 96, 46, 45, 88, 56, 72, 47, 120, 40, 71, 100, 110, 92, 57, 36, 79, 38,
   44, 59, 68, 108]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certified45 : run 60 codes45.length 0 0 codes45 17 = true := by
  repeat' first
    | (apply branch; · decide +kernel)
    | decide +kernel

theorem upper45 : ∀ S ⊆ A45, SumFree S → S.card ≤ 17 := by
  have heq : A45 = values 60 codes45 := by decide +kernel
  rw [heq]
  exact bound (by decide +kernel) certified45

theorem attain45 : ∃ S ⊆ A45, SumFree S ∧ S.card = 17 := by
  refine ⟨([-30, -22, -16, -13, -10, -4, -1, 2, 10, 16, 19, 22, 25, 28, 34, 48, 60] : List ℤ).toFinset, ?_, ?_, ?_⟩
  · decide +kernel
  · unfold SumFree
    decide +kernel
  · decide +kernel

theorem host45 : HasHost 45 17 :=
  ⟨A45, by decide +kernel, by decide +kernel, upper45⟩

theorem result45 : fStar 45 ≤ 17 ∧ f 46 ≤ 17 := host45.bounds

theorem blocks45 (m : ℕ) : fStar (45 * m) ≤ 17 * m ∧ f (45 * m + 1) ≤ 17 * m :=
  (host45.repeat m).bounds

#print axioms upper45
#print axioms attain45
#print axioms host45
#print axioms result45
#print axioms blocks45

-- The two pairs of codes decode to {1, 2} and {1, 3}.
example : run 3 2 0 0 [4, 5] 1 = true := by decide +kernel
example : run 3 2 0 0 [4, 6] 1 = false := by decide +kernel

end Erdos792

namespace Erdos792

/-!
## Saturation of the 34-element witness

Each of the four sets below is sum-free and has size 13. For every integer
outside A34 and different from zero, at least one of the four accepts it
as a fourteenth point. The proof checks a finite obstruction condition
and covers arbitrarily large positive and negative integers.
-/

private def B₁ : Finset ℤ :=
  ([-12, -8, -2, 2, 3, 7, 8, 12, 13, 17, 18, 22, 28] : List ℤ).toFinset
private def B₂ : Finset ℤ :=
  ([-16, -6, -4, 1, 4, 6, 9, 11, 14, 19, 21, 24, 34] : List ℤ).toFinset
private def B₃ : Finset ℤ :=
  ([-8, -2, 2, 3, 8, 13, 14, 18, 19, 24, 30, 34, 40] : List ℤ).toFinset
private def B₄ : Finset ℤ :=
  ([-16, -6, -4, 5, 6, 7, 8, 17, 18, 19, 28, 30, 40] : List ℤ).toFinset

/-- After testing B₁, only these candidates outside A34 and zero remain. -/
private def T₁ : Finset ℤ :=
  ([-40, -36, -34, -30, -29, -26, -25, -24, -21, -19, -15, -14, -11, -9, -5, -1,
    16, 25, 26, 29, 31, 35, 36, 39, 41, 44, 45, 46, 50, 56] : List ℤ).toFinset

private theorem extend_first {B U : Finset ℤ} {x : ℤ} (hx : x ≠ 0) (hU : x ∉ U)
    (sf : SumFree B) (h : ∀ a ∈ B, (a % 2 = 0 → a / 2 ∈ U) ∧
      ∀ b ∈ B, a + b ∈ U ∧ a - b ∈ U) : SumFree (insert x B) := by
  intro a ha b hb hc
  rw [Finset.mem_insert] at ha hb hc
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with he | hc
  · omega
  · have h' := (h _ hc).1 (by omega)
    exact hU (by rwa [show b = (b+b)/2 by omega])
  · have : b = 0 := by omega
    exact sf _ hb _ hb (by simpa [this] using hb)
  · have h' := ((h _ hc).2 _ hb).2
    exact hU (by rwa [show a = a+b-b by omega])
  · have : a = 0 := by omega
    exact sf _ ha _ ha (by simpa [this] using ha)
  · have h' := ((h _ hc).2 _ ha).2
    exact hU (by rwa [show b = a+b-a by omega])
  · exact hU (he ▸ ((h _ ha).2 _ hb).1)
  · exact sf _ ha _ hb hc

set_option maxHeartbeats 0 in
private theorem choose_extension {x : ℤ} (hx : x ≠ 0) (hout : x ∉ A34) :
    ∃ B ⊆ A34, B.card = 13 ∧ SumFree (insert x B) := by
  by_cases hxT : x ∈ T₁
  · have check : ∀ z ∈ T₁, SumFree (insert z B₂) ∨
        SumFree (insert z B₃) ∨ SumFree (insert z B₄) := by
      unfold SumFree
      decide +kernel
    rcases check _ hxT with h | h | h
    · exact ⟨B₂, by decide +kernel, by decide +kernel, h⟩
    · exact ⟨B₃, by decide +kernel, by decide +kernel, h⟩
    · exact ⟨B₄, by decide +kernel, by decide +kernel, h⟩
  · refine ⟨B₁, by decide +kernel, by decide +kernel, ?_⟩
    apply extend_first (U := insert 0 (A34 ∪ T₁)) hx
    · simp [hx, hout, hxT]
    · unfold SumFree
      decide +kernel
    · decide +kernel

/-- Every new nonzero integer forces a sum-free set of size fourteen. -/
theorem saturation34 (x : ℤ) (hx : x ≠ 0) (hout : x ∉ A34) :
    ∃ S ⊆ insert x A34, SumFree S ∧ S.card = 14 := by
  obtain ⟨B, hB, hcard, hsf⟩ := choose_extension hx hout
  refine ⟨insert x B, Finset.insert_subset_insert x hB, hsf, ?_⟩
  rw [Finset.card_insert_of_notMem (fun h => hout (hB h)), hcard]

/-- Adding one point can increase the optimum by at most one. -/
theorem extension_upper34 (x : ℤ) :
    ∀ S ⊆ insert x A34, SumFree S → S.card ≤ 14 := by
  intro S hS hsf
  have sub : S.erase x ⊆ A34 := by
    intro a ha
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
    exact (Finset.mem_insert.mp (hS ha)).resolve_left hne
  have free : SumFree (S.erase x) := by
    intro a ha b hb hc
    exact hsf _ (Finset.mem_erase.mp ha).2 _ (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hc).2
  have h := (Finset.pred_card_le_card_erase : S.card - 1 ≤ (S.erase x).card).trans
    (upper34 _ sub free)
  omega

#print axioms saturation34
#print axioms extension_upper34

end Erdos792

namespace Erdos792

/-!
## Saturation of the 42-element witness

The first choice is the set of all odd elements. Only 25 integers outside
the original host and zero need to be tested against the remaining choices.
-/

private def C₁ : Finset ℤ :=
  ([-25, -21, -9, -5, -3, 1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 27] : List ℤ).toFinset
private def C₂ : Finset ℤ :=
  ([-9, -5, -3, 1, 3, 5, 7, 9, 11, 24, 26, 30, 32, 36, 40, 42] : List ℤ).toFinset
private def C₃ : Finset ℤ :=
  ([-25, -21, -20, -14, -9, -8, -3, 2, 3, 8, 9, 15, 20, 21, 26, 32] : List ℤ).toFinset
private def C₄ : Finset ℤ :=
  ([-25, -21, -20, -9, -8, -6, 6, 7, 8, 9, 10, 21, 22, 24, 36, 40] : List ℤ).toFinset
private def T₂ : Finset ℤ :=
  ([-52, -50, -48, -46, -42, -40, -38, -36, -34, -32, -30, -28, -26, -24, -22,
    -2, 14, 28, 34, 38, 44, 46, 48, 52, 54] : List ℤ).toFinset

/-- Only Schur triples involving the proposed new point need testing. -/
private def accepts (B : Finset ℤ) (x : ℤ) : Prop :=
  x + x ∉ B ∧ ∀ b ∈ B, x - b ∉ B ∧ x + b ∉ B

private theorem extend_accepted {B : Finset ℤ} {x : ℤ} (hx : x ≠ 0)
    (sf : SumFree B) (h : accepts B x) : SumFree (insert x B) := by
  intro a ha b hb hc
  rw [Finset.mem_insert] at ha hb hc
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with he | hc
  · omega
  · exact h.1 hc
  · have : b = 0 := by omega
    exact sf _ hb _ hb (by simpa [this] using hb)
  · exact (h.2 _ hb).2 hc
  · have : a = 0 := by omega
    exact sf _ ha _ ha (by simpa [this] using ha)
  · exact (h.2 _ ha).2 (by rwa [Int.add_comm])
  · exact (h.2 _ ha).1 (by rwa [show x - a = b by omega])
  · exact sf _ ha _ hb hc

set_option maxHeartbeats 0 in
private theorem choose_extension42 {x : ℤ} (hx : x ≠ 0) (hout : x ∉ A42) :
    ∃ B ⊆ A42, B.card = 16 ∧ SumFree (insert x B) := by
  by_cases hxT : x ∈ T₂
  · have check : ∀ z ∈ T₂, accepts C₂ z ∨ accepts C₃ z ∨ accepts C₄ z := by
      unfold accepts
      decide +kernel
    rcases check _ hxT with h | h | h
    · exact ⟨C₂, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
    · exact ⟨C₃, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
    · exact ⟨C₄, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
  · refine ⟨C₁, by decide +kernel, by decide +kernel, ?_⟩
    apply extend_first (U := insert 0 (A42 ∪ T₂)) hx
    · simp [hx, hout, hxT]
    · unfold SumFree
      decide +kernel
    · decide +kernel

/-- Every new nonzero integer forces a sum-free set of size seventeen. -/
theorem saturation42 (x : ℤ) (hx : x ≠ 0) (hout : x ∉ A42) :
    ∃ S ⊆ insert x A42, SumFree S ∧ S.card = 17 := by
  obtain ⟨B, hB, hcard, hsf⟩ := choose_extension42 hx hout
  refine ⟨insert x B, Finset.insert_subset_insert x hB, hsf, ?_⟩
  rw [Finset.card_insert_of_notMem (fun h => hout (hB h)), hcard]

/-- Adding one point can increase the optimum by at most one. -/
theorem extension_upper42 (x : ℤ) :
    ∀ S ⊆ insert x A42, SumFree S → S.card ≤ 17 := by
  intro S hS hsf
  have sub : S.erase x ⊆ A42 := by
    intro a ha
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
    exact (Finset.mem_insert.mp (hS ha)).resolve_left hne
  have free : SumFree (S.erase x) := by
    intro a ha b hb hc
    exact hsf _ (Finset.mem_erase.mp ha).2 _ (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hc).2
  have h := (Finset.pred_card_le_card_erase : S.card - 1 ≤ (S.erase x).card).trans
    (upper42 _ sub free)
  omega

#print axioms saturation42
#print axioms extension_upper42

end Erdos792

namespace Erdos792

/-!
## Saturation of the 45-element witness

The first choice leaves 32 possible obstructions outside the host and zero.
The other three choices deal with these remaining cases.
-/

private def D₁ : Finset ℤ :=
  ([-30, -26, -22, -14, -10, -6, -2, 2, 6, 10, 14, 18, 22, 30, 34,
    38, 50] : List ℤ).toFinset
private def D₂ : Finset ℤ :=
  ([-16, -15, -14, -13, -12, -11, -10, 11, 12, 14, 16, 17, 18, 19, 20,
    48, 50] : List ℤ).toFinset
private def D₃ : Finset ℤ :=
  ([-30, -26, -24, -22, -20, -5, -3, -1, 20, 22, 24, 28, 30, 32, 34,
    36, 38] : List ℤ).toFinset
private def D₄ : Finset ℤ :=
  ([-24, -22, -20, -16, -15, -14, -13, 14, 16, 17, 18, 19, 20, 22, 24,
    25, 60] : List ℤ).toFinset
private def T₃ : Finset ℤ :=
  ([-80, -76, -72, -68, -64, -60, -56, -52, -48, -44, -40, -36, -32, -28, -7,
    1, 3, 5, 7, 9, 15, 44, 52, 56, 64, 68, 72, 76, 80, 84, 88, 100] : List ℤ).toFinset

set_option maxHeartbeats 0 in
private theorem choose_extension45 {x : ℤ} (hx : x ≠ 0) (hout : x ∉ A45) :
    ∃ B ⊆ A45, B.card = 17 ∧ SumFree (insert x B) := by
  by_cases hxT : x ∈ T₃
  · have check : ∀ z ∈ T₃, accepts D₂ z ∨ accepts D₃ z ∨ accepts D₄ z := by
      unfold accepts
      decide +kernel
    rcases check _ hxT with h | h | h
    · exact ⟨D₂, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
    · exact ⟨D₃, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
    · exact ⟨D₄, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
  · refine ⟨D₁, by decide +kernel, by decide +kernel, ?_⟩
    apply extend_first (U := insert 0 (A45 ∪ T₃)) hx
    · simp [hx, hout, hxT]
    · unfold SumFree
      decide +kernel
    · decide +kernel

/-- Every new nonzero integer forces a sum-free set of size 18. -/
theorem saturation45 (x : ℤ) (hx : x ≠ 0) (hout : x ∉ A45) :
    ∃ S ⊆ insert x A45, SumFree S ∧ S.card = 18 := by
  obtain ⟨B, hB, hcard, hsf⟩ := choose_extension45 hx hout
  refine ⟨insert x B, Finset.insert_subset_insert x hB, hsf, ?_⟩
  rw [Finset.card_insert_of_notMem (fun h => hout (hB h)), hcard]

/-- Adding one point can increase the optimum by at most one. -/
theorem extension_upper45 (x : ℤ) :
    ∀ S ⊆ insert x A45, SumFree S → S.card ≤ 18 := by
  intro S hS hsf
  have sub : S.erase x ⊆ A45 := by
    intro a ha
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
    exact (Finset.mem_insert.mp (hS ha)).resolve_left hne
  have free : SumFree (S.erase x) := by
    intro a ha b hb hc
    exact hsf _ (Finset.mem_erase.mp ha).2 _ (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hc).2
  have h := (Finset.pred_card_le_card_erase : S.card - 1 ≤ (S.erase x).card).trans
    (upper45 _ sub free)
  omega

#print axioms saturation45
#print axioms extension_upper45

end Erdos792

namespace Erdos792

/-!
## Saturation of the 31-element witness

The first choice leaves 24 possible obstructions outside the host and zero.
The other three choices deal with these remaining cases.
-/

private def E₁ : Finset ℤ :=
  ([-22, -14, -10, -6, -2, 2, 6, 10, 14, 18, 30, 34] : List ℤ).toFinset
private def E₂ : Finset ℤ :=
  ([-16, -7, -6, -5, -4, 4, 6, 15, 16, 17, 18, 28] : List ℤ).toFinset
private def E₃ : Finset ℤ :=
  ([-16, -14, -11, -6, -4, 1, 4, 6, 9, 14, 16, 34] : List ℤ).toFinset
private def E₄ : Finset ℤ :=
  ([-22, -8, -7, -3, -2, 2, 8, 12, 17, 18, 28, 32] : List ℤ).toFinset
private def T₄ : Finset ℤ :=
  ([-56, -52, -48, -44, -40, -36, -32, -28, -24, -12, -1, 3, 5, 7, 24,
    36, 40, 44, 48, 52, 56, 60, 64, 68] : List ℤ).toFinset

set_option maxHeartbeats 0 in
private theorem choose_extension31 {x : ℤ} (hx : x ≠ 0) (hout : x ∉ A31) :
    ∃ B ⊆ A31, B.card = 12 ∧ SumFree (insert x B) := by
  by_cases hxT : x ∈ T₄
  · have check : ∀ z ∈ T₄, accepts E₂ z ∨ accepts E₃ z ∨ accepts E₄ z := by
      unfold accepts
      decide +kernel
    rcases check _ hxT with h | h | h
    · exact ⟨E₂, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
    · exact ⟨E₃, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
    · exact ⟨E₄, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
  · refine ⟨E₁, by decide +kernel, by decide +kernel, ?_⟩
    apply extend_first (U := insert 0 (A31 ∪ T₄)) hx
    · simp [hx, hout, hxT]
    · unfold SumFree
      decide +kernel
    · decide +kernel

/-- Every new nonzero integer forces a sum-free set of size 13. -/
theorem saturation31 (x : ℤ) (hx : x ≠ 0) (hout : x ∉ A31) :
    ∃ S ⊆ insert x A31, SumFree S ∧ S.card = 13 := by
  obtain ⟨B, hB, hcard, hsf⟩ := choose_extension31 hx hout
  refine ⟨insert x B, Finset.insert_subset_insert x hB, hsf, ?_⟩
  rw [Finset.card_insert_of_notMem (fun h => hout (hB h)), hcard]

/-- Adding one point can increase the optimum by at most one. -/
theorem extension_upper31 (x : ℤ) :
    ∀ S ⊆ insert x A31, SumFree S → S.card ≤ 13 := by
  intro S hS hsf
  have sub : S.erase x ⊆ A31 := by
    intro a ha
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
    exact (Finset.mem_insert.mp (hS ha)).resolve_left hne
  have free : SumFree (S.erase x) := by
    intro a ha b hb hc
    exact hsf _ (Finset.mem_erase.mp ha).2 _ (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hc).2
  have h := (Finset.pred_card_le_card_erase : S.card - 1 ≤ (S.erase x).card).trans
    (upper31 _ sub free)
  omega

#print axioms saturation31
#print axioms extension_upper31

end Erdos792

namespace Erdos792

/-!
## Saturation of the 39-element witness

The first choice leaves 26 possible obstructions outside the host and zero.
The other three choices deal with these remaining cases.
-/

private def F₁ : Finset ℤ :=
  ([-25, -9, -5, -3, 1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 27] : List ℤ).toFinset
private def F₂ : Finset ℤ :=
  ([-20, -9, -5, -3, 1, 3, 5, 7, 9, 20, 22, 24, 30, 32, 36] : List ℤ).toFinset
private def F₃ : Finset ℤ :=
  ([-20, -18, -16, -14, -12, -5, -3, 1, 3, 5, 12, 16, 18, 20, 27] : List ℤ).toFinset
private def F₄ : Finset ℤ :=
  ([-25, -10, -9, -6, 2, 5, 6, 9, 13, 17, 20, 21, 24, 32, 36] : List ℤ).toFinset
private def T₅ : Finset ℤ :=
  ([-52, -50, -46, -42, -40, -38, -36, -34, -32, -30, -28, -26, -24, -22, -2,
    14, 26, 28, 34, 38, 42, 44, 46, 48, 52, 54] : List ℤ).toFinset

set_option maxHeartbeats 0 in
private theorem choose_extension39 {x : ℤ} (hx : x ≠ 0) (hout : x ∉ A39) :
    ∃ B ⊆ A39, B.card = 15 ∧ SumFree (insert x B) := by
  by_cases hxT : x ∈ T₅
  · have check : ∀ z ∈ T₅, accepts F₂ z ∨ accepts F₃ z ∨ accepts F₄ z := by
      unfold accepts
      decide +kernel
    rcases check _ hxT with h | h | h
    · exact ⟨F₂, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
    · exact ⟨F₃, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
    · exact ⟨F₄, by decide +kernel, by decide +kernel,
        extend_accepted hx (by unfold SumFree; decide +kernel) h⟩
  · refine ⟨F₁, by decide +kernel, by decide +kernel, ?_⟩
    apply extend_first (U := insert 0 (A39 ∪ T₅)) hx
    · simp [hx, hout, hxT]
    · unfold SumFree
      decide +kernel
    · decide +kernel

/-- Every new nonzero integer forces a sum-free set of size 16. -/
theorem saturation39 (x : ℤ) (hx : x ≠ 0) (hout : x ∉ A39) :
    ∃ S ⊆ insert x A39, SumFree S ∧ S.card = 16 := by
  obtain ⟨B, hB, hcard, hsf⟩ := choose_extension39 hx hout
  refine ⟨insert x B, Finset.insert_subset_insert x hB, hsf, ?_⟩
  rw [Finset.card_insert_of_notMem (fun h => hout (hB h)), hcard]

/-- Adding one point can increase the optimum by at most one. -/
theorem extension_upper39 (x : ℤ) :
    ∀ S ⊆ insert x A39, SumFree S → S.card ≤ 16 := by
  intro S hS hsf
  have sub : S.erase x ⊆ A39 := by
    intro a ha
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
    exact (Finset.mem_insert.mp (hS ha)).resolve_left hne
  have free : SumFree (S.erase x) := by
    intro a ha b hb hc
    exact hsf _ (Finset.mem_erase.mp ha).2 _ (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hc).2
  have h := (Finset.pred_card_le_card_erase : S.card - 1 ≤ (S.erase x).card).trans
    (upper39 _ sub free)
  omega

#print axioms saturation39
#print axioms extension_upper39

end Erdos792

namespace Erdos792

/-!
## Normalization and an elementary lower bound

Averaging over dilates of a middle third is the classical approach of Erdős.
Choosing a common multiple P gives explicit inverses modulo 3P - 1, including
for the negative members of A.
-/

/-- Remove zero and trim to n elements, or adjoin zero to go the other way. -/
theorem f_normalize (n : ℕ) : f (n + 1) = fStar n := by
  unfold f fStar
  congr 1
  ext m
  rw [Set.mem_ofPred, Set.mem_ofPred]
  constructor
  · intro h A hA hz
    obtain ⟨B, hs, hf, hc⟩ := h (insert 0 A) (by rw [Finset.card_insert_of_notMem hz, hA])
    have hzero : (0 : ℤ) ∉ B := fun hb => sum_free hf 0 hb 0 hb (by simpa using hb)
    exact ⟨B, (Finset.subset_insert_iff_of_notMem hzero).mp hs, hf, hc⟩
  · intro h A hA
    have hc : n ≤ (A.erase 0).card := by
      by_cases hz : 0 ∈ A
      · rw [Finset.card_erase_of_mem hz, hA, Nat.add_sub_cancel]
      · rw [Finset.erase_eq_of_notMem hz, hA]
        exact Nat.le_succ _
    obtain ⟨A', hs, hc⟩ := Finset.exists_subset_card_eq hc
    obtain ⟨B, hb, hf, hc'⟩ := h A' hc (fun h => Finset.notMem_erase 0 A (hs h))
    exact ⟨B, hb.trans (hs.trans (Finset.erase_subset _ _)), hf, hc'⟩

private theorem multiple {A : Finset ℤ} (hz : 0 ∉ A) :
    ∃ P : ℤ, 0 < P ∧ ∀ x ∈ A, x ∣ P := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert x A _ ih =>
    have hx : x ≠ 0 := by
      intro h
      exact hz (h ▸ Finset.mem_insert_self x A)
    obtain ⟨P, hp, hd⟩ := ih (fun h => hz (Finset.mem_insert_of_mem h))
    have xp : (0 : ℤ) < x.natAbs := by
      have := Int.natAbs_pos.mpr hx
      omega
    refine ⟨↑x.natAbs * P, Int.mul_pos xp hp, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Int.dvd_mul_of_dvd_left (Int.dvd_natAbs.mpr (dvd_refl _))
    · exact Int.dvd_mul_of_dvd_right (hd _ hy)

private theorem sums_outside {P r s : ℤ} (hr : P ≤ r ∧ r < 2 * P)
    (hs : P ≤ s ∧ s < 2 * P) :
    ¬ (P ≤ (r + s) % (3 * P - 1) ∧ (r + s) % (3 * P - 1) < 2 * P) := by
  by_cases h : r + s < 3 * P - 1
  · rw [Int.emod_eq_of_lt (by omega) h]
    omega
  · rw [← Int.sub_emod_right (r + s) (3 * P - 1),
      Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- Every a dividing P has at least P multipliers t in [0, 3P - 1) with
a * t modulo 3P - 1 in [P, 2P). For a * v = P the multiplier 3v * x does
the job for the target residue x. -/
private theorem preimages {P a : ℤ} (hp : 0 < P) (ha : a ∣ P) :
    P.toNat ≤ (Finset.bipartiteAbove
      (fun a t : ℤ => P ≤ a * t % (3 * P - 1) ∧ a * t % (3 * P - 1) < 2 * P)
      (Finset.Ico 0 (3 * P - 1)) a).card := by
  obtain ⟨v, hv⟩ := ha
  let m := 3 * P - 1
  let g (x : ℤ) := (3 * v * x) % m
  have inv (x : ℤ) (hx : x ∈ Finset.Ico P (2 * P)) : a * g x % m = x := by
    have hx' := Finset.mem_Ico.mp hx
    have hval : a * (3 * v * x) = x + m * x := by
      rw [← Int.mul_assoc, Int.mul_left_comm a 3 v, ← hv,
        show 3 * P = 1 + m by omega, Int.add_mul, Int.one_mul]
    unfold g
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, hval, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have size : P.toNat = (Finset.Ico P (2 * P)).card := by
    rw [Int.card_Ico]
    omega
  rw [size]
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    refine (Finset.mem_bipartiteAbove _).mpr ⟨?_, ?_⟩
    · exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    · change P ≤ a * g x % m ∧ a * g x % m < 2 * P
      rw [inv x hx]
      exact Finset.mem_Ico.mp hx
  · intro x hx y hy he
    exact (inv x hx).symm.trans ((congrArg (fun u => a * u % m) he).trans (inv y hy))

/-- Double-count good pairs (a, t) before using that the middle third is sum-free. -/
theorem elementary_lower {A : Finset ℤ} (hz : 0 ∉ A) (ha : 0 < A.card) :
    ∃ B : Finset ℤ, B ⊆ A ∧ IsSumFree (B : Set ℤ) ∧ A.card / 3 + 1 ≤ B.card := by
  obtain ⟨P, hp, hd⟩ := multiple hz
  let T := Finset.Ico 0 (3 * P - 1)
  let r (a t : ℤ) : Prop := P ≤ a * t % (3 * P - 1) ∧ a * t % (3 * P - 1) < 2 * P
  have large : ∃ t ∈ T, A.card / 3 < (A.bipartiteBelow r t).card := by
    by_contra h
    have low : ∀ a ∈ A, P.toNat ≤ (T.bipartiteAbove r a).card :=
      fun a ha => preimages hp (hd a ha)
    have high : ∀ t ∈ T, (A.bipartiteBelow r t).card ≤ A.card / 3 :=
      fun t ht => Nat.le_of_not_gt (fun e => h ⟨t, ht, e⟩)
    have edge := Finset.card_mul_le_card_mul r low high
    have ht : T.card < 3 * P.toNat := by
      unfold T
      rw [Int.card_Ico]
      omega
    by_cases small : A.card / 3 = 0
    · rw [small, Nat.mul_zero] at edge
      exact (Nat.not_lt_of_ge edge) (Nat.mul_pos ha (by omega))
    · have hlt := Nat.mul_lt_mul_of_pos_right ht (show 0 < A.card / 3 by omega)
      have hd' : 3 * (A.card / 3) ≤ A.card := by omega
      rw [Nat.mul_right_comm] at hlt
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right P.toNat hd').trans edge)) hlt
  obtain ⟨t, _, hcard⟩ := large
  refine ⟨A.bipartiteBelow r t, Finset.filter_subset _ _, ?_, hcard⟩
  apply Set.disjoint_left.mpr
  intro z hs hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hs
  have rx := (Finset.mem_bipartiteBelow r |>.mp hx).2
  have ry := (Finset.mem_bipartiteBelow r |>.mp hy).2
  have rz := (Finset.mem_bipartiteBelow r |>.mp hz).2
  dsimp only [r] at rx ry rz
  rw [Int.add_mul, Int.add_emod] at rz
  exact sums_outside rx ry rz

/-- The classical averaging bound in the nonzero convention. -/
theorem fStar_lower {n : ℕ} (hn : 0 < n) : n / 3 + 1 ≤ fStar n := by
  unfold fStar
  apply le_csSup
  · refine ⟨n, ?_⟩
    intro m hm
    let A : Finset ℤ := Finset.Ico 1 ((n : ℤ) + 1)
    have hc : A.card = n := by
      unfold A
      rw [Int.card_Ico]
      omega
    obtain ⟨S, hs, _, hm'⟩ := hm A hc (by simp [A])
    exact (hm'.trans (Finset.card_le_card hs)).trans hc.le
  · intro A hc hz
    have h := elementary_lower hz (by omega)
    rw [hc] at h
    exact h

theorem lower34 : 12 ≤ fStar 34 ∧ 12 ≤ f 35 := by
  rw [show 35 = (34 : ℕ) + 1 from rfl, f_normalize]
  have h := fStar_lower (n := 34) (by decide)
  exact ⟨h, h⟩

#print axioms f_normalize
#print axioms fStar_lower
#print axioms lower34

end Erdos792

namespace Erdos792

/-!
## A uniform bound from disjoint dilations

For each integer n from 16 through 60, choose a host of size at least n whose
largest sum-free subset has size at most floor((17n + 54) / 45). Restricting
to a subset preserves any upper bound. Adding a 45-element host increases the
bound by 17, so this covers every n from 16 onwards. Below 16 the same formula
works except possibly at 15.
-/

theorem HasHost.restrict {d e n : ℕ} (h : HasHost d e) (hnd : n ≤ d) : HasHost n e := by
  obtain ⟨A, hd, hz, hb⟩ := h
  obtain ⟨B, hs, hc⟩ := Finset.exists_subset_card_eq (hnd.trans hd.ge)
  exact ⟨B, hc, fun h => hz (hs h), fun S hS => hb S (hS.trans hs)⟩

private theorem fromCodes {C k n : ℕ} {xs : List ℕ}
    (cap : ∀ v ∈ xs, v ≤ 2 * C) (card : (values C xs).card = n)
    (nz : 0 ∉ values C xs) (computed : run C xs.length 0 0 xs k = true) :
    HasHost n k :=
  ⟨values C xs, card, nz, bound cap computed⟩

private theorem host2 : HasHost 2 1 := by
  apply fromCodes (C := 2) (xs := [3, 4]) <;> decide +kernel

/-- Klarner's example {2, 3, 4, 5, 6, 8, 10}. -/
private theorem host7 : HasHost 7 3 := by
  apply fromCodes (C := 10) (xs := [12, 13, 14, 15, 16, 18, 20]) <;> decide +kernel

/-- The example {1, 2, 3, 4, 5, 6, 8, 9, 10, 18} of Malouf and Füredi,
as reported by Eberhard, Green and Manners (2014). -/
private theorem host10 : HasHost 10 4 := by
  apply fromCodes (C := 18) (xs := [19, 20, 21, 22, 23, 24, 26, 27, 28, 36]) <;>
    decide +kernel

set_option maxHeartbeats 0 in
/-- The signed 23-element example of Martini, from
https://github.com/rolottr/erdos-792-exact-f23-f26. Codes add 30. -/
private theorem host23 : HasHost 23 9 := by
  apply fromCodes (C := 30) (xs := [29, 28, 32, 27, 26, 34, 25, 24, 23, 22, 38, 39,
    20, 40, 41, 18, 16, 45, 14, 48, 50, 52, 60]) <;> decide +kernel

set_option maxHeartbeats 0 in
/-- The signed 26-element example of Martini, published at
https://erdosproblemaday.com/submission/sfuhwg. Codes add 30 to each integer. -/
private theorem host26 : HasHost 26 10 := by
  apply fromCodes (C := 30) (xs := [31, 28, 32, 27, 26, 34, 35, 24, 36, 23, 22, 38,
    21, 20, 40, 19, 18, 42, 16, 15, 46, 12, 10, 8, 6, 0]) <;> decide +kernel

private theorem endpoint {d e n m : ℕ} (h : HasHost d e) (h₁ : n ≤ d + 45 * m)
    (h₂ : e + 17 * m ≤ (17 * n + 54) / 45) : fStar n ≤ (17 * n + 54) / 45 :=
  ((h.add (host45.repeat m)).restrict h₁).bounds.1.trans h₂

/-- Uniform nonzero bound above the first fifteen inputs. -/
theorem uniform {n : ℕ} (hn : 16 ≤ n) : fStar n ≤ (17 * n + 54) / 45 := by
  let m := (n - 16) / 45
  have hlo : 16 + 45 * m ≤ n := by omega
  have hhi : n ≤ 60 + 45 * m := by omega
  by_cases h17 : n ≤ 17 + 45 * m
  · exact endpoint (d := 17) (e := 7) (host10.add host7) h17 (by omega)
  by_cases h20 : n ≤ 20 + 45 * m
  · exact endpoint (d := 20) (e := 8) (host10.add host10) h20 (by omega)
  by_cases h23 : n ≤ 23 + 45 * m
  · exact endpoint (d := 23) (e := 9) host23 h23 (by omega)
  by_cases h26 : n ≤ 26 + 45 * m
  · exact endpoint (d := 26) (e := 10) host26 h26 (by omega)
  by_cases h28 : n ≤ 28 + 45 * m
  · exact endpoint (d := 28) (e := 11) (host26.add host2) h28 (by omega)
  by_cases h31 : n ≤ 31 + 45 * m
  · exact endpoint (d := 31) (e := 12) host31 h31 (by omega)
  by_cases h34 : n ≤ 34 + 45 * m
  · exact endpoint (d := 34) (e := 13) host34 h34 (by omega)
  by_cases h36 : n ≤ 36 + 45 * m
  · exact endpoint (d := 36) (e := 14) (host34.add host2) h36 (by omega)
  by_cases h39 : n ≤ 39 + 45 * m
  · exact endpoint (d := 39) (e := 15) host39 h39 (by omega)
  by_cases h42 : n ≤ 42 + 45 * m
  · exact endpoint (d := 42) (e := 16) host42 h42 (by omega)
  by_cases h45 : n ≤ 45 + 45 * m
  · exact endpoint (d := 45) (e := 17) host45 h45 (by omega)
  by_cases h47 : n ≤ 47 + 45 * m
  · exact endpoint (d := 47) (e := 18) (host45.add host2) h47 (by omega)
  by_cases h49 : n ≤ 49 + 45 * m
  · exact endpoint (d := 49) (e := 19) ((host45.add host2).add host2) h49 (by omega)
  by_cases h52 : n ≤ 52 + 45 * m
  · exact endpoint (d := 52) (e := 20) (host45.add host7) h52 (by omega)
  by_cases h55 : n ≤ 55 + 45 * m
  · exact endpoint (d := 55) (e := 21) (host45.add host10) h55 (by omega)
  by_cases h57 : n ≤ 57 + 45 * m
  · exact endpoint (d := 57) (e := 22) ((host45.add host10).add host2) h57 (by omega)
  exact endpoint (d := 60) (e := 23) (host34.add host26) hhi (by omega)

/-- The same estimate at all inputs other than the possible exception n = 15. -/
theorem uniform_except {n : ℕ} (hn : n ≠ 15) : fStar n ≤ (17 * n + 54) / 45 := by
  by_cases ht : 16 ≤ n
  · exact uniform ht
  by_cases h2 : n ≤ 2
  · exact (host2.restrict h2).bounds.1.trans (by omega)
  by_cases h4 : n ≤ 4
  · exact ((host2.add host2).restrict h4).bounds.1.trans (by omega)
  by_cases h7 : n ≤ 7
  · exact (host7.restrict h7).bounds.1.trans (by omega)
  by_cases h10 : n ≤ 10
  · exact (host10.restrict h10).bounds.1.trans (by omega)
  by_cases h12 : n ≤ 12
  · exact ((host10.add host2).restrict h12).bounds.1.trans (by omega)
  have h14 : n ≤ 14 := by omega
  exact (((host10.add host2).add host2).restrict h14).bounds.1.trans (by omega)

/-- A bound for every cardinality, including the case n = 15. -/
theorem uniform_all (n : ℕ) : fStar n ≤ (17 * n + 60) / 45 := by
  by_cases h : n = 15
  · subst n
    exact ((host10.add host7).restrict (show 15 ≤ 17 by decide)).bounds.1
  exact (uniform_except h).trans (by omega)

/-- Translation to the zero-allowed convention. -/
theorem uniform_zero {n : ℕ} (hn : 17 ≤ n) : f n ≤ (17 * n + 37) / 45 := by
  have h := uniform (n := n - 1) (by omega)
  rw [← f_normalize, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  omega

#print axioms uniform
#print axioms uniform_except
#print axioms uniform_all
#print axioms uniform_zero

end Erdos792
