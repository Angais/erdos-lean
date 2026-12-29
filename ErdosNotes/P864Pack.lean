import ErdosNotes.P864Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Simultaneous deletion for a disjoint family

For each index i we start with a set B i of marks in [0,m). For a candidate
reflection sum D in [3m−2t,3m−t), any obstruction x+y+z = D+w uses three
marks in the last 2t positions and one in the first 2t positions.

For the few indices whose endpoint count exceeds b we delete every lower
endpoint. In the remaining classes we count all quadruples in the product
of the endpoint intervals. Each quadruple contributes to at most one D.
Choosing D by averaging thus bounds the total number of obstructions. We
delete only the corresponding w's, preserving disjointness of all classes.
-/

set_option autoImplicit false

namespace Erdos864.Folding

open Finset

private def lowerMarks (B : Finset ℕ) (t : ℕ) := B.filter fun x => x < 2*t

private def upperMarks (B : Finset ℕ) (m t : ℕ) := B.filter fun x => m-2*t ≤ x

def endCount (B : Finset ℕ) (m t : ℕ) :=
  (lowerMarks B t).card + (upperMarks B m t).card

private def boxes (B : Finset ℕ) (m t : ℕ) :=
  upperMarks B m t ×ˢ upperMarks B m t ×ˢ upperMarks B m t ×ˢ lowerMarks B t

private def obstructionSum (q : ℕ × ℕ × ℕ × ℕ) :=
  q.1 + q.2.1 + q.2.2.1 - q.2.2.2

private def hits (B : Finset ℕ) (m t D : ℕ) :=
  (boxes B m t).filter fun q => obstructionSum q = D

private theorem sum_hits {B : Finset ℕ} {m t b : ℕ} (C : Finset ℕ)
    (h : endCount B m t ≤ b) :
    (∑ D ∈ C, (hits B m t D).card) ≤ b^4 := by
  unfold hits
  rw [sum_card_fiberwise_eq_card_filter]
  apply (card_filter_le _ _).trans
  unfold endCount at h
  have hl : (lowerMarks B t).card ≤ b := by omega
  have hu : (upperMarks B m t).card ≤ b := by omega
  simp only [boxes, card_product]
  simpa only [Nat.pow_succ, Nat.pow_zero, one_mul, Nat.mul_assoc] using
    Nat.mul_le_mul hu (Nat.mul_le_mul hu (Nat.mul_le_mul hu hl))

/-- Average a nonnegative cost over the t candidate sums D. -/
private theorem common_sum {I : Finset ℕ} {m t d u : ℕ} {g : ℕ → ℕ → ℕ}
    (ht : 0 < t) (hm : 2*t < m)
    (h : ∀ i ∈ I, d * (∑ D ∈ Ico (3*m-2*t) (3*m-t), g i D) ≤ t * u) :
    ∃ D : ℕ, 3*m-2*t ≤ D ∧ D < 3*m-t ∧ d * (∑ i ∈ I, g i D) ≤ I.card * u := by
  let C := Ico (3*m-2*t) (3*m-t)
  have hc : C.card = t := by
    unfold C
    rw [Nat.card_Ico]
    omega
  have hn : C.Nonempty := card_pos.mp (hc.symm ▸ ht)
  have hs : (∑ D ∈ C, d * (∑ i ∈ I, g i D)) ≤ ∑ _D ∈ C, I.card * u := by
    calc
      _ = ∑ i ∈ I, d * (∑ D ∈ C, g i D) := by
        rw [← mul_sum, sum_comm, mul_sum]
      _ ≤ ∑ _i ∈ I, t * u := sum_le_sum h
      _ = ∑ _D ∈ C, I.card * u := by
        rw [sum_const_nat (m := t*u) (fun _ _ => rfl),
          sum_const_nat (m := I.card*u) (fun _ _ => rfl), hc]
        ring
  obtain ⟨D, hD, hcost⟩ := exists_le_of_sum_le hn hs
  exact ⟨D, (mem_Ico.mp hD).1, (mem_Ico.mp hD).2, hcost⟩

private def deleted (B : Finset ℕ) (m t b D : ℕ) :=
  if endCount B m t > b then lowerMarks B t
  else (hits B m t D).image fun q => q.2.2.2

private def kept (B : Finset ℕ) (m t b D : ℕ) :=
  B \ deleted B m t b D

private theorem kept_spec {m t b D : ℕ} {B : Finset ℕ}
    (hm : 2*t < m) (hB : B ⊆ range m) (hD : 3*m-2*t ≤ D) :
    kept B m t b D ⊆ B ∧ B.card ≤ (kept B m t b D).card + (deleted B m t b D).card ∧
      AvoidThree (· ∈ kept B m t b D) D ∧ (∀ x ∈ kept B m t b D, 2*x < D) := by
  have bound : ∀ a ∈ B, a < m := fun a ha => mem_range.mp (hB ha)
  refine ⟨sdiff_subset, card_le_card_sdiff_add_card, ?_, ?_⟩
  · intro x y z w hx hy hz hw h
    obtain ⟨bx, _⟩ := mem_sdiff.mp hx
    obtain ⟨by', _⟩ := mem_sdiff.mp hy
    obtain ⟨bz, _⟩ := mem_sdiff.mp hz
    obtain ⟨bw, nw⟩ := mem_sdiff.mp hw
    have := bound x bx
    have := bound y by'
    have := bound z bz
    apply nw
    have lw : w ∈ lowerMarks B t := mem_filter.mpr ⟨bw, by omega⟩
    unfold deleted
    split
    · exact lw
    · refine mem_image.mpr ⟨(x,y,z,w), mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact mem_product.mpr ⟨mem_filter.mpr ⟨bx, by dsimp; omega⟩,
          mem_product.mpr ⟨mem_filter.mpr ⟨by', by dsimp; omega⟩,
            mem_product.mpr ⟨mem_filter.mpr ⟨bz, by dsimp; omega⟩, lw⟩⟩⟩
      · change x + y + z - w = D
        omega
  · intro x hx
    have := bound x (mem_sdiff.mp hx).1
    omega

/-- For screened families we can retain every index, charging the endpoint
count on exceptional rows and averaging the deletions on the other rows.
Here q bounds the total exceptional endpoint count and r/d the average
additional loss per index. The cost c i counts marks actually removed. -/
theorem thin_all {I : Finset ℕ} {B : ℕ → Finset ℕ} {m t b r d q : ℕ}
    (ht : 0 < t) (hm : 2*t < m)
    (hB : ∀ i ∈ I, B i ⊆ range m) (disj : (I : Set ℕ).PairwiseDisjoint B)
    (hpenalty : (∑ i ∈ I, if endCount (B i) m t > b then endCount (B i) m t else 0) ≤ q)
    (hbudget : d*b^4 ≤ t*r) :
    ∃ (D : ℕ) (A : ℕ → Finset ℕ) (c : ℕ → ℕ),
      3*m-2*t ≤ D ∧ D < 3*m-t ∧ (I : Set ℕ).PairwiseDisjoint A ∧
      d * (∑ i ∈ I, c i) ≤ d*q + I.card*r ∧ ∀ i ∈ I,
        A i ⊆ B i ∧ (A i).card + c i = (B i).card ∧
          c i ≤ ((B i).filter fun x => x < 2*t).card ∧
          AvoidThree (· ∈ A i) D ∧ (∀ x ∈ A i, 2*x < D) := by
  let fee := fun i => if endCount (B i) m t > b then endCount (B i) m t else 0
  let g := fun i D => if endCount (B i) m t > b then 0 else (hits (B i) m t D).card
  have hg : ∀ i ∈ I, d * (∑ D ∈ Ico (3*m-2*t) (3*m-t), g i D) ≤ t*r := by
    intro i _
    by_cases h : endCount (B i) m t > b
    · simp [g, h]
    · simp only [g, ite_eq_right h]
      exact (Nat.mul_le_mul_left d (sum_hits _ (Nat.le_of_not_gt h))).trans hbudget
  obtain ⟨D, hd0, hd1, hD⟩ := common_sum ht hm hg
  let A := fun i => kept (B i) m t b D
  let c := fun i => (B i).card - (A i).card
  have ha : ∀ i, A i ⊆ B i := fun _ => sdiff_subset
  have hk : ∀ i ∈ I, c i ≤ fee i + g i D := by
    intro i hi
    have hc : c i ≤ (deleted (B i) m t b D).card :=
      Nat.sub_le_iff_le_add'.mpr (kept_spec hm (hB i hi) hd0).2.1
    apply hc.trans
    unfold deleted fee g
    split
    · unfold endCount
      omega
    · rw [Nat.zero_add]
      exact card_image_le
  refine ⟨D, A, c, hd0, hd1, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    exact Disjoint.mono (ha i) (ha j) (disj hi hj hij)
  · apply (Nat.mul_le_mul_left d (sum_le_sum hk)).trans
    rw [sum_add_distrib, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left d hpenalty) hD
  · intro i hi
    obtain ⟨hsub,_,havoid,hsmall⟩ := kept_spec (b := b) hm (hB i hi) hd0
    have hc : c i ≤ (deleted (B i) m t b D).card :=
      Nat.sub_le_iff_le_add'.mpr (kept_spec hm (hB i hi) hd0).2.1
    have low : deleted (B i) m t b D ⊆ lowerMarks (B i) t := by
      unfold deleted
      split
      · exact Subset.rfl
      · intro w hw
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
        exact (mem_product.mp (mem_product.mp (mem_product.mp (mem_filter.mp hq).1).2).2).2
    exact ⟨hsub, Nat.add_sub_of_le (card_le_card hsub), hc.trans (card_le_card low),
      havoid, hsmall⟩

#print axioms thin_all

end Erdos864.Folding
