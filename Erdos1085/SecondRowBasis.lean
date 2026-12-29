import Erdos1085.BandShort
import Erdos1085.UpperBound

/-!
A finite family of vectors has a basis adapted to decreasing weight thresholds.
We use this with the rows of the distance matrix and weights given by the deficit from a common degree bound.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
open Classical

namespace Erdos1085
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- At each step extend an independent family to span exactly the new layer. -/
private theorem weight_basis_aux (v : ι → V) (w : ι → ℕ) {m : ℕ} (hw : ∀ i, w i ≤ m) :
    ∃ B : Set ι, LinearIndepOn ℝ v B ∧
      ∀ k : ℕ, v '' {i | k ≤ w i} ⊆ Submodule.span ℝ (v '' {i | i ∈ B ∧ k ≤ w i}) := by
  let S := fun k : ℕ => {i | k ≤ w i}
  let good := fun n : ℕ => ∃ B : Set ι, B ⊆ S n ∧ LinearIndepOn ℝ v B ∧
    ∀ k : ℕ, n ≤ k → v '' S k ⊆ Submodule.span ℝ (v '' {i | i ∈ B ∧ k ≤ w i})
  have endPt : good (m+1) := by
    refine ⟨∅, Set.empty_subset _, linearIndepOn_empty ℝ v, ?_⟩
    rintro k hk _ ⟨i, hi, rfl⟩
    change k ≤ w i at hi
    have := hw i
    omega
  have step : ∀ n : ℕ, n < m+1 → 0 ≤ n → good (n+1) → good n := by
    rintro n _ _ ⟨B,hB,hi,hspan⟩
    have hsub : B ⊆ S n := fun i h => Nat.le_of_succ_le (hB h)
    obtain ⟨C,hC,hBC,hcover,hli⟩ := exists_linearIndepOn_extension hi hsub
    refine ⟨C,hC,hli,?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | h
    · exact Set.Subset.trans hcover (Submodule.span_mono
        (Set.image_mono fun i h => ⟨h, hC h⟩))
    · exact Set.Subset.trans (hspan k h) (Submodule.span_mono
        (Set.image_mono fun i h => ⟨hBC h.1, h.2⟩))
  obtain ⟨B,_,hi,hspan⟩ := Nat.decreasingInduction' (motive := good) step
    (Nat.zero_le (m+1)) endPt
  exact ⟨B,hi,fun k => hspan k (Nat.zero_le k)⟩

private theorem sum_by_weight (w : ι → ℕ) {m : ℕ} (hw : ∀ i, w i ≤ m) (A : Finset ι) :
    ∑ i ∈ A, w i = ∑ t ∈ Finset.range m, #{i ∈ A | t+1 ≤ w i} := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  have hf : {t ∈ Finset.range m | t + 1 ≤ w i} = Finset.range (w i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    have := hw i
    omega
  rw [hf, Finset.card_range]

/-- The basis chosen by the weight filtration captures the same fraction
of the total weight as the lower bound on each nonempty level's rank. -/
theorem weight_basis [Fintype ι] [FiniteDimensional ℝ V] (v : ι → V) (w : ι → ℕ)
    {m : ℕ} (hw : ∀ i, w i ≤ m) (a b : ℕ)
    (hprefix : ∀ S : Finset ι, (∀ i ∈ S, 0 < w i) →
      a * #S ≤ b * finrank ℝ (Submodule.span ℝ (v '' (S : Set ι)))) :
    ∃ B : Finset ι, LinearIndepOn ℝ v (B : Set ι) ∧
      Set.range v ⊆ Submodule.span ℝ (v '' (B : Set ι)) ∧
      a * (∑ i, w i) ≤ b * (∑ i ∈ B, w i) := by
  obtain ⟨B, hi, hspan⟩ := weight_basis_aux v w hw
  refine ⟨B.toFinset, by simpa only [Set.coe_toFinset], ?_, ?_⟩
  · simpa using hspan 0
  rw [sum_by_weight w hw, sum_by_weight w hw B.toFinset, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  let S := Finset.univ.filter fun i => t+1 ≤ w i
  let C := B.toFinset.filter fun i => t+1 ≤ w i
  have hS : ∀ i ∈ S, 0 < w i :=
    fun i hi' => Nat.zero_lt_of_lt (Finset.mem_filter.mp hi').2
  have hs : Submodule.span ℝ (v '' (S : Set ι)) ≤ Submodule.span ℝ (v '' (C : Set ι)) := by
    apply Submodule.span_le.mpr
    simpa [S, C, Finset.coe_filter] using hspan (t+1)
  have hc : finrank ℝ (Submodule.span ℝ (v '' (C : Set ι))) ≤ #C := by
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  exact (hprefix S hS).trans (Nat.mul_le_mul_left b ((Submodule.finrank_mono hs).trans hc))

end Erdos1085
