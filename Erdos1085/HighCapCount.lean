import Erdos1085.HighCapDefs

/-!
# Counting singleton and doubleton columns at a cutoff

Columns meeting the discarded positions are charged to incidences there.
A discarded position of capacity c accounts for at most c columns, so its
contribution beyond the two columns already budgeted is at most c − 2
with truncated subtraction.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High
open Erdos1085.SecondRow

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {B : Finset ι} {L : ℕ}

private theorem cap_row (hrow : ∀ i, #(row M i) ≤ L) (B : Finset ι) (i : ι) :
    #{j ∈ singles M B ∪ doubles M B | M i j ≠ 0} ≤ cap M B L i := by
  apply le_min
  · exact (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hrow i)
  · rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    change singleAt M B i + a M B i ≤ _
    omega

private theorem lost_columns (hrow : ∀ i, #(row M i) ≤ L) (B : Finset ι) (s : ℕ) :
    #((singles M B ∪ doubles M B) \ capColumns M B L s) ≤
      ∑ i ∈ B \ capGood M B L s, cap M B L i := by
  let A := B \ capGood M B L s
  let D := singles M B ∪ doubles M B
  let J := D \ capColumns M B L s
  calc
    #J = ∑ _j ∈ J, (1 : ℕ) := by simp
    _ ≤ ∑ j ∈ J, #(col M A j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hjd, hjg⟩ := Finset.mem_sdiff.mp hj
      have hn : ¬ col M B j ⊆ capGood M B L s := fun h =>
        hjg (Finset.mem_filter.mpr ⟨hjd, h⟩)
      obtain ⟨i, hi, hb⟩ := Finset.not_subset.mp hn
      obtain ⟨hiB, hne⟩ := Finset.mem_filter.mp hi
      exact Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiB, hb⟩, hne⟩⟩
    _ ≤ ∑ j ∈ D, #(col M A j) := Finset.sum_le_sum_of_subset Finset.sdiff_subset
    _ = ∑ i ∈ A, #{j ∈ D | M i j ≠ 0} := by
      simp only [col, Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => cap_row hrow B i

theorem threshold_cap_adjust (M : Matrix ι ι ℝ) (B : Finset ι) (L s : ℕ) :
    2 * #(capGood M B L s) + (∑ i ∈ B \ capGood M B L s, cap M B L i) ≤
      2 * #B + ∑ i ∈ B, if cap M B L i ≤ s then cap M B L i - 2 else 0 := by
  let A := B \ capGood M B L s
  have he : A = B.filter fun i => cap M B L i ≤ s := by
    ext i
    by_cases h : i ∈ B <;> simp [A, capGood, h]
  have hc : #A + #(capGood M B L s) = #B :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have ht : (∑ i ∈ A, cap M B L i) ≤ 2 * #A + ∑ i ∈ A, (cap M B L i - 2) := by
    calc
      _ ≤ ∑ i ∈ A, (2 + (cap M B L i - 2)) := Finset.sum_le_sum fun i _ => by omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp [mul_comm]
  rw [← Finset.sum_filter, ← he]
  change 2 * _ + (∑ i ∈ A, cap M B L i) ≤ _
  omega

/-- Count all small columns from the proportionality bound on the
retained positions and the number of exceptional rows outside the basis. -/
theorem high_cap_count {s : ℕ} (hrow : ∀ i, #(row M i) ≤ L)
    (hpr : #((capColumns M B L s).filter fun v => v ∈ B ∨ L + u M B v + 1 ≤ 2*s)
      ≤ 2 * #(capGood M B L s)) :
    #(singles M B) + #(doubles M B) ≤ 2 * #B +
      (∑ i ∈ B, if cap M B L i ≤ s then cap M B L i - 2 else 0) +
      #{v ∈ (Finset.univ \ B) | 2*s < L + u M B v + 1} := by
  let R := capColumns M B L s
  let P := R.filter fun v => v ∈ B ∨ L + u M B v + 1 ≤ 2*s
  let E := (Finset.univ \ B).filter fun v => 2*s < L + u M B v + 1
  have hsub : R ⊆ P ∪ E := by
    intro v hv
    by_cases h : v ∈ B ∨ L + u M B v + 1 ≤ 2*s
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hv, h⟩))
    · push Not at h
      exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.1⟩, h.2⟩))
  have hr : #R ≤ 2 * #(capGood M B L s) + #E :=
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_right hpr _)
  have hd : Disjoint (singles M B) (doubles M B) := by
    refine Finset.disjoint_left.mpr fun j hj hk => ?_
    have h₁ := (Finset.mem_filter.mp hj).2
    have h₂ := (Finset.mem_filter.mp hk).2
    omega
  have hc : #((singles M B ∪ doubles M B) \ R) + #R =
      #(singles M B) + #(doubles M B) :=
    (Finset.card_sdiff_add_card_eq_card (show R ⊆ singles M B ∪ doubles M B
      from Finset.filter_subset _ _)).trans (Finset.card_union_of_disjoint hd)
  have h₁ := lost_columns hrow B s
  have h₂ := threshold_cap_adjust M B L s
  change #((singles M B ∪ doubles M B) \ R) ≤ _ at h₁
  change _ ≤ _ + #E
  omega

#print axioms high_cap_count

end Erdos1085.High
