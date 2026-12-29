import Erdos1085.HighAvgDefs

/-!
# Incidence counts for the high-slope bound

A set of rows meets at most L times its cardinality many columns.
We use this first on the positions without singleton columns, then
on those outside the set of good positions. Each doubleton contributes
exactly two incidences to the sum of the degrees a.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High
open Erdos1085.SecondRow

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {B : Finset ι} {L : ℕ}

private theorem incidence_bound (hrow : ∀ i, #(row M i) ≤ L) (A J : Finset ι) :
    (∑ j ∈ J, #(col M A j)) ≤ L * #A := by
  simp only [col, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i ∈ A, L := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.card_filter]
      exact (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_univ J))).trans (hrow i)
    _ = _ := by simp [mul_comm]

private theorem touched_bound (hrow : ∀ i, #(row M i) ≤ L) (A J : Finset ι)
    (htouch : ∀ j ∈ J, ∃ i ∈ A, M i j ≠ 0) : #J ≤ L * #A := by
  calc
    _ = ∑ _j ∈ J, (1 : ℕ) := by simp
    _ ≤ ∑ j ∈ J, #(col M A j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨i, hi, hn⟩ := htouch j hj
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
    _ ≤ _ := incidence_bound hrow A J

private theorem double_incidence (hrow : ∀ i, #(row M i) ≤ L) (B : Finset ι) :
    (∑ i ∈ B, (L - a M B i)) + 2 * #(doubles M B) = L * #B := by
  have ha : ∀ i, a M B i ≤ L := fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter
      (fun j => M i j ≠ 0) (Finset.subset_univ (doubles M B)))).trans (hrow i)
  have he : (∑ i ∈ B, a M B i) = ∑ j ∈ doubles M B, #(col M B j) := by
    simp only [a, col, Finset.card_filter]
    rw [Finset.sum_comm]
  have hs : (∑ i ∈ B, a M B i) = 2 * #(doubles M B) := by
    rw [he]
    calc
      _ = ∑ _j ∈ doubles M B, (2 : ℕ) := Finset.sum_congr rfl fun _ hj =>
        (Finset.mem_filter.mp hj).2
      _ = _ := by simp [mul_comm]
  rw [← hs, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ B, L := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
    _ = _ := by simp [mul_comm]

/-- Every doubleton avoiding the set of good columns uses a position
outside the good ones. -/
private theorem good_lower (hrow : ∀ i, #(row M i) ≤ L) (B : Finset ι) :
    #(doubles M B) ≤ #(goodCols M B L) + L * #(B \ good M B L) := by
  have hsub : goodCols M B L ⊆ doubles M B := Finset.filter_subset _ _
  have bound : #(doubles M B \ goodCols M B L) ≤ L * #(B \ good M B L) := by
    refine touched_bound hrow _ _ fun j hj => ?_
    obtain ⟨hjd, hjg⟩ := Finset.mem_sdiff.mp hj
    have hn : ¬ col M B j ⊆ good M B L := fun h =>
      hjg (Finset.mem_filter.mpr ⟨hjd, h⟩)
    obtain ⟨i, hi, hb⟩ := Finset.not_subset.mp hn
    obtain ⟨hiB, hne⟩ := Finset.mem_filter.mp hi
    exact ⟨i, Finset.mem_sdiff.mpr ⟨hiB, hb⟩, hne⟩
  have := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- The two support counts, the doubleton bound, the total deficit,
and the lower bound for the number of good columns. -/
theorem high_counts (hfree : Free M B) (hrow : ∀ i, #(row M i) ≤ L) :
    2 * Fintype.card ι ≤ L * #B + #(singles M B) ∧
    3 * Fintype.card ι ≤ L * #B + 2 * #(singles M B) + #(doubles M B) ∧
    #(doubles M B) ≤ L * (#B - #(singles M B)) ∧
    (∑ i ∈ B, (L - a M B i)) + 2 * #(doubles M B) = L * #B ∧
    #(doubles M B) ≤ #(goodCols M B L) + L * #(B \ good M B L) := by
  have htot := incidence_bound hrow B Finset.univ
  obtain ⟨h₂, h₃⟩ := col_sums hfree
  refine ⟨by omega, by omega, ?_, double_incidence hrow B, good_lower hrow B⟩
  have hcov : #(doubles M B) ≤ L * #(B \ occupied M B) := by
    refine touched_bound hrow _ _ fun j hj => ?_
    obtain ⟨i, hi, hcol⟩ := double_touch hfree hj
    exact ⟨i, hi, (Finset.mem_filter.mp hcol).2⟩
  refine hcov.trans (Nat.mul_le_mul_left L ?_)
  rw [Finset.card_sdiff_of_subset (show occupied M B ⊆ B from Finset.filter_subset _ _)]
  exact Nat.sub_le_sub_left (singleton_bound hfree) _

/-- Every doubleton outside the selected columns contributes at least
one incidence at a position of degree at most half the cutoff. -/
theorem high_double_lower {t : ℕ} (M : Matrix ι ι ℝ) (B : Finset ι) :
    2 * #(doubles M B) ≤ 2 * #(columnsAt M B t) + t * #(B \ goodAt M B t) := by
  let A := B \ goodAt M B t
  let J := doubles M B \ columnsAt M B t
  have hsub : columnsAt M B t ⊆ doubles M B := Finset.filter_subset _ _
  have hlow : #J ≤ ∑ i ∈ A, a M B i := by
    calc
      _ = ∑ _j ∈ J, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ J, #(col M A j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hjd, hjg⟩ := Finset.mem_sdiff.mp hj
        have hn : ¬ col M B j ⊆ goodAt M B t := fun h =>
          hjg (Finset.mem_filter.mpr ⟨hjd, h⟩)
        obtain ⟨i, hi, hb⟩ := Finset.not_subset.mp hn
        obtain ⟨hiB, hne⟩ := Finset.mem_filter.mp hi
        exact Finset.card_pos.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiB, hb⟩, hne⟩⟩
      _ ≤ ∑ j ∈ doubles M B, #(col M A j) :=
        Finset.sum_le_sum_of_subset Finset.sdiff_subset
      _ = _ := by
        simp only [a, col, Finset.card_filter]
        rw [Finset.sum_comm]
  have hbound : 2 * #J ≤ t * #A := by
    refine (Nat.mul_le_mul_left 2 hlow).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i ∈ A, t := by
        refine Finset.sum_le_sum fun i hi => le_of_not_gt fun h =>
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, h⟩)
      _ = _ := by simp [mul_comm]
  have he : #J + #(columnsAt M B t) = #(doubles M B) :=
    Finset.card_sdiff_add_card_eq_card hsub
  change _ ≤ _ + t * #A
  omega

#print axioms high_counts
#print axioms high_double_lower

end Erdos1085.High
