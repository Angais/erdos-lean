import Erdos1085.SecondRowCount

/-!
# A row basis adapted to singleton columns

Choose a basis of the row space from among the rows of the given matrix,
maximizing the number of columns supported at exactly one basis position.
Any position with nonzero coefficient in a row expansion can be exchanged
for the expanded row. Such an exchange cannot increase the singleton count.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)

namespace Erdos1085.High
open Erdos1085.SecondRow

section Exchange

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Solving a row expansion for a term with nonzero coefficient shows
that the exchanged family spans all the original vectors. -/
private theorem exchange_span (w : ι → V) (B : Finset ι) (v i : ι) (hi : i ∈ B)
    (a : ι → ℝ) (ha : ∑ k ∈ B, a k • w k = w v) (hne : a i ≠ 0) :
    Submodule.span ℝ (w '' (B : Set ι)) ≤
      Submodule.span ℝ (w '' (↑(insert v (B.erase i)) : Set ι)) := by
  let C := insert v (B.erase i)
  let W := Submodule.span ℝ (w '' (C : Set ι))
  have mem : ∀ k ∈ C, w k ∈ W :=
    fun k hk => Submodule.subset_span (Set.mem_image_of_mem w hk)
  have old : ∀ k ∈ B.erase i, w k ∈ W :=
    fun k hk => mem k (Finset.mem_insert_of_mem hk)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, hk, rfl⟩
  by_cases h : k = i
  · subst k
    apply (W.smul_mem_iff hne).mp
    have hsum : ∑ k ∈ B.erase i, a k • w k ∈ W :=
      W.sum_mem fun k h => W.smul_mem _ (old k h)
    have hsub := W.sub_mem (mem v (Finset.mem_insert_self _ _)) hsum
    rw [← ha, ← Finset.add_sum_erase B (fun k => a k • w k) hi, add_sub_cancel_right] at hsub
    exact hsub
  · exact old k (Finset.mem_erase.mpr ⟨h, hk⟩)

/-- An exchanged family spanning the old one and no larger than it
is itself independent. -/
private theorem exchange_independent [FiniteDimensional ℝ V] (w : ι → V)
    (B C : Finset ι) (hli : LinearIndepOn ℝ w (B : Set ι)) (hcard : #C ≤ #B)
    (hspan : Submodule.span ℝ (w '' (B : Set ι)) ≤
      Submodule.span ℝ (w '' (C : Set ι))) : LinearIndepOn ℝ w (C : Set ι) := by
  rw [Set.image_eq_range, Set.image_eq_range] at hspan
  have h : finrank ℝ (Submodule.span ℝ (Set.range fun i : B => w i)) ≤
      finrank ℝ (Submodule.span ℝ (Set.range fun i : C => w i)) := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card (show LinearIndependent ℝ (fun i : B => w i) from hli),
    Fintype.card_coe] at h
  change LinearIndependent ℝ (fun i : C => w i)
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [Fintype.card_coe]
  exact hcard.trans h

end Exchange

/-- A row basis maximizing singleton columns, with its pointwise row
expansions and the exchange inequality for every available pivot. -/
theorem high_basis {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    ∃ (B : Finset ι) (c : ι → ι → ℝ),
      LinearIndepOn ℝ (fun i => M i) (B : Set ι) ∧
      Set.range (fun i => M i) ⊆ Submodule.span ℝ ((fun i => M i) '' (B : Set ι)) ∧
      (∀ v j, M v j = ∑ i ∈ B, c v i * M i j) ∧
      (∀ v, ∀ i ∈ B, c v i ≠ 0 → #(singles M (insert v (B.erase i))) ≤ #(singles M B)) := by
  let w := fun i => M i
  let candidates : Finset (Finset ι) := Finset.univ.filter fun B =>
    LinearIndepOn ℝ w (B : Set ι) ∧ Set.range w ⊆ Submodule.span ℝ (w '' (B : Set ι))
  have hex : candidates.Nonempty := by
    obtain ⟨S, _, _, hspan, hli⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℝ w)
      (Set.empty_subset (Set.univ : Set ι))
    rw [Set.image_univ] at hspan
    refine ⟨S.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Set.coe_toFinset]
    exact ⟨hli, hspan⟩
  obtain ⟨B, hB, hmax⟩ := candidates.exists_max_image (fun A => #(singles M A)) hex
  obtain ⟨hli, hspan⟩ := (Finset.mem_filter.mp hB).2
  have hrep : ∀ v, ∃ a : ι → ℝ, ∑ i ∈ B, a i • w i = w v := by
    intro v
    exact (Submodule.mem_span_image_finset_iff_exists_fun' ℝ (v := w) (s := B)).mp
      (hspan (Set.mem_range_self v))
  choose c hc using hrep
  refine ⟨B, c, hli, hspan, ?_, ?_⟩
  · intro v j
    simpa only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrFun (hc v) j).symm
  · intro v i hi hne
    let C := insert v (B.erase i)
    have hC : #C ≤ #B :=
      (Finset.card_insert_le v (B.erase i)).trans_eq (Finset.card_erase_add_one hi)
    have hnew := exchange_span w B v i hi (c v) (hc v) hne
    refine hmax C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact ⟨exchange_independent w B C hli hC hnew, fun _ hx => hnew (hspan hx)⟩

end Erdos1085.High
