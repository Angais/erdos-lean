import Erdos1085.SecondBase

/-!
# Orthogonal partners in a plane

If each unit vector has exactly two orthogonal partners, in rank two
those partners must be antipodes. Each orthogonal pair then belongs
to a four-element set closed under taking orthogonal partners.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open Classical in
/-- Six or seven distinct unit vectors with two orthogonal partners
each cannot all lie in a plane. -/
theorem second_rank {T : Finset E} (hT : ∀ v ∈ T, ‖v‖ = 1)
    (hsize : #T = 6 ∨ #T = 7)
    (htwo : ∀ v ∈ T, #{w ∈ T | inner ℝ v w = 0} = 2) :
    3 ≤ finrank ℝ (Submodule.span ℝ (T : Set E)) := by
  by_contra hr
  let O (v : E) := {w ∈ T | inner ℝ v w = 0}
  have hcard : ∀ v ∈ T, #(O v) = 2 := htwo
  have hsub : ∀ v, O v ⊆ T := fun _ => Finset.filter_subset _ _
  have hsym : ∀ {u v}, u ∈ T → v ∈ O u → u ∈ O v := by
    intro u v hu huv
    exact Finset.mem_filter.mpr ⟨hu, by rw [real_inner_comm]; exact (Finset.mem_filter.mp huv).2⟩
  have hne : ∀ v ∈ T, v ∉ O v := by
    intro v hv h
    have := (Finset.mem_filter.mp h).2
    simp [hT v hv] at this
  -- Vectors with a common orthogonal partner are equal or opposite.
  have hcommon : ∀ {u v w}, u ∈ T → v ∈ T → w ∈ O u → w ∈ O v → O u ⊆ O v := by
    intro u v w hu hv huw hvw
    by_cases he : v = u
    · rw [he]
    by_cases hn : v = -u
    · simp [O, hn, inner_neg_left]
    have hw := hsub u huw
    have hw0 : w ≠ 0 := by
      intro heq
      have := hT w hw
      simp [heq] at this
    have h := finrank_drop (V := T) (W := {w}) (X := {u, v})
      (Finset.singleton_subset_iff.mpr hw)
      (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) (by
        intro y hy x hx
        rw [Finset.mem_singleton] at hy
        subst y
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (Finset.mem_filter.mp huw).2
        · exact (Finset.mem_filter.mp hvw).2)
    rw [Finset.coe_singleton, finrank_span_singleton hw0, Finset.coe_pair,
      finrank_pair (hT u hu) (hT v hv) he hn] at h
    omega
  have hfour : ∀ {u v}, u ∈ T → v ∈ O u → #(O u ∪ O v) = 4 := by
    intro u v hu huv
    have hv := hsub u huv
    have hd : Disjoint (O u) (O v) := by
      refine Finset.disjoint_left.mpr fun w huw hvw => ?_
      exact hne v hv (hcommon hu hv huw hvw huv)
    rw [Finset.card_union_of_disjoint hd, hcard u hu, hcard v hv]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < #T by omega)
  obtain ⟨v, huv⟩ := Finset.card_pos.mp (show 0 < #(O u) by rw [hcard u hu]; decide)
  have hv := hsub u huv
  let W := T \ (O u ∪ O v)
  have hc : #W + 4 = #T := by
    rw [← hfour hu huv]
    exact Finset.card_sdiff_add_card_eq_card (Finset.union_subset (hsub u) (hsub v))
  -- The remaining vectors retain both partners, so there are at least four.
  have hstay : ∀ x ∈ W, O x ⊆ W := by
    intro x hx y hy
    obtain ⟨hxt, hout⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hsub x hy, fun h => ?_⟩
    rcases Finset.mem_union.mp h with h | h
    · exact hout (Finset.mem_union_right _ (hsym hxt (hcommon hu hxt h hy huv)))
    · exact hout (Finset.mem_union_left _ (hsym hxt (hcommon hv hxt h hy (hsym hu huv))))
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #W by omega)
  have hxt := (Finset.mem_sdiff.mp hx).1
  obtain ⟨y, hxy⟩ := Finset.card_pos.mp (show 0 < #(O x) by rw [hcard x hxt]; decide)
  have h := Finset.card_le_card (Finset.union_subset (hstay x hx) (hstay y (hstay x hx hxy)))
  rw [hfour hxt hxy] at h
  omega

end Erdos1085
