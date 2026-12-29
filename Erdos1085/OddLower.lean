import Erdos1085.GeneralLower

/-!
# Odd-dimensional examples for slopes eight and nine

Use the even-dimensional configuration in a hyperplane and put a pair
of opposite unit vectors on the perpendicular axis. This contributes
one unordered nonorthogonal pair, with no contribution between the two
parts of the construction.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)

namespace Erdos1085

open SecondLower in
private lemma append_poles {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Finset E) (hw : ∀ w ∈ W, ‖w‖ = 1) (e : E) (he : ‖e‖ = 1)
    (hz : ∀ w ∈ W, inner ℝ e w = 0) :
    ∃ U : Finset E, #U = #W + 2 ∧ (∀ u ∈ U, ‖u‖ = 1) ∧ dn U = dn W + 2 := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hn : e ∉ W := by
    intro h
    exact one_ne_zero (hee.symm.trans (hz e h))
  have hm : -e ∉ insert e W := by
    have hneg : inner ℝ e (-e) = -1 := by rw [inner_neg_right, hee]
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · rw [h, hee] at hneg
      norm_num at hneg
    · rw [hz _ h] at hneg
      norm_num at hneg
  have h₀ : hits W e = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun w h => ?_
    obtain ⟨hw', hi⟩ := Finset.mem_filter.mp h
    exact hi (hz w hw')
  have h₁ : hits (insert e W) (-e) = {e} := by
    ext w
    simp only [hits, Finset.mem_filter, Finset.mem_insert, inner_neg_left, neg_ne_zero,
      Finset.mem_singleton]
    constructor
    · exact fun ⟨h, hi⟩ => h.resolve_right fun h' => hi (hz _ h')
    · rintro rfl
      exact ⟨Or.inl rfl, hee.symm ▸ one_ne_zero⟩
  refine ⟨insert (-e) (insert e W), ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hm, Finset.card_insert_of_notMem hn]
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rw [norm_neg, he]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact he
    · exact hw _ hu
  · rw [step hm, step hn, h₀, h₁, Finset.card_empty, Finset.card_singleton]

/-- Add one dimension, two unit vectors, and one nonorthogonal pair. -/
theorem extend_unit_by_axis {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : ∀ v ∈ V, ‖v‖ = 1) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin (d+1))),
      #U = #V + 2 ∧ (∀ u ∈ U, ‖u‖ = 1) ∧ dn U = dn V + 2 := by
  let e := bas (d+1) d
  have he : ‖e‖ = 1 := norm_of_inner (by
    rw [show e = bas (d+1) d from rfl, inner_bas (Nat.lt_succ_self d) (Nat.lt_succ_self d),
      ite_eq_left rfl])
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d+1))) = d+1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  let f := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d he0).repr.symm
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)) := fun v => (f v).1
  have hg : Function.Injective g := fun _ _ h => f.injective (Subtype.ext h)
  have hW : ∀ w ∈ V.image g, ‖w‖ = 1 := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact (f.norm_map v).trans (hV v hv)
  have hz : ∀ w ∈ V.image g, inner ℝ e w = 0 := by
    intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (f v).2
  have hdn : dn (V.image g) = dn V := by
    rw [dn_eq, dn_eq, two_mul_nonOrthNum, two_mul_nonOrthNum]
    refine dnum_image hg.injOn fun v _ w _ _ => ?_
    change inner ℝ v w ≠ 0 ↔ inner ℝ (f v) (f w) ≠ 0
    rw [f.inner_map_map]
  rw [← hdn, ← Finset.card_image_of_injective V hg]
  exact append_poles _ hW e he hz

/-- The extra axis shifts the intercept of the slope-eight example by seven. -/
theorem odd_eight_exists_unit (d n : ℕ) (hd : Odd d) (h1 : 4*d - 2 ≤ n)
    (h2 : n ≤ 5*d - 3) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧ (∀ v ∈ s, ‖v‖ = 1) ∧
      dn s + 44*d = 16*n + 14 := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨V, hc, hu, he⟩ := even_exists_unit (2*k) 2 (n-2) ⟨k, two_mul k⟩
    (by omega) (by omega)
  obtain ⟨W, hw, hv, hdw⟩ := extend_unit_by_axis V hu
  exact ⟨W, by omega, hv, by omega⟩

/-- Filling the negatives gives the slope-nine example. -/
theorem odd_nine_exists_unit (d n : ℕ) (hd : Odd d) (h1 : 5*d - 3 ≤ n)
    (h2 : n ≤ 6*d - 4) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧ (∀ v ∈ s, ‖v‖ = 1) ∧
      dn s + 54*d = 18*n + 20 := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨V, hc, hu, he⟩ := odd_exists_unit (2*k) 2 (n-2) ⟨k, two_mul k⟩
    (by omega) (by omega)
  obtain ⟨W, hw, hv, hdw⟩ := extend_unit_by_axis V hu
  exact ⟨W, by omega, hv, by omega⟩

theorem odd_eight_exists_points (d n : ℕ) (hd : Odd d) (h1 : 4*d - 2 ≤ n)
    (h2 : n ≤ 5*d - 3) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
      unitDistNum s + 8*n + 7 = n.choose 2 + 22*d := by
  obtain ⟨V, hc, hu, he⟩ := odd_eight_exists_unit d n hd h1 h2
  obtain ⟨P, hp, _, hP⟩ := sphere_of_unit V hu
  have h := unitDistNum_add P
  rw [hp, hc, hP] at h
  exact ⟨P, hp.trans hc, by omega⟩

theorem odd_nine_exists_points (d n : ℕ) (hd : Odd d) (h1 : 5*d - 3 ≤ n)
    (h2 : n ≤ 6*d - 4) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
      unitDistNum s + 9*n + 10 = n.choose 2 + 27*d := by
  obtain ⟨V, hc, hu, he⟩ := odd_nine_exists_unit d n hd h1 h2
  obtain ⟨P, hp, _, hP⟩ := sphere_of_unit V hu
  have h := unitDistNum_add P
  rw [hp, hc, hP] at h
  exact ⟨P, hp.trans hc, by omega⟩

end Erdos1085
