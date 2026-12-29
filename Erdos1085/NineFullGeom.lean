import Erdos1085.NineDefs

/-!
# Supports relative to a full orthogonal family

The axes outside a support set supply an orthogonal family in the
complement of every vector supported there. This bounds the dimension
of the span without introducing coordinates. We use the rank lemmas
from Fernando Moreno Ruiz's `Erdos1085.Orthogonal`.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085.Nine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {V I : Finset E}

private theorem support_rank (hV : Config V) (hI : MaxInd V I) (hs : #I = finrank ℝ E)
    (X T : Finset E) (hXT : ∀ x ∈ X, hit I x ⊆ T) :
    finrank ℝ (Submodule.span ℝ (X : Set E)) ≤ #T := by
  have h := finrank_drop (V := (I \ T) ∪ X) (W := I \ T) (X := X)
    Finset.subset_union_left Finset.subset_union_right (by
      intro i hi x hx
      obtain ⟨hiI, hiT⟩ := Finset.mem_sdiff.mp hi
      by_contra hn
      exact hiT (hXT x hx (mem_hit.mpr ⟨hiI, hn⟩)))
  have horth : Indep (I \ T) := fun i hi j hj =>
    hI.orth i (Finset.sdiff_subset hi) j (Finset.sdiff_subset hj)
  rw [finrank_orthonormal (fun i hi => hV.unit i (hI.sub (Finset.sdiff_subset hi))) horth] at h
  have hb := h.trans (Submodule.finrank_le _)
  have hc := Finset.card_sdiff_add_card_inter I T
  have ht := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := T))
  omega

private theorem line_pair_rank (hV : Config V) {x y : E} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : x ≠ y) : finrank ℝ (Submodule.span ℝ (({x, y} : Finset E) : Set E)) = 2 := by
  rw [Finset.coe_pair]
  exact finrank_pair (hV.unit x hx) (hV.unit y hy) hxy.symm
    (fun h => hV.neg x hx (h ▸ hy))

omit [FiniteDimensional ℝ E] in
private theorem axis_hit (hI : MaxInd V I) {T : Finset E} {i : E} (hi : i ∈ I)
    (hiT : i ∈ T) : hit I i ⊆ T := by
  intro j hj
  obtain ⟨hjI, hn⟩ := mem_hit.mp hj
  have he : i = j := by
    by_contra hne
    exact hn (hI.orth i hi j hjI hne)
  exact he ▸ hiT

/-- Every line outside a full orthogonal family meets at least two axes. -/
theorem full_min (hV : Config V) (hI : MaxInd V I) (hs : #I = finrank ℝ E)
    {x : E} (hx : x ∈ V \ I) : 2 ≤ #(hit I x) := by
  obtain ⟨i, hi⟩ := hI.dom x hx
  obtain ⟨hxV, hxI⟩ := Finset.mem_sdiff.mp hx
  have hiI := (mem_hit.mp hi).1
  have hxi : x ≠ i := fun e => hxI (e ▸ hiI)
  rw [← line_pair_rank hV hxV (hI.sub hiI) hxi]
  apply support_rank hV hI hs
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact Finset.Subset.refl _
  · exact axis_hit hI hiI hi

/-- Two distinct lines supported on a coordinate plane span it.
Their common perpendicular has no component on either axis. -/
theorem full_plane (hV : Config V) (hI : MaxInd V I) (hs : #I = finrank ℝ E)
    {x y z i : E} (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y)
    (hsu : #(hit I x ∪ hit I y) ≤ 2) (hi : i ∈ hit I x) (hzi : i ∈ hit I z)
    (hxz : inner ℝ x z = 0) (hyz : inner ℝ y z = 0) : False := by
  let X : Finset E := {x, y}
  let Y := insert i X
  have hr := support_rank hV hI hs Y (hit I x ∪ hit I y) (by
    intro u hu
    simp only [Y, X, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact axis_hit hI (mem_hit.mp hi).1 (Finset.mem_union_left _ hi)
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right)
  have hl : Submodule.span ℝ (X : Set E) ≤ Submodule.span ℝ (Y : Set E) :=
    Submodule.span_mono (show (X : Set E) ⊆ (Y : Set E) from Finset.subset_insert _ _)
  have he := Submodule.eq_of_le_of_finrank_le hl
    ((hr.trans hsu).trans (line_pair_rank hV hx hy hxy).ge)
  have hiX : i ∈ Submodule.span ℝ (X : Set E) := by
    rw [he]
    exact Submodule.subset_span (show i ∈ Y from Finset.mem_insert_self _ _)
  have ho : Submodule.span ℝ (X : Set E) ≤ (Submodule.span ℝ ({z} : Set E))ᗮ := by
    rw [Submodule.span_le]
    intro u hu
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    change u ∈ X at hu
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hxz
    · exact hyz
  exact (mem_hit.mp hzi).2 (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ho hiX))

/-- Two orthogonal pairs of two-dimensional spans cannot both be
supported on the same three axes. -/
theorem full_three (hV : Config V) (hI : MaxInd V I) (hs : #I = finrank ℝ E)
    {x y z w : E} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hw : w ∈ V)
    (hxy : x ≠ y) (hzw : z ≠ w) (T : Finset E) (hT : #T ≤ 3)
    (hxT : hit I x ⊆ T) (hyT : hit I y ⊆ T) (hzT : hit I z ⊆ T) (hwT : hit I w ⊆ T)
    (hxz : inner ℝ x z = 0) (hxw : inner ℝ x w = 0)
    (hyz : inner ℝ y z = 0) (hyw : inner ℝ y w = 0) : False := by
  let X : Finset E := {x, y}
  let Z : Finset E := {z, w}
  have hr := support_rank hV hI hs (X ∪ Z) T (by
    intro u hu
    simp only [X, Z, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with (rfl | rfl) | (rfl | rfl)
    · exact hxT
    · exact hyT
    · exact hzT
    · exact hwT)
  have h := finrank_drop (V := X ∪ Z) (W := Z) (X := X)
    Finset.subset_union_right Finset.subset_union_left (by
      intro v hv u hu
      simp only [X, Z, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> assumption)
  have hb := h.trans (hr.trans hT)
  unfold X Z at hb
  rw [line_pair_rank hV hx hy hxy, line_pair_rank hV hz hw hzw] at hb
  omega

end Erdos1085.Nine
