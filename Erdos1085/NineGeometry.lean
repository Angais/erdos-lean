import Erdos1085.NineDefs

/-!
# Singletons on a family of orthogonal axes

If I misses at most one dimension, vectors supported on k axes of I
span at most k+1 dimensions. Two orthogonal singletons on distinct
axes would therefore exhibit two orthogonal planes inside three
dimensions.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085.Nine
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V I : Finset E}

/-- Restricting the allowed axes bounds the dimension of a family. -/
theorem hit_rank_bound (hV : Config V) (hI : MaxInd V I)
    {e : ℕ} (hs : finrank ℝ E ≤ #I + e) {W K : Finset E} (hW : W ⊆ V)
    (hsup : ∀ x ∈ W, hit I x ⊆ K) :
    finrank ℝ (Submodule.span ℝ (W : Set E)) ≤ #K + e := by
  have hJ : I \ K ⊆ V := Finset.sdiff_subset.trans hI.sub
  have hdrop := finrank_drop hW hJ (by
    intro x hx i hi
    obtain ⟨hiI, hiK⟩ := Finset.mem_sdiff.mp hi
    by_contra hn
    exact hiK (hsup x hx (mem_hit.mpr ⟨hiI, by rwa [real_inner_comm]⟩)))
  have hr := finrank_orthonormal (X := I \ K)
    (fun x hx => hV.unit x (hJ hx))
    (fun x hx y hy => hI.orth x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy))
  rw [hr] at hdrop
  have hu := hdrop.trans (Submodule.finrank_le _)
  have hc : #I ≤ #(I \ K) + #K := Finset.card_le_card_sdiff_add_card
  omega

private lemma two_rank (hV : Config V) {x y : E} (hx : x ∈ V)
    (hy : y ∈ V) (hxy : x ≠ y) :
    finrank ℝ (Submodule.span ℝ (({x,y} : Finset E) : Set E)) = 2 := by
  rw [Finset.coe_pair]
  exact finrank_pair (hV.unit x hx) (hV.unit y hy) hxy.symm
    (fun h => hV.neg x hx (h ▸ hy))

omit [FiniteDimensional ℝ E] in
private lemma hit_axis (ho : Indep I) {i : E} (hi : i ∈ I) :
    hit I i ⊆ {i} := by
  intro j hj
  obtain ⟨hjI, hn⟩ := mem_hit.mp hj
  exact Finset.mem_singleton.mpr (by
    by_contra h
    exact hn (ho i hi j hjI (Ne.symm h)))

/-- Orthogonal singleton rows have the same axis. -/
theorem singles_same (hV : Config V) (hI : MaxInd V I)
    (hs : #I + 1 = finrank ℝ E) {x y : E} (hx : x ∈ singles V I)
    (hy : y ∈ singles V I) (hxy : inner ℝ x y = 0) : hit I x = hit I y := by
  obtain ⟨hx', hcx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy', hcy⟩ := Finset.mem_filter.mp hy
  obtain ⟨hxV, hxI⟩ := Finset.mem_sdiff.mp hx'
  obtain ⟨hyV, hyI⟩ := Finset.mem_sdiff.mp hy'
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcx
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcy
  have hiI := (mem_hit.mp (show i ∈ hit I x by simp [hi])).1
  have hjI := (mem_hit.mp (show j ∈ hit I y by simp [hj])).1
  by_cases hij : i = j
  · rw [hi, hj, hij]
  have hix : inner ℝ x j = 0 := by
    by_contra h
    have := mem_hit.mpr ⟨hjI, h⟩
    rw [hi] at this
    exact hij (Finset.mem_singleton.mp this).symm
  have hjy : inner ℝ i y = 0 := by
    rw [real_inner_comm]
    by_contra h
    have := mem_hit.mpr ⟨hiI, h⟩
    rw [hj] at this
    exact hij (Finset.mem_singleton.mp this)
  let W : Finset E := {x,i} ∪ {y,j}
  have hw : W ⊆ V := by
    simp [W, Finset.insert_subset_iff, hxV, hyV, hI.sub hiI, hI.sub hjI]
  have hdim := hit_rank_bound hV hI hs.ge hw (K := {i,j}) (by
    intro w h
    simp only [W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (rfl | rfl) | (rfl | rfl)
    · simp [hi]
    · exact (hit_axis hI.orth hiI).trans (by simp)
    · simp [hj]
    · exact (hit_axis hI.orth hjI).trans (by simp))
  have hd := finrank_drop (V := W) (W := {y,j}) (X := {x,i})
    Finset.subset_union_right Finset.subset_union_left (by
      intro b hb a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hxy
      · exact hix
      · exact hjy
      · exact hI.orth _ hiI _ hjI hij)
  rw [two_rank hV hyV (hI.sub hjI) (fun e => hyI (e.symm ▸ hjI)),
    two_rank hV hxV (hI.sub hiI) (fun e => hxI (e.symm ▸ hiI))] at hd
  rw [Finset.card_pair hij] at hdim
  omega

end Erdos1085.Nine
