import Erdos1085.SecondBase
import Erdos1085.SecondRank

/-!
# Two overlapping neighbourhoods

In a hypothetical minimal counterexample, take an edge between nonopposite
vertices, one attaining minimum degree δ. If the union of their neighbourhoods
has size at most δ + 3, its only numerical possibilities are components of six
or seven vertices with precisely two orthogonal partners at each vertex.
-/

set_option autoImplicit false

open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical

private theorem pair_local_extreme {V T : Finset E} {δ : ℕ} (ht : T ⊆ V)
    (hmin : ∀ z ∈ V, δ ≤ #(nbr V z))
    (hlo : 2 ≤ δ) (hhi : δ ≤ 4) (hsmall : #T ≤ δ + 3)
    (hle : (∑ w ∈ T, #(nbr V w)) + (∑ w ∈ T, #(nbr V w \ T)) + 42 ≤ 10 * #T) :
    (#T = 6 ∨ #T = 7) ∧ (∀ z ∈ T, nbr V z ⊆ T) ∧
    (∀ z ∈ T, #(nbr V z) + 3 = #T) := by
  have hm : ∀ z ∈ T, δ ≤ #(nbr V z) := fun z hz => hmin z (ht hz)
  have hc : #T * δ ≤ ∑ w ∈ T, #(nbr V w) := by
    simpa using (Finset.card_nsmul_le_sum T (fun w => #(nbr V w)) δ hm)
  obtain ⟨hs, he, hout, hδ⟩ :
      (#T = 6 ∨ #T = 7) ∧ (∑ w ∈ T, #(nbr V w)) = #T * δ ∧
      (∑ w ∈ T, #(nbr V w \ T)) = 0 ∧ δ + 3 = #T := by
    interval_cases δ <;> omega
  refine ⟨hs, ?_, ?_⟩
  · intro z hz
    have := (Finset.sum_eq_zero_iff.mp hout) z hz
    rwa [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at this
  · have hconst : (∑ _ ∈ T, δ) = ∑ w ∈ T, #(nbr V w) := by
      rw [he, Finset.sum_const, smul_eq_mul]
    intro z hz
    rw [← (Finset.sum_eq_sum_iff_of_le hm).mp hconst z hz, hδ]



/-- If all neighbours stay in T, the orthogonal partners there are precisely
the vertices outside the closed neighbourhood. -/
private theorem two_partners {V T : Finset E}
    (hV : ∀ v ∈ V, ‖v‖ = 1) (ht : T ⊆ V)
    (hclosed : ∀ z ∈ T, nbr V z ⊆ T)
    (hdeg : ∀ z ∈ T, #(nbr V z) + 3 = #T) :
    ∀ z ∈ T, #{w ∈ T | inner ℝ z w = 0} = 2 := by
  intro z hz
  have hn : z ∉ nbr V z := fun h => (mem_nbr.mp h).2.1 rfl
  have he : {w ∈ T | inner ℝ z w = 0} = T \ insert z (nbr V z) := by
    ext w
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hw, h⟩
      refine ⟨hw, ?_, fun h' => (mem_nbr.mp h').2.2 h⟩
      rintro rfl
      simp [hV _ (ht hw)] at h
    · rintro ⟨hw, hne, h⟩
      exact ⟨hw, Classical.byContradiction fun h' => h (mem_nbr.mpr ⟨ht hw, hne, h'⟩)⟩
  rw [he]
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hz (hclosed z hz))
  rw [Finset.card_insert_of_notMem hn] at hc
  have := hdeg z hz
  omega

private theorem orthogonal_off {V T X : Finset E} (hx : X ⊆ T)
    (hc : ∀ x ∈ X, nbr V x ⊆ T) :
    ∀ y ∈ V \ T, ∀ x ∈ X, inner ℝ x y = 0 := by
  intro y hy x hx'
  obtain ⟨hyV, hyT⟩ := Finset.mem_sdiff.mp hy
  by_contra h
  exact hyT (hc x hx' (mem_nbr.mpr ⟨hyV, fun h' => hyT (h'.symm ▸ hx hx'), h⟩))

variable [FiniteDimensional ℝ E]

/-- At a minimum-degree vertex, a nonopposite neighbour with sufficiently
small combined neighbourhood contradicts the minimal-counterexample condition. -/
theorem second_pair {V : Finset E} (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hkey : SecondKey V) (hmax : ∀ v ∈ V, #(nbr V v) ≤ 4)
    {v : E} (hv : v ∈ V) (hdeg : 2 ≤ #(nbr V v))
    (hmin : ∀ w ∈ V, #(nbr V v) ≤ #(nbr V w))
    {a : E} (ha : a ∈ nbr V v) (hne : a ≠ -v)
    (hsize : #(nbr V v ∪ nbr V a) ≤ #(nbr V v) + 3) : False := by
  let T := nbr V v ∪ nbr V a
  have ht : T ⊆ V := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h <;> exact (mem_nbr.mp h).1
  have hvT : v ∈ T := Finset.mem_union_right _ (nbr_symm hv ha)
  have htne : T.Nonempty := ⟨v, hvT⟩
  have hx : ({v, a} : Finset E) ⊆ T :=
    Finset.insert_subset hvT (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ ha))
  have hc : ∀ x ∈ ({v, a} : Finset E), nbr V x ⊆ T := by
    intro x h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  -- With a rank-two drop the parity correction vanishes.
  have hp := hkey T ht htne {v, a} (hx.trans ht) (orthogonal_off hx hc)
  rw [Finset.coe_pair, finrank_pair (hV v hv) (hV a (mem_nbr.mp ha).1)
    (mem_nbr.mp ha).2.1 hne] at hp
  obtain ⟨hs, hclosed, hregular⟩ :=
    pair_local_extreme ht hmin hdeg (hmax v hv) hsize (by omega)
  -- A closed block of this shape in fact costs at least three dimensions.
  have hr := second_rank (T := T) (fun w hw => hV w (ht hw)) hs
    (two_partners hV ht hclosed hregular)
  have htkey := hkey T ht htne T ht (orthogonal_off (Finset.Subset.refl T) hclosed)
  have hsum : #T * 3 ≤ ∑ w ∈ T, #(nbr V w) := by
    have h3 : ∀ w ∈ T, 3 ≤ #(nbr V w) := fun w hw => by
      have := hregular w hw
      omega
    simpa using (Finset.card_nsmul_le_sum T (fun w => #(nbr V w)) 3 h3)
  omega

end Erdos1085
