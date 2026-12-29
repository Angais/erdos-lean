import Erdos1085.Orthogonal

/-!
# Classes of nonopposite unit vectors with nonorthogonality degree at most one

Each component is a singleton or an isolated pair. Its rank equals its
cardinality and the other components are orthogonal to it. We use the
dimension-drop and two-vector lemmas from the imported Orthogonal module.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The nonorthogonality graph is a matching together with isolated vertices.
Removing a closed neighborhood drops the rank by exactly the number removed. -/
theorem general_independent_span (V : Finset E)
    (hV : ∀ v ∈ V, ‖v‖ = 1) (hneg : ∀ v ∈ V, -v ∉ V)
    (hdeg : ∀ v ∈ V, #(nbr V v) ≤ 1) :
    #V ≤ finrank ℝ (Submodule.span ℝ (V : Set E)) := by
  induction V using Finset.strongInduction with
  | H V IH =>
  rcases V.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · simp [h]
  let X := insert v (nbr V v)
  have hX : X ⊆ V := Finset.insert_subset hv (fun _ hw => (mem_nbr.mp hw).1)
  have hvX : v ∈ X := Finset.mem_insert_self _ _
  have hxrank : finrank ℝ (Submodule.span ℝ (X : Set E)) = #X := by
    rcases Nat.eq_zero_or_pos #(nbr V v) with hzero | hpos
    · have hnot : v ≠ 0 := by
        intro heq
        have h := hV v hv
        simp [heq] at h
      rw [show X = {v} by simp [X, Finset.card_eq_zero.mp hzero],
        Finset.coe_singleton, finrank_span_singleton hnot, Finset.card_singleton]
    · have hone : #(nbr V v) = 1 := Nat.le_antisymm (hdeg v hv) hpos
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hone
      have hum : u ∈ nbr V v := by rw [hu]; exact Finset.mem_singleton_self _
      obtain ⟨huV, huv, _⟩ := mem_nbr.mp hum
      have hanti : u ≠ -v := fun heq => hneg v hv (heq ▸ huV)
      have hr := finrank_pair (hV v hv) (hV u huV) huv hanti
      have hpair : X = {v, u} := by unfold X; rw [hu]
      rw [hpair, Finset.coe_pair, hr, Finset.card_eq_two.mpr ⟨v, u, huv.symm, rfl⟩]
  have horth : ∀ y ∈ V \ X, ∀ x ∈ X, inner ℝ x y = 0 := by
    intro y hy x hx
    obtain ⟨hyV, hyX⟩ := Finset.mem_sdiff.mp hy
    by_contra hny
    have hyx : y ≠ x := fun heq => hyX (heq.symm ▸ hx)
    have hyn : y ∈ nbr V x := mem_nbr.mpr ⟨hyV, hyx, hny⟩
    rcases Finset.mem_insert.mp hx with rfl | hxn
    · exact hyX (Finset.mem_insert_of_mem hyn)
    · have hvn := nbr_symm hv hxn
      have hey := Finset.card_le_one_iff.mp (hdeg x (hX hx)) hyn hvn
      exact hyX (hey.symm ▸ hvX)
  have hind := IH (V \ X) (Finset.sdiff_ssubset hX ⟨v, hvX⟩)
    (fun w hw => hV w (Finset.sdiff_subset hw))
    (fun w hw hm => hneg w (Finset.sdiff_subset hw) (Finset.sdiff_subset hm))
    (fun w hw => by
      refine le_trans (Finset.card_le_card ?_) (hdeg w (Finset.sdiff_subset hw))
      intro z hz
      obtain ⟨hzV, hzw, hn⟩ := mem_nbr.mp hz
      exact mem_nbr.mpr ⟨Finset.sdiff_subset hzV, hzw, hn⟩)
  have hdrop := finrank_drop Finset.sdiff_subset hX horth
  rw [hxrank] at hdrop
  exact (Finset.card_sdiff_add_card_eq_card hX).symm.le.trans
    ((Nat.add_le_add_right hind _).trans hdrop)

/-- In particular, such a class has size at most the ambient dimension. -/
theorem general_independent (V : Finset E)
    (hV : ∀ v ∈ V, ‖v‖ = 1) (hneg : ∀ v ∈ V, -v ∉ V)
    (hdeg : ∀ v ∈ V, #(nbr V v) ≤ 1) : #V ≤ finrank ℝ E :=
  (general_independent_span V hV hneg hdeg).trans (Submodule.finrank_le _)

#print axioms general_independent

end Erdos1085
