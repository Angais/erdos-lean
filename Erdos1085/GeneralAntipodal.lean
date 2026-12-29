import Erdos1085.Orthogonal

/-!
# Reduction to antipodal pairs

The objective is L times the number of vectors minus the number of
nonorthogonal pairs. For integral L we may replace any unpaired vector
either by an opposite pair or by nothing without decreasing the objective.
We count edges in both orientations throughout.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def unpaired (V : Finset E) : Finset E :=
  {v ∈ V | -v ∉ V}

private theorem degree_sum_erase {V : Finset E} {v : E} (hv : v ∈ V) :
    dn V = dn (V.erase v) + 2 * #(nbr V v) := by
  have hn : v ∉ nbr V v := fun h => (mem_nbr.mp h).2.1 rfl
  have hd := dn_delete (Finset.singleton_subset_iff.mpr hv)
  rwa [Finset.sum_singleton, Finset.sum_singleton, Finset.sdiff_singleton_eq_erase,
    Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hn, add_assoc,
    ← two_mul] at hd

private theorem antipodal_step (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1)
    (L : ℕ) {v : E} (hv : v ∈ V) (hne : -v ∉ V) :
    ∃ W : Finset E, (∀ w ∈ W, ‖w‖ = 1) ∧ #(unpaired W) < #(unpaired V) ∧
      2 * L * #V + dn W ≤ dn V + 2 * L * #W := by
  have hvu : v ∈ unpaired V := Finset.mem_filter.mpr ⟨hv, hne⟩
  by_cases hk : L ≤ #(nbr V v)
  · -- Removing v saves at least L edges.
    refine ⟨V.erase v, fun w hw => hV w (Finset.mem_of_mem_erase hw), ?_, ?_⟩
    · apply Finset.card_lt_card
      constructor
      · intro w hw
        obtain ⟨hw', hn⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hw', ?_⟩
        intro h
        apply hn
        refine Finset.mem_erase.mpr ⟨?_, h⟩
        intro he
        exact hne (by rw [← he, neg_neg]; exact Finset.mem_of_mem_erase hw')
      · intro h
        exact Finset.notMem_erase _ _ (Finset.mem_filter.mp (h hvu)).1
    · have hcard := Finset.card_erase_add_one hv
      rw [← hcard, mul_add, mul_one, degree_sum_erase hv]
      omega
  · -- Adding -v costs at most L edges, including the edge to v.
    let W := insert (-v) V
    have hW : ∀ w ∈ W, ‖w‖ = 1 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hh | hh
      · rw [hh, norm_neg, hV v hv]
      exact hV w hh
    have hm : -v ∈ W := Finset.mem_insert_self _ _
    refine ⟨W, hW, ?_, ?_⟩
    · apply Finset.card_lt_card
      constructor
      · intro w hw
        obtain ⟨hw', hn⟩ := Finset.mem_filter.mp hw
        have hne' : w ≠ -v := fun h =>
          hn (by rw [h, neg_neg]; exact Finset.mem_insert_of_mem hv)
        exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hw').resolve_left hne',
          fun h => hn (Finset.mem_insert_of_mem h)⟩
      · intro h
        exact (Finset.mem_filter.mp (h hvu)).2 hm
    · have hs : nbr W (-v) ⊆ insert v (nbr V v) := by
        intro w hw
        obtain ⟨hwW, hwne, hwn⟩ := mem_nbr.mp hw
        have hwV := (Finset.mem_insert.mp hwW).resolve_left hwne
        by_cases h : w = v
        · exact Finset.mem_insert.mpr (.inl h)
        rw [inner_neg_left, neg_ne_zero] at hwn
        exact Finset.mem_insert_of_mem (mem_nbr.mpr ⟨hwV, h, hwn⟩)
      have := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
      have hcard : #W = #V + 1 := Finset.card_insert_of_notMem hne
      have herase : W.erase (-v) = V := by simp [W, hne]
      rw [degree_sum_erase hm, herase, hcard, mul_add, mul_one]
      omega

/-- At every integral slope L, replacing V by a set of antipodal pairs
can only increase L times the cardinality minus the nonorthogonal edge count. -/
theorem general_antipodal (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) (L : ℕ) :
    ∃ U : Finset E, (∀ v ∈ U, ‖v‖ = 1) ∧ (∀ v ∈ U, -v ∈ U) ∧
      2 * L * #V + dn U ≤ dn V + 2 * L * #U := by
  induction he : #(unpaired V) using Nat.strong_induction_on generalizing V with
  | _ m ih =>
    by_cases hneg : ∀ v ∈ V, -v ∈ V
    · exact ⟨V, hV, hneg, by omega⟩
    push Not at hneg
    obtain ⟨v, hv, hne⟩ := hneg
    obtain ⟨W, hW, hlt, hinc⟩ := antipodal_step V hV L hv hne
    obtain ⟨U, hU, hnegU, hinc'⟩ := ih _ (hlt.trans_eq he) W hW rfl
    exact ⟨U, hU, hnegU, by omega⟩

end Erdos1085
