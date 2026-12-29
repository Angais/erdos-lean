import Erdos1085.GeneralLines

/-!
# Even dimension at equality for twice as many lines

Apply the first line bound after deleting a vertex, then after deleting
the neighbours of an adjacent pair. The two deletions force degree two
everywhere and a reduction by exactly four vertices and two dimensions.
The orthogonality argument for the second deletion follows the reduction
in Fernando Moreno Ruiz's `Erdos1085.Orthogonal`.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In dimension at most d, a family of 2d distinct lines with exactly
2d nonorthogonal pairs requires d even. -/
theorem general_parity_two [FiniteDimensional ℝ E] (V : Finset E)
    (hV : ∀ v ∈ V, ‖v‖ = 1) (hneg : ∀ v ∈ V, -v ∉ V) (d : ℕ)
    (hr : finrank ℝ (Submodule.span ℝ (V : Set E)) ≤ d)
    (hc : #V = 2 * d) (hdn : dn V = 4 * d) : Even d := by
  induction V using Finset.strongInduction generalizing d with
  | H V ih =>
  by_cases hne : V.Nonempty
  case neg =>
    have h := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    exact ⟨0, by omega⟩
  have line (W : Finset E) (hw : W ⊆ V) :
      4 * #W ≤ dn W + 4 * finrank ℝ (Submodule.span ℝ (W : Set E)) := by
    simpa using general_line_bound W (fun x hx => hV x (hw hx))
      (fun x hx hn => hneg x (hw hx) (hw hn)) 1
  -- Deleting a vertex loses at most two edges, hence exactly two on average.
  have hmax : ∀ v ∈ V, #(nbr V v) ≤ 2 := by
    intro v hv
    have hn : v ∉ nbr V v := fun h => (mem_nbr.mp h).2.1 rfl
    have hd := dn_delete (V := V) (T := {v}) (Finset.singleton_subset_iff.mpr hv)
    simp only [Finset.sum_singleton, Finset.sdiff_singleton_eq_erase,
      Finset.erase_eq_of_notMem hn] at hd
    have hs := Finset.erase_subset v V
    have hle : finrank ℝ (Submodule.span ℝ ((V.erase v : Finset E) : Set E)) ≤
        finrank ℝ (Submodule.span ℝ (V : Set E)) :=
      Submodule.finrank_mono (Submodule.span_mono (by exact_mod_cast hs))
    have hw := line (V.erase v) hs
    rw [Finset.card_erase_of_mem hv] at hw
    omega
  have hdeg : ∀ v ∈ V, #(nbr V v) = 2 := by
    refine (Finset.sum_eq_sum_iff_of_le (g := fun _ => 2) hmax).mp ?_
    change dn V = ∑ _v ∈ V, (2 : ℕ)
    rw [Finset.sum_const, smul_eq_mul]
    omega
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hwv⟩ := Finset.card_pos.mp (show 0 < #(nbr V v) by rw [hdeg v hv]; decide)
  have hw := (mem_nbr.mp hwv).1
  let T := nbr V v ∪ nbr V w
  have hsub : ∀ x, nbr V x ⊆ V := fun x y hy => (mem_nbr.mp hy).1
  have hT : T ⊆ V := Finset.union_subset (hsub v) (hsub w)
  have hvT : v ∈ T := Finset.mem_union_right _ (nbr_symm hv hwv)
  have hwT : w ∈ T := Finset.mem_union_left _ hwv
  have ht : #T ≤ 4 := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [hdeg v hv, hdeg w hw]
  -- Outside T, all vectors are orthogonal to the two independent lines.
  have hx : ({v, w} : Finset E) ⊆ V :=
    Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw)
  have hd := finrank_drop (W := V \ T) Finset.sdiff_subset hx (by
    intro y hy x hxy
    obtain ⟨hyV, hyT⟩ := Finset.mem_sdiff.mp hy
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
    rcases hxy with rfl | rfl
    · exact hyT (Finset.mem_union_left _
        (mem_nbr.mpr ⟨hyV, fun e => hyT (e ▸ hvT), hn⟩))
    · exact hyT (Finset.mem_union_right _
        (mem_nbr.mpr ⟨hyV, fun e => hyT (e ▸ hwT), hn⟩)))
  rw [Finset.coe_pair, finrank_pair (hV v hv) (hV w hw) (mem_nbr.mp hwv).2.1
    (fun e => hneg v hv (e ▸ hw))] at hd
  -- At least |T| edges touch T. The line bound permits at most 2|T| - 4.
  have hdT := dn_delete hT
  rw [Finset.sum_const_nat (fun x h => hdeg x (hT h))] at hdT
  have hcard := Finset.card_sdiff_add_card_eq_card hT
  have hle := line (V \ T) Finset.sdiff_subset
  obtain ⟨k, hk⟩ := ih _ (Finset.sdiff_ssubset hT ⟨v, hvT⟩)
    (fun x h => hV x (Finset.sdiff_subset h))
    (fun x h hn => hneg x (Finset.sdiff_subset h) (Finset.sdiff_subset hn))
    (d - 2) (by omega) (by omega) (by omega)
  exact ⟨k + 1, by omega⟩

end Erdos1085
