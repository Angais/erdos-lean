import Erdos1085.GeneralIndependent
import Erdos1085.GeneralSplit

/-!
# Nonorthogonal pairs of distinct lines

Represent each line by one unit vector. A set of maximum induced
degree one can be chosen so that each remaining vertex has at least
two neighbours in that set. Removing it allows induction on the slope.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Discard at most the dimension in lines, losing at least two
unordered nonorthogonal pairs per remaining line. -/
theorem general_line_step (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hneg : ∀ v ∈ V, -v ∉ V) :
    ∃ W ⊆ V, #V ≤ #W + finrank ℝ (Submodule.span ℝ (V : Set E)) ∧
      dn W + 4 * #W ≤ dn V := by
  obtain ⟨I, hI, hdeg, hcut⟩ := general_split V
  let W := V \ I
  have hW : W ⊆ V := Finset.sdiff_subset
  refine ⟨W, hW, ?_, ?_⟩
  · have hi := general_independent_span I (fun v hv => hV v (hI hv))
      (fun v hv h => hneg v (hI hv) (hI h)) hdeg
    have hr := Submodule.finrank_mono (Submodule.span_mono
      (show (I : Set E) ⊆ (V : Set E) from hI) (R := ℝ))
    have hc : #W + #I = #V := Finset.card_sdiff_add_card_eq_card hI
    omega
  · have hrow : ∀ v ∈ W, #(nbr W v) + 4 ≤ #(nbr V v) + #(nbr V v \ W) := by
      intro v hv
      have hN : nbr V v ∩ W = nbr W v := by
        ext u
        rw [Finset.mem_inter, mem_nbr, mem_nbr]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hW h.1, h.2⟩, h.1⟩⟩
      have ha := Finset.card_sdiff_add_card_inter (nbr V v) W
      rw [hN] at ha
      have hb : #(nbr W v) + 2 ≤ #(nbr V v) := hcut v hv
      omega
    have hs := Finset.sum_le_sum hrow
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, mul_comm _ 4] at hs
    change dn W + 4 * #W ≤ _ at hs
    rw [dn_delete hW]
    omega

/-- Among m lines spanning dimension r there are at least
2sm − s(s+1)r nonorthogonal unordered pairs, for every natural s. -/
theorem general_line_bound (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hneg : ∀ v ∈ V, -v ∉ V) (s : ℕ) :
    4 * s * #V ≤ dn V + 2 * s * (s + 1) * finrank ℝ (Submodule.span ℝ (V : Set E)) := by
  induction s generalizing V with
  | zero => simp
  | succ s ih =>
    obtain ⟨W, hW, hc, hd⟩ := general_line_step V hV hneg
    have h := ih W (fun v hv => hV v (hW hv)) (fun v hv hv' => hneg v (hW hv) (hW hv'))
    have hr := Submodule.finrank_mono (Submodule.span_mono
      (show (W : Set E) ⊆ (V : Set E) from hW) (R := ℝ))
    have h₁ := Nat.mul_le_mul_left (4 * (s + 1)) hc
    have h₂ := Nat.mul_le_mul_left (2 * s * (s + 1)) hr
    linarith only [h, hd, h₁, h₂]

end Erdos1085
