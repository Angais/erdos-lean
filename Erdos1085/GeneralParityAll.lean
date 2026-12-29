import Erdos1085.GeneralLines
import Erdos1085.GeneralParity

/-!
# Equality in the bound for nonorthogonal lines

If an extremal set has (k+3)d lines, one application of the splitting
lemma leaves exactly (k+2)d lines, still extremal. We descend to the
case of two lines per dimension.
-/

set_option autoImplicit false

open scoped Finset
open Module (finrank)
namespace Erdos1085

private theorem line_equality {k d m a : ℕ}
    (hm : (k + 3) * d ≤ m + d)
    (hhi : a + 4 * m ≤ 2 * (k + 3) * (k + 2) * d)
    (hlo : 4 * (k + 2) * m ≤ a + 2 * (k + 2) * (k + 3) * d) :
    m = (k + 2) * d ∧ a = 2 * (k + 2) * (k + 1) * d := by
  have h₁ : (k + 2) * d ≤ m := by
    rw [show (k + 3) * d = (k + 2) * d + d by ring] at hm
    omega
  have h₂ : m ≤ (k + 2) * d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * (k + 3) by omega)
    nlinarith only [hhi, hlo]
  have he := le_antisymm h₂ h₁
  subst m
  exact ⟨rfl, by nlinarith only [hhi, hlo]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At every integral multiple s ≥ 2 of the dimension, equality in
the bound for distinct lines requires the dimension to be even. -/
theorem general_parity [FiniteDimensional ℝ E] (V : Finset E)
    (hV : ∀ v ∈ V, ‖v‖ = 1) (hneg : ∀ v ∈ V, -v ∉ V) (d : ℕ)
    (hr : finrank ℝ (Submodule.span ℝ (V : Set E)) ≤ d) (s : ℕ) (hs : 2 ≤ s)
    (hc : #V = s * d) (hdn : dn V = 2 * s * (s - 1) * d) : Even d := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm] at hk
  subst s
  clear hs
  induction k generalizing V with
  | zero =>
    exact general_parity_two V hV hneg d hr hc hdn
  | succ k ih =>
    obtain ⟨W, hw, hcard, hcost⟩ := general_line_step V hV hneg
    have hu : ∀ w ∈ W, ‖w‖ = 1 := fun w h => hV w (hw h)
    have hn : ∀ w ∈ W, -w ∉ W := fun w h h' => hneg w (hw h) (hw h')
    have hrW : finrank ℝ (Submodule.span ℝ (W : Set E)) ≤ d :=
      (Submodule.finrank_mono (Submodule.span_mono (by exact_mod_cast hw))).trans hr
    have hb := general_line_bound W hu hn (k + 2)
    obtain ⟨hm, ha⟩ := line_equality (k := k) (d := d) (m := #W) (a := dn W)
      (hc.ge.trans (hcard.trans (Nat.add_le_add_left hr _)))
      (hcost.trans hdn.le)
      (hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hrW) _))
    exact ih W hu hn hrW hm ha

end Erdos1085
