import Erdos1085.GeneralAntipodal
import Erdos1085.GeneralPaired
import Erdos1085.GeneralParityAll

/-!
# Supporting inequalities on the sphere

Round to opposite pairs, then keep one vector on each line. Two consecutive
line bounds meet at (k+1)d lines. Equality at that corner forces d even
when k is positive.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lift an inequality for single representatives to arbitrary unit vectors. -/
theorem general_from_lines (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1)
    (L C η : ℕ)
    (h : ∀ U : Finset E, (∀ v ∈ U, ‖v‖ = 1) → (∀ v ∈ U, -v ∉ U) →
      2 * L * #U + η ≤ #U + 2 * dn U + C) :
    2 * L * #V + 2 * η ≤ dn V + 2 * C := by
  obtain ⟨W, hw, hneg, hcost⟩ := general_antipodal V hV L
  obtain ⟨U, hu, hn, hcard, hdn⟩ := general_paired W hw hneg
  rw [hcard, hdn] at hcost
  linarith only [hcost, h U hu hn]

private theorem line_interpolation {k j m a d : ℕ} (hj : j ≤ 3)
    (hlo : 4 * k * m ≤ a + 2 * k * (k + 1) * d)
    (hhi : 4 * (k + 1) * m ≤ a + 2 * (k + 1) * (k + 2) * d)
    (hpar : 1 ≤ k → m = (k + 1) * d → a = 2 * (k + 1) * k * d → Even d) :
    2 * (4 * k + 1 + j) * m + (if 1 ≤ k then d % 2 else 0) ≤
      m + 2 * a + (k + 1) * (4 * k + 1 + 2 * j) * d := by
  by_contra! hbad
  have hc : (if 1 ≤ k then d % 2 else 0) ≤ 1 := by split <;> omega
  have he : m + 2 * a + (k + 1) * (4 * k + 1 + 2 * j) * d ≤
      2 * (4 * k + 1 + j) * m := by omega
  have hm : m = (k + 1) * d := by
    rcases lt_trichotomy m ((k + 1) * d) with h | h | h
    · have hmul := Nat.mul_le_mul_left j h.le
      linarith only [hlo, he, h, hmul]
    · exact h
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h.le
      subst m
      have hmul := Nat.mul_le_mul_right t hj
      linarith only [hhi, he, h, hmul]
  have ha : a = 2 * (k + 1) * k * d := by
    rw [hm] at hlo he
    linarith only [hlo, he]
  have hη : (if 1 ≤ k then d % 2 else 0) = 0 := by
    split
    · exact Nat.even_iff.mp (hpar (by assumption) hm ha)
    · rfl
  rw [hη, hm, ha] at hbad
  linarith only [hbad]

variable [FiniteDimensional ℝ E]

/-- All four integer slopes between two successive line bounds. -/
theorem general_unit_interpolate (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1)
    (k j : ℕ) (hj : j ≤ 3) :
    2 * (4 * k + 1 + j) * #V + 2 * (if 1 ≤ k then finrank ℝ E % 2 else 0) ≤
      dn V + 2 * ((k + 1) * (4 * k + 1 + 2 * j)) * finrank ℝ E := by
  rw [mul_assoc 2 ((k + 1) * (4 * k + 1 + 2 * j))]
  apply general_from_lines V hV
  intro U hu hn
  have hr := Submodule.finrank_le (Submodule.span ℝ (U : Set E))
  have hb (s : ℕ) : 4 * s * #U ≤ dn U + 2 * s * (s + 1) * finrank ℝ E :=
    (general_line_bound U hu hn s).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _)
  exact line_interpolation hj (hb k) (hb (k + 1))
    (fun hk hc ha => general_parity U hu hn _ hr (k + 1) (by omega) hc ha)

/-- The slope 4h bound, with a parity correction from h = 2 onward. -/
theorem general_unit_even_bound (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) (h : ℕ) :
    2 * (4 * h) * #V + 2 * (if 2 ≤ h then finrank ℝ E % 2 else 0) ≤
      dn V + 2 * (h * (4 * h + 3)) * finrank ℝ E := by
  cases h with
  | zero => simp
  | succ k =>
    have hmid := general_unit_interpolate V hV k 3 (by decide)
    rw [show 4 * k + 1 + 3 = 4 * (k + 1) by ring,
      show 4 * k + 1 + 2 * 3 = 4 * (k + 1) + 3 by ring] at hmid
    simpa only [Nat.succ_le_succ_iff] using hmid

/-- The slope 4h+1 bound, with a parity correction from h = 1 onward. -/
theorem general_unit_odd_bound (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) (h : ℕ) :
    2 * (4 * h + 1) * #V + 2 * (if 1 ≤ h then finrank ℝ E % 2 else 0) ≤
      dn V + 2 * ((h + 1) * (4 * h + 1)) * finrank ℝ E := by
  exact general_unit_interpolate V hV h 0 (by decide)

end Erdos1085
