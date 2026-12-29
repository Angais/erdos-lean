import Erdos1085.GeneralSphere
import Erdos1085.GeneralOdd

/-!
# An odd-dimensional correction on the sphere

For the slope L the two adjacent bounds for distinct lines each come
with a correction. The integer number of lines either falls below
(k+1)d by at least one, or reaches that threshold. In both cases the
correction after pairing is at least L−4 in odd dimension.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
namespace Erdos1085

private theorem odd_interpolation {k j m a d : ℕ} (hj : j ≤ 3) (hk : 1 ≤ k)
    (hlo : 4 * k * m + 2 * (k - 1) ≤ a + 2 * k * (k + 1) * d)
    (hhi : 4 * (k + 1) * m + 2 * k ≤ a + 2 * (k + 1) * (k + 2) * d) :
    2 * (4 * k + 1 + j) * m + (4 * k + 1 + j - 4) ≤
      m + 2 * a + (k + 1) * (4 * k + 1 + 2 * j) * d := by
  have hs : 4 * k + 1 + j - 4 + 4 = 4 * k + 1 + j := by omega
  rcases lt_or_ge m ((k + 1) * d) with hm | hm
  · have he : k - 1 + 1 = k := by omega
    have hm' : m + 1 ≤ (k + 1) * d := hm
    have hmul := Nat.mul_le_mul_left j hm'
    linarith only [hlo, he, hs, hm', hmul, Nat.zero_le j]
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hm
    subst m
    have hmul := Nat.mul_le_mul_right t hj
    linarith only [hhi, hs, hj, hmul, Nat.zero_le t]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Every intermediate slope L has the odd-dimensional correction L−4. -/
theorem general_unit_interpolate_strong (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1)
    (k j : ℕ) (hj : j ≤ 3) :
    2 * (4 * k + 1 + j) * #V + 2 * ((4 * k + 1 + j - 4) * (finrank ℝ E % 2)) ≤
      dn V + 2 * ((k + 1) * (4 * k + 1 + 2 * j)) * finrank ℝ E := by
  have hbasic := general_unit_interpolate V hV k j hj
  by_cases hk : 1 ≤ k
  · rcases Nat.mod_two_eq_zero_or_one (finrank ℝ E) with hd | hd
    · simpa only [hd, mul_zero, ite_self] using hbasic
    rw [hd, mul_one, mul_assoc 2 ((k + 1) * (4 * k + 1 + 2 * j))]
    apply general_from_lines V hV
    intro U hu hn
    have hb (s : ℕ) := general_lines_odd U hu hn s (Nat.odd_iff.mpr hd)
    exact odd_interpolation hj hk (hb k) (hb (k + 1))
  · have hz : 4 * k + 1 + j - 4 = 0 := by omega
    simpa only [hz, zero_mul, ite_eq_right hk] using hbasic

/-- Slope 4h with odd-dimensional correction 4h−4. -/
theorem general_unit_even_bound_strong (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) (h : ℕ) :
    2 * (4 * h) * #V + 2 * ((4 * h - 4) * (finrank ℝ E % 2)) ≤
      dn V + 2 * (h * (4 * h + 3)) * finrank ℝ E := by
  cases h with
  | zero => simp
  | succ k =>
    have hmid := general_unit_interpolate_strong V hV k 3 (by decide)
    rw [show 4 * k + 1 + 3 = 4 * (k + 1) by ring,
      show 4 * k + 1 + 2 * 3 = 4 * (k + 1) + 3 by ring] at hmid
    exact hmid

/-- Slope 4h+1 with odd-dimensional correction 4h−3. -/
theorem general_unit_odd_bound_strong (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) (h : ℕ) :
    2 * (4 * h + 1) * #V + 2 * ((4 * h + 1 - 4) * (finrank ℝ E % 2)) ≤
      dn V + 2 * ((h + 1) * (4 * h + 1)) * finrank ℝ E := by
  exact general_unit_interpolate_strong V hV h 0 (by decide)

end Erdos1085
