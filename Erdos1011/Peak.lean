import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximizing a two-variable expression on an integer segment

With `x + y = t`, the expression `a*x + b*y + x*y` is a concave quadratic
in `x` with real maximum at `(a + t - b) / 2`. Rounding down and clamping
to `[0,t]` gives a maximizing integer. For zero mixed coefficient, one of
the two endpoints is optimal.
-/

set_option autoImplicit false

namespace Erdos1011

/-- The maximum of `a*x + b*y + c*x*y` for `x + y = t` when `c ≤ 1`.
Natural subtraction handles clamping at zero. -/
def peak (a b c t : ℕ) : ℕ :=
  if c = 0 then max a b * t
  else
    let u := min t ((a + t - b) / 2)
    a * u + b * (t - u) + u * (t - u)

@[simp] theorem peak_zero (a b t : ℕ) : peak a b 0 t = max a b * t := by
  simp [peak]

private theorem split_best (a b t x y u v : ℕ)
    (hu : u = min t ((a + t - b) / 2)) (huv : u + v = t) (hxy : x + y = t) :
    a * x + b * y + x * y ≤ a * u + b * v + u * v := by
  rcases lt_trichotomy x u with h | h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hbal : b + x ≤ a + v := by omega
    rw [show y = v + d by omega]
    nlinarith [Nat.mul_le_mul_right d hbal]
  · rw [h, show y = v by omega]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hbal : a + y ≤ b + u := by omega
    rw [show v = y + d by omega]
    nlinarith [Nat.mul_le_mul_right d hbal]

theorem peak_le (a b c x y : ℕ) (hc : c ≤ 1) :
    a * x + b * y + c * x * y ≤ peak a b c (x + y) := by
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · simp only [Nat.zero_mul, Nat.add_zero, peak_zero, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right x (le_max_left a b))
      (Nat.mul_le_mul_right y (le_max_right a b))
  · simp only [peak, Nat.one_ne_zero, ite_false, Nat.one_mul]
    exact split_best a b (x + y) x y _ _ rfl (Nat.add_sub_of_le (min_le_left _ _)) rfl

theorem peak_attained (a b c t : ℕ) (hc : c ≤ 1) :
    ∃ x y : ℕ, x + y = t ∧ a * x + b * y + c * x * y = peak a b c t := by
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · rcases le_total a b with h | h
    · exact ⟨0, t, by simp, by simp [max_eq_right h]⟩
    · exact ⟨t, 0, by simp, by simp [max_eq_left h]⟩
  · let u := min t ((a + t - b) / 2)
    exact ⟨u, t - u, Nat.add_sub_of_le (min_le_left _ _), by simp [peak, u]⟩

private theorem half_square (m u : ℕ) (hu : u = m / 2) :
    (m - u) * u = m ^ 2 / 4 := by
  rcases (show m = 2 * u ∨ m = 2 * u + 1 by omega) with h | h
  · rw [show m - u = u by omega]
    have hm : m ^ 2 = 4 * (u * u) := by rw [h]; ring
    omega
  · rw [show m - u = u + 1 by omega]
    have hm : m ^ 2 = 4 * ((u + 1) * u) + 1 := by rw [h]; ring
    omega

/-- Once `t` reaches the absolute difference of the two linear coefficients,
the real vertex lies in the segment. The only correction is rounding. -/
theorem peak_one (a b t : ℕ) (ha : a ≤ b + t) (hb : b ≤ a + t) :
    peak a b 1 t = b * t + (a + t - b) ^ 2 / 4 := by
  let u := min t ((a + t - b) / 2)
  let v := t - u
  have hu : u = (a + t - b) / 2 := by unfold u; omega
  have huv : u + v = t := Nat.add_sub_of_le (min_le_left _ _)
  have he : a + v = a + t - b - u + b := by omega
  change a * u + b * v + u * v = _
  rw [← half_square _ _ hu]
  calc
    _ = b * v + (a + v) * u := by ring
    _ = _ := by rw [he, ← huv]; ring

end Erdos1011
