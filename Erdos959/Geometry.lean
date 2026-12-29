import Erdos959.Polynomial
import Mathlib.Tactic.FieldSimp

/-!
# Certifying exact unit pairs and separating distinct squared distances

For a fixed positive denominator d the pair (X,Y) encodes the point
(X(t)/d, √3 Y(t)/d). A pair label is the nearest integer to one million
times the squared distance. Equal distances therefore have equal labels.
One distinguished label carries a stronger proof of exact unit distance.
-/

set_option autoImplicit false

namespace Erdos959.Algebraic

abbrev Point := Poly × Poly
abbrev Entry := ℕ × Poly

def resolution : ℕ := 1000000

def quad (A B : Point) : Poly :=
  let u := sub A.1 B.1
  let v := sub A.2 B.2
  add (mul u u) (scale 3 (mul v v))

noncomputable def x (t : ℝ) (d : ℤ) (A : Point) : ℝ := val t A.1 / d
noncomputable def y (t : ℝ) (d : ℤ) (A : Point) : ℝ := Real.sqrt 3 * val t A.2 / d

noncomputable def sqDist (t : ℝ) (d : ℤ) (A B : Point) : ℝ :=
  (x t d A - x t d B)^2 + (y t d A - y t d B)^2

theorem quad_spec (t : ℝ) {d : ℤ} (hd : 0 < d) (A B : Point) :
    val t (quad A B) = (d : ℝ)^2 * sqDist t d A B := by
  simp only [quad, val_add, val_scale, val_mul, val_sub, sqDist, x, y]
  push_cast
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [hs]
  ring

def testPair (P : Poly) (d : ℤ) (A B : Point) (e : Entry) : Bool :=
  let q := quad A B
  decide (0 < e.1) &&
    if e.1 == resolution then
      decide (mass (sub (sub q [d*d]) (mul P e.2)) = 0)
    else
      decide (2 * mass (sub (scale resolution q) [(e.1 : ℤ)*d*d]) < d*d)

def Good (z : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ (k = resolution → z = 1) ∧ |(resolution : ℝ) * z - k| < 1 / 2

theorem testPair_sound {t : ℝ} {d : ℤ} {P : Poly} {A B : Point} {e : Entry}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hr : val t P = 0) (hd : 0 < d)
    (h : testPair P d A B e = true) : Good (sqDist t d A B) e.1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have d2 : 0 < (d : ℝ)^2 := by positivity
  simp only [testPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  have H := h.2
  by_cases hu : e.1 = resolution
  · rw [ite_eq_left hu, decide_eq_true_eq] at H
    have H' := val_zero_of_mass_zero ht H
    rw [val_sub, val_sub, val_single, quad_spec t hd, val_mul, hr] at H'
    push_cast at H'
    have hz : sqDist t d A B = 1 := by
      apply mul_left_cancel₀ d2.ne'
      linarith
    refine ⟨fun _ => hz, ?_⟩
    rw [hu, hz, mul_one, sub_self, abs_zero]
    norm_num
  · rw [ite_eq_right hu, decide_eq_true_eq] at H
    refine ⟨fun e => (hu e).elim, ?_⟩
    let r := sub (scale resolution (quad A B)) [(e.1 : ℤ)*d*d]
    have err : 2 * (mass r : ℝ) < (d : ℝ)^2 := by
      rw [pow_two]
      exact_mod_cast H
    have hval : val t r = (d : ℝ)^2 * ((resolution : ℝ) * sqDist t d A B - e.1) := by
      unfold r
      rw [val_sub, val_scale, val_single, quad_spec t hd]
      push_cast
      ring
    have bd := abs_val_le ht r
    rw [hval, abs_mul, abs_of_pos d2] at bd
    apply (mul_lt_mul_iff_right₀ d2).mp
    linarith

theorem Good.ne_zero {z : ℝ} {k : ℕ} (h : Good z k) : z ≠ 0 := by
  intro hz
  have low : (1 : ℝ) ≤ k := by exact_mod_cast h.1
  have h' := (abs_lt.mp h.2.2).1
  rw [hz, mul_zero] at h'
  linarith

theorem Good.unique {z : ℝ} {k l : ℕ} (hk : Good z k) (hl : Good z l) : k = l := by
  have a := abs_lt.mp hk.2.2
  have b := abs_lt.mp hl.2.2
  have p : k < l + 1 := by exact_mod_cast (show (k : ℝ) < (l : ℝ) + 1 by linarith)
  have q : l < k + 1 := by exact_mod_cast (show (l : ℝ) < (k : ℝ) + 1 by linarith)
  omega

end Erdos959.Algebraic
