import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer polynomial certificates for planar configurations

The coefficients are stored in increasing powers. Every certificate uses a
single real root in the closed interval [0,1]. Existence uses the intermediate
value theorem. An identity at that root follows from a polynomial multiple
of the defining equation, checked exactly in the kernel.
-/

set_option autoImplicit false

namespace Erdos959.Algebraic

abbrev Poly := List ℤ

noncomputable def val (t : ℝ) : Poly → ℝ
  | [] => 0
  | a :: p => (a : ℝ) + t * val t p

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def scale (k : ℤ) : Poly → Poly
  | [] => []
  | a :: p => (k * a) :: scale k p

def sub (p q : Poly) : Poly := add p (scale (-1) q)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def mass : Poly → ℤ
  | [] => 0
  | a :: p => |a| + mass p

theorem val_add (t : ℝ) (p q : Poly) :
    val t (add p q) = val t p + val t q := by
  induction p generalizing q with
  | nil => simp [add, val]
  | cons a p ih =>
    cases q with
    | nil => simp [add, val]
    | cons b q =>
      simp only [add, val, Int.cast_add, ih]
      ring

theorem val_scale (t : ℝ) (k : ℤ) (p : Poly) :
    val t (scale k p) = (k : ℝ) * val t p := by
  induction p with
  | nil => simp [scale, val]
  | cons a p ih =>
    simp only [scale, val, Int.cast_mul, ih]
    ring

theorem val_sub (t : ℝ) (p q : Poly) :
    val t (sub p q) = val t p - val t q := by
  simp [sub, val_add, val_scale, sub_eq_add_neg]

theorem val_mul (t : ℝ) (p q : Poly) :
    val t (mul p q) = val t p * val t q := by
  induction p with
  | nil => simp [mul, val]
  | cons a p ih =>
    rw [mul, val_add, val_scale, val, val, ih]
    push_cast
    ring

theorem val_single (t : ℝ) (a : ℤ) : val t [a] = a := by
  simp [val]

theorem abs_val_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : Poly) :
    |val t p| ≤ (mass p : ℝ) := by
  induction p with
  | nil => simp [mass, val]
  | cons a p ih =>
    rw [mass, Int.cast_add, Int.cast_abs, val]
    apply (abs_add_le ..).trans
    apply add_le_add (le_refl _)
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ih

theorem val_zero_of_mass_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p : Poly} (h : mass p = 0) : val t p = 0 := by
  have b := abs_val_le ht p
  rw [h, Int.cast_zero] at b
  exact abs_nonpos_iff.mp b

theorem val_continuous (p : Poly) : Continuous (fun t => val t p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

def atZero (p : Poly) : ℤ := p.headD 0

def atOne : Poly → ℤ
  | [] => 0
  | a :: p => a + atOne p

theorem val_atZero (p : Poly) : val 0 p = (atZero p : ℝ) := by
  cases p <;> simp [atZero, val]

theorem val_atOne (p : Poly) : val 1 p = (atOne p : ℝ) := by
  induction p <;> simp_all [atOne, val]

theorem has_root {p : Poly} (lo : atZero p ≤ 0) (hi : 0 ≤ atOne p) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, val t p = 0 := by
  have h : (0 : ℝ) ∈ Set.Icc (val 0 p) (val 1 p) := by
    rw [val_atZero, val_atOne]
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  exact intermediate_value_Icc (zero_le_one' ℝ) (val_continuous p).continuousOn h

end Erdos959.Algebraic
