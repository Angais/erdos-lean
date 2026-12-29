import Erdos1085.SecondRows

/-!
# Comparing the rank bound and the supporting lines

At slopes L with 3L < 2(d+2), the weighted row estimate is strong
enough on its own. Above that threshold we use the previous supporting
line whenever the number of points is strictly below Ld/2.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

/-- Odd-dimensional improvement. For d at least sixty the rank
estimate permits the full L − 4 correction. -/
def slopeCorrection (d L : ℕ) : ℕ :=
  (if 60 ≤ d then L - 4 else min (L - 4) 1) * (d % 2)

theorem slopeCorrection_le (d L : ℕ) :
    slopeCorrection d L ≤ (L - 4) * (d % 2) := by
  apply Nat.mul_le_mul_right
  split_ifs <;> omega

theorem slopeCorrection_even {d : ℕ} (hd : Even d) (L : ℕ) :
    slopeCorrection d L = 0 := by
  rw [slopeCorrection, Nat.even_iff.mp hd, mul_zero]

private lemma correction_step {d K L : ℕ} (h : K ≤ L) :
    slopeCorrection d L + K ≤ slopeCorrection d K + L := by
  unfold slopeCorrection
  rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with he | he <;>
    rw [he] <;> split_ifs <;> omega

/-- The gap after clearing denominators in the low-slope estimate. -/
private lemma low_gap {L d : ℕ} (hL : 4 ≤ L) (hd : 50 ≤ d)
    (hs : 3 * L < 2 * (d+2)) :
    4 * L * (L+1) + 8 * slopeCorrection d L + 3 * d ≤ 3 * L * d := by
  have hη : slopeCorrection d L + 4 ≤ L := by
    have := slopeCorrection_le d L
    rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with h | h <;> rw [h] at this <;> omega
  by_cases h : 4 * L + 16 ≤ 3 * d
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ L by omega)
    linarith only [hη, Nat.mul_le_mul_left k h]
  · have hsmall : slopeCorrection d L ≤ 1 := by
      have hh : ¬ 60 ≤ d := by omega
      rw [slopeCorrection, ite_eq_right hh]
      rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with he | he <;> rw [he] <;> omega
    have h' : 4 * L + 10 ≤ 3 * d := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ L by omega)
    have hk : 12 ≤ k := by omega
    linarith only [hsmall, Nat.mul_le_mul_left k h', hk]

/-- At each designated slope 4C = L(L+3). The rank bound implies the
target, including its parity correction, below the large-slope threshold. -/
theorem low_threshold {L C d : ℕ} (hL : 4 ≤ L) (hd : 50 ≤ d)
    (hc : 4 * C = L * (L+3)) (hs : 3 * L < 2 * (d+2)) :
    L^2 * (L+1) * (d+2) + (2*L-1) * (2 * slopeCorrection d L) ≤
      (2*L-1) * (2*C*d) := by
  have h₁ := Nat.mul_le_mul_left L (low_gap hL hd hs)
  have h₂ := Nat.mul_le_mul_right (2 * slopeCorrection d L)
    (Nat.sub_le (2*L) 1)
  have h₃ := congrArg (fun x => (2*L-1) * x * d) hc
  have h₄ := congrArg (fun x => x * (L * (L+3)) * d)
    (show 2*L-1+1 = 2*L by omega)
  linarith only [h₁, h₂, h₃, h₄]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- General low-slope bound outside the sphere. -/
theorem low_nonsphere (P : Finset E) {L C : ℕ} (hL : 4 ≤ L)
    (hd : 50 ≤ finrank ℝ E) (hc : 4 * C = L * (L+3))
    (hs : 3 * L < 2 * (finrank ℝ E + 2))
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < L)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    2 * L * #P + 2 * slopeCorrection (finrank ℝ E) L ≤ nonUnit2 P + 2*C*finrank ℝ E := by
  have h := nonsphere_rows P hL hdegree hker
  have hh := low_threshold hL hd hc hs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * L - 1 by omega)
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- From slope 4h+1 directly to 4h+4. The coefficients differ by 6(h+1). -/
theorem high_step_three {h d n b : ℕ} (hs : 2 * n < 4 * (h+1) * d)
    (hprev : 2 * (4*h+1) * n + 2 * slopeCorrection d (4*h+1) ≤
      b + 2 * ((h+1)*(4*h+1)) * d) :
    2 * (4*(h+1)) * n + 2 * slopeCorrection d (4*(h+1)) ≤
      b + 2 * ((h+1)*(4*(h+1)+3)) * d := by
  have hh : n < 2 * (h+1) * d := by linarith only [hs]
  have hc := correction_step (d := d) (show 4*h+1 ≤ 4*(h+1) by omega)
  linarith only [Nat.succ_le_of_lt hh, hprev, hc]

/-- From slope 4h to 4h+1. The coefficients differ by 2h+1. -/
theorem high_step_one {h d n b : ℕ} (hs : 2 * n < (4*h+1) * d + d)
    (hprev : 2 * (4*h) * n + 2 * slopeCorrection d (4*h) ≤
      b + 2 * (h*(4*h+3)) * d) :
    2 * (4*h+1) * n + 2 * slopeCorrection d (4*h+1) ≤
      b + 2 * ((h+1)*(4*h+1)) * d := by
  have hc := correction_step (d := d) (show 4*h ≤ 4*h+1 by omega)
  have hh : n < (2*h+1)*d := by linarith only [hs]
  linarith only [Nat.succ_le_of_lt hh, hprev, hc]

end Erdos1085
