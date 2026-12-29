module

public import Erdos1183.CertCore
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
# Verifying the nine-byte population count

Each summand in the core checker selects the lowest bit of each byte after
a shift. Modulo 255, every byte has weight one. Thus eight such lanes add
up to the population count, since the total is at most 72.
-/
@[expose] public section

namespace Erdos1183

open Finset

private def byteMask : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + 256 * byteMask n

private def lanes (n z : Nat) : Nat :=
  ∑ r ∈ range 8, (z >>> r &&& byteMask n)

private theorem byte_split (z n : Nat) :
    z &&& byteMask (n+1) = z % 2 + 256 * ((z >>> 8) &&& byteMask n) := by
  have h₀ : byteMask (n+1) % 256 = 1 := by rw [byteMask]; omega
  have h₁ : byteMask (n+1) / 256 = byteMask n := by rw [byteMask]; omega
  have h₂ : (z &&& byteMask (n+1)) % 256 = z % 2 := by
    rw [show (256:Nat) = 2^8 by rfl, Nat.and_mod_two_pow, ← show (256:Nat) = 2^8 by rfl, h₀]
    have h : (z % 256 &&& 1) = z % 256 % 2 :=
      Nat.and_two_pow_sub_one_eq_mod (z % 256) 1
    rw [h]; omega
  have h₃ : (z &&& byteMask (n+1)) / 256 = (z >>> 8) &&& byteMask n := by
    rw [show (256:Nat) = 2^8 by rfl, Nat.and_div_two_pow, Nat.shiftRight_eq_div_pow,
      ← show (256:Nat) = 2^8 by rfl, h₁]
  exact (Nat.mod_add_div (z &&& byteMask (n+1)) 256 |>.symm).trans
    (by rw [h₂, h₃])

private theorem lanes_succ (n z : Nat) :
    lanes (n+1) z = (∑ i ∈ range 8, bitOf z i) + 256 * lanes n (z >>> 8) := by
  unfold lanes bitOf
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [byte_split, ← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_comm i 8]

private theorem lanes_mod (n z : Nat) :
    lanes n z ≡ ∑ i ∈ range (8 * n), bitOf z i [MOD 255] := by
  induction n generalizing z with
  | zero => simp [lanes, byteMask, Nat.ModEq]
  | succ n ih =>
    rw [lanes_succ, Nat.mul_succ, Nat.add_comm (8*n), Finset.sum_range_add]
    refine Nat.ModEq.add (Nat.ModEq.refl _) ?_
    have h := (show 256 ≡ 1 [MOD 255] by decide).mul (ih (z >>> 8))
    rw [Nat.one_mul] at h
    simpa only [bitOf, ← Nat.shiftRight_add] using h

/-- The core's eight masked additions count exactly the 72 lowest bits. -/
theorem popc_eq_sum (z : Nat) : popc z = ∑ i ∈ range 72, bitOf z i := by
  have h : lanes 9 z % 255 = (∑ i ∈ range 72, bitOf z i) % 255 := lanes_mod 9 z
  have h₁ : (∑ i ∈ range 72, bitOf z i) ≤ 72 :=
    calc
      _ ≤ ∑ _ ∈ range 72, 1 := Finset.sum_le_sum (fun i _ => by unfold bitOf; omega)
      _ = 72 := by simp
  rw [Nat.mod_eq_of_lt (by omega : (∑ i ∈ range 72, bitOf z i) < 255)] at h
  refine Eq.trans ?_ h
  unfold lanes popc lane
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.shiftRight_zero]
  rfl

end Erdos1183
