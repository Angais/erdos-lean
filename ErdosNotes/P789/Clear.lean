import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max

set_option autoImplicit false

namespace Erdos789

/-- Subtracting one leaves bit j unchanged when a lower bit is set. -/
private theorem bit_of_pred_of_lower {C i j : ℕ} (hij : i < j)
    (hi : C.testBit i = true) (hj : C.testBit j = true) :
    (C - 1).testBit j = true := by
  have hn : C % 2 ^ j ≠ 0 := by
    intro hzero
    have hm := Nat.testBit_mod_two_pow C j i
    simp [hzero, hi, hij] at hm
  have hd : (C - 1) / 2 ^ j = C / 2 ^ j := by
    apply Nat.le_antisymm (Nat.div_le_div_right (Nat.sub_le _ _))
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr
    rw [Nat.mul_comm]
    have := Nat.mod_add_div C (2 ^ j)
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hd, ← Nat.testBit_eq_decide_div_mod_eq]
  exact hj

/-- Removing the least member is safe even if C contains unused bits below it. -/
theorem clear_card {C v : ℕ} {S : Finset ℤ}
    (h : ∀ x ∈ S, ∃ i : ℕ, C.testBit i = true ∧ x = (i:ℤ) - v)
    (hs : 1 ≤ S.card) :
    ∃ T : Finset ℤ, T.card + 1 = S.card ∧
      ∀ x ∈ T, ∃ i : ℕ,
        (Nat.land C (Nat.sub C 1)).testBit i = true ∧ x = (i:ℤ) - v := by
  have hn := Finset.card_pos.mp hs
  have hm := S.min'_mem hn
  obtain ⟨i, hi, he⟩ := h _ hm
  refine ⟨S.erase (S.min' hn), Finset.card_erase_add_one hm, ?_⟩
  intro x hx
  obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx
  obtain ⟨j, hj, hjx⟩ := h x hx'
  have hlt : S.min' hn < x := lt_of_le_of_ne (S.min'_le x hx') (Ne.symm hne)
  have hij : i < j := by omega
  refine ⟨j, ?_, hjx⟩
  change (C &&& (C - 1)).testBit j = true
  rw [Nat.testBit_and, hj, bit_of_pred_of_lower hij hi hj]
  rfl

end Erdos789
