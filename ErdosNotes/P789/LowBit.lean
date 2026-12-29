import Std

set_option autoImplicit false

namespace Erdos789

/-- Subtracting the mask after removing its lowest set bit recovers precisely
the power of two belonging to that bit. All other set bits survive. -/
theorem low_bit {c : Nat} (h : c ≠ 0) :
    ∃ i : Nat, c - (c &&& (c - 1)) = 2^i ∧
      ∀ j : Nat, c.testBit j = true → j ≠ i → (c &&& (c - 1)).testBit j = true := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    have hd := Nat.and_div_two (a := c) (b := c - 1)
    have hm : (c &&& (c - 1)) % 2 = 0 := by
      have hn : (c &&& (c - 1)) % 2 ≠ 1 := by
        intro hf
        rw [Nat.and_mod_two_eq_one] at hf
        omega
      omega
    by_cases hc : c % 2 = 1
    · have hq : (c - 1) / 2 = c / 2 := by omega
      rw [hq, Nat.and_self] at hd
      refine ⟨0, by rw [Nat.pow_zero]; omega, ?_⟩
      intro j hj hne
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j =>
        rw [Nat.testBit_succ] at hj ⊢
        rw [hd]
        exact hj
    · have hq : (c - 1) / 2 = c / 2 - 1 := by omega
      rw [hq] at hd
      obtain ⟨i, hi, hrest⟩ := ih (c / 2) (by omega) (by omega)
      refine ⟨i + 1, by rw [Nat.pow_succ]; omega, ?_⟩
      intro j hj hne
      cases j with
      | zero =>
        rw [Nat.testBit_zero, decide_eq_true_eq] at hj
        exact False.elim (hc hj)
      | succ j =>
        rw [Nat.testBit_succ] at hj ⊢
        rw [hd]
        exact hrest j hj (by omega)

end Erdos789
