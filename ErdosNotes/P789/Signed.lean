import ErdosNotes.P789.Input
import ErdosNotes.P789.Threshold

/-!
Soundness of the signed-sum filter for the host of size 78.

The stride 631 is strictly larger than 9 times the maximum absolute
entry 70. This matters when detecting a bad new element. Even a shifted
bit that crosses a nominal block boundary cannot cause a false rejection.
-/

set_option autoImplicit false

namespace Erdos789

/-- All indices currently set have a signed-sum explanation. We need
one direction only. Dropping a valid bit cannot exclude a solution. -/
def Valid (P : Finset ℤ) (d : ℕ) : Prop :=
  ∀ j : ℕ, d.testBit j = true →
    ∃ U ⊆ P, ∃ V ⊆ P,
      let δ := (∑ a ∈ U, a) - (∑ a ∈ V, a)
      (j : ℤ) = 631 * (9 + (U.card : ℤ) - V.card) + 70 + δ ∧
        -70 * (P.card : ℤ) ≤ δ ∧ δ ≤ 70 * (P.card : ℤ)

set_option exponentiation.threshold 6000 in
theorem initial_valid : Valid ∅ root.diff := by
  intro j hj
  change (1 <<< (9*631 + 70) : ℕ).testBit j = true at hj
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hj
  subst j
  refine ⟨∅, Finset.Subset.refl _, ∅, Finset.Subset.refl _, ?_⟩
  simp

/-- Inserting a new entry supplies three cases according to its sign. -/
theorem valid_grow {P : Finset ℤ} {d i c : ℕ} {x : ℤ} (hx : x ∉ P)
    (bound : -70 ≤ x ∧ x ≤ 70) (hi : x = (i:ℤ) - 70)
    (hfactor : c - (c &&& (c - 1)) = 2^i) (h : Valid P d) :
    Valid (insert x P) (grow (factor 631 70 c) d) := by
  have hf : factor 631 70 c = 2 ^ (i + (631 - 70)) := by
    change (c - (c &&& (c - 1))) <<< (631 - 70) = _
    rw [hfactor, Nat.shiftLeft_eq, Nat.pow_add]
  intro j hj
  rw [hf] at hj
  change (d ||| ((d * (2 ^ (i + (631-70)))) ||| (d / (2 ^ (i + (631-70)))))).testBit j = true at hj
  rw [← Nat.shiftLeft_eq, ← Nat.shiftRight_eq_div_pow, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_shiftRight] at hj
  rcases hj with hj | ⟨hge, hj⟩ | hj
  · obtain ⟨U, hU, V, hV, hrep⟩ := h _ hj
    refine ⟨U, hU.trans (Finset.subset_insert _ _), V, hV.trans (Finset.subset_insert _ _), ?_⟩
    dsimp only at hrep ⊢
    rw [Finset.card_insert_of_notMem hx]
    omega
  · obtain ⟨U, hU, V, hV, hrep⟩ := h _ hj
    have hu : x ∉ U := fun hm => hx (hU hm)
    refine ⟨insert x U, Finset.insert_subset_insert x hU, V, hV.trans (Finset.subset_insert _ _), ?_⟩
    dsimp only at hrep ⊢
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hu, Finset.sum_insert hu]
    omega
  · obtain ⟨U, hU, V, hV, hrep⟩ := h _ hj
    have hv : x ∉ V := fun hm => hx (hV hm)
    refine ⟨U, hU.trans (Finset.subset_insert _ _), insert x V, Finset.insert_subset_insert x hV, ?_⟩
    dsimp only at hrep ⊢
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hv, Finset.sum_insert hv]
    omega

/-- The selected offsets are exactly 2 to 9 and 11 to 18.
Offset 10 would correspond to equal cardinalities. Offset 1 would
compare the empty set to all nine elements. -/
theorem forbidden_offsets {d i : ℕ} (h : (forbidden 631 d).testBit i = true) :
    ∃ j : ℕ, d.testBit j = true ∧
      (j : ℤ) % 631 = (i : ℤ) % 631 ∧ j ≠ 631*10+i ∧ j ≠ 631+i := by
  let e := (d >>> (2*631)) ||| (d >>> (11*631))
  let a := e ||| (e >>> 631)
  let b := a ||| (a >>> (2*631))
  change (b ||| (b >>> (4*631))).testBit i = true at h
  simp only [b, a, e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
  repeat' first | rcases h with h | h
  all_goals exact ⟨_, h, by omega⟩

end Erdos789
