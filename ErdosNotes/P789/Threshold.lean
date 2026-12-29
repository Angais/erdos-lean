/-
The definitions of IsSubsetSumSeparatingCard and subsetSumThreshold are
adapted from google-deepmind/formal-conjectures,
FormalConjectures/ErdosProblems/789.lean.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0

The property of B is factored out as Separating. All results below are
proved independently of the conjecture statements.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace Erdos789

/-- Only nonempty subsets are compared. They may overlap. -/
def Separating (B : Finset ℤ) : Prop :=
  ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
    ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

def IsSubsetSumSeparatingCard (n m : ℕ) : Prop :=
  ∀ A : Finset ℤ, A.card = n → ∃ B : Finset ℤ, B ⊆ A ∧ m ≤ B.card ∧ Separating B

noncomputable def subsetSumThreshold (n : ℕ) : ℕ :=
  sSup {m | IsSubsetSumSeparatingCard n m}

theorem Separating.mono {B C : Finset ℤ} (h : Separating B) (hCB : C ⊆ B) :
    Separating C :=
  fun T hT S hS => h T (Finset.Subset.trans hT hCB) S (Finset.Subset.trans hS hCB)

/-- A single obstruction yields the same upper bound for every smaller host size. -/
theorem threshold_le_of_obstruction {m k : ℕ} {A : Finset ℤ} (hm : m ≤ A.card)
    (h : ∀ B ⊆ A, B.card = k + 1 → Separating B → False) :
    subsetSumThreshold m ≤ k := by
  obtain ⟨A', hA', hsize⟩ := Finset.exists_subset_card_eq hm
  apply csSup_le'
  intro b hb
  change IsSubsetSumSeparatingCard m b at hb
  obtain ⟨B, hB, hcard, hsep⟩ := hb A' hsize
  apply Nat.le_of_not_gt
  intro hk
  obtain ⟨C, hC, hCcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ B.card from hk.trans_le hcard)
  exact h C (Finset.Subset.trans hC (Finset.Subset.trans hB hA')) hCcard (hsep.mono hC)

theorem threshold_le {m : ℕ} {A : Finset ℤ} (hm : m ≤ A.card)
    (h : ∀ B ⊆ A, B.card = 9 → Separating B → False) :
    subsetSumThreshold m ≤ 8 :=
  threshold_le_of_obstruction hm h

theorem list_threshold_le {m : ℕ} {host : List ℤ} (hd : host.Nodup) (hm : m ≤ host.length)
    (h : ∀ B ⊆ host.toFinset, B.card = 9 → Separating B → False) :
    subsetSumThreshold m ≤ 8 :=
  threshold_le (A := host.toFinset) (by rwa [List.toFinset_card_of_nodup hd]) h

end Erdos789
