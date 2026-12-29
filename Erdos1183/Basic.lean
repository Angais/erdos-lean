/-
Adapted from Nicolas Fernando Martini, erdos-1183-sublattice-bounds,
Erdos1183/Basic.lean, Apache-2.0. See NOTICE and LICENSE.
Changes by Angaisb_ with OpenAI Codex (GPT-6.3 Astra), December 2026.
Keep only the definition needed for the rank construction.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Erdos1183

variable {α : Type*} [DecidableEq α]

/-- A finite family of finite sets closed under pairwise union and intersection. -/
def UIClosed (F : Finset (Finset α)) : Prop :=
  ∀ ⦃A : Finset α⦄, A ∈ F → ∀ ⦃B : Finset α⦄, B ∈ F → A ∪ B ∈ F ∧ A ∩ B ∈ F

end Erdos1183
