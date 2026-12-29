import Erdos1085.Components

/-!
Shared definitions for the subcubic matrix bound.
-/

open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {ι : Type*} [Fintype ι]

open Classical in
/-- Each vertex has at most three neighbours off the diagonal. -/
def SubcubicM (M : Matrix ι ι ℝ) : Prop :=
  ∀ i, #{j : ι | adjM M i j} ≤ 3

/-- No nonzero kernel vector is supported on at most three entries. -/
def ShortFree (M : Matrix ι ι ℝ) : Prop :=
  ∀ T : Finset ι, #T ≤ 3 → ∀ x : ι → ℝ, (∀ i, ∑ j, M i j * x j = 0) →
    (∀ i ∉ T, x i = 0) → x = 0

end Erdos1085
