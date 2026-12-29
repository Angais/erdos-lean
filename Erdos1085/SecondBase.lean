import Erdos1085.Orthogonal

/-!
# A necessary condition for a minimal counterexample

Deleting a set T whose complement is orthogonal to X lowers the
dimension by at least the rank of X. The parity term gives one extra
exceptional pair if the rank is even and bounds are counted strictly.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open Classical in
/-- In a minimal counterexample every deletion must cost less than the
target, allowing a one-pair correction when the isolated rank is odd. -/
def SecondKey (V : Finset E) : Prop :=
  ∀ T ⊆ V, T.Nonempty → ∀ X ⊆ V, (∀ y ∈ V \ T, ∀ x ∈ X, inner ℝ x y = 0) →
    ∑ w ∈ T, #(nbr V w) + ∑ w ∈ T, #(nbr V w \ T)
      + 20 * finrank ℝ (Submodule.span ℝ (X : Set E)) + 2 ≤
        10 * #T + 2 * (finrank ℝ (Submodule.span ℝ (X : Set E)) % 2)

end Erdos1085
