import Erdos1085.HighTwentyOne

/-!
The intermediate nonspherical estimate at slope twenty in dimensions
twenty-eight and twenty-nine. The latter includes the parity correction.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)

namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem low_twenty (P : Finset E) (hd : finrank ℝ E = 28 ∨ finrank ℝ E = 29)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < 20)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    2 * 20 * #P + 2 * (finrank ℝ E % 2) ≤ nonUnit2 P + 2 * 115 * finrank ℝ E := by
  have h := quadratic_nonsphere P (L := 20) (by decide) hdegree hker
  rcases hd with hd | hd <;> rw [hd] at h ⊢ <;> norm_num at h ⊢ <;> omega

#print axioms low_twenty

end Erdos1085
