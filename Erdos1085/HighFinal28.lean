import Erdos1085.HighFinal
import Erdos1085.HighSmall

/-!
The uniform high-slope bound, combining the general threshold average
with the more precise count in dimensions 28 and 29.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)

namespace Erdos1085

/-- At every slope at least 24 in the high-slope range, the nonspherical
case has strictly fewer than Ld/2 points. -/
theorem high_nonsphere28 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Finset E) {L : ℕ} (hd : 28 ≤ finrank ℝ E)
    (h24 : 24 ≤ L) (hL : 2 * (finrank ℝ E + 2) ≤ 3 * L)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < L)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    2 * #P < L * finrank ℝ E := by
  by_cases h : 30 ≤ finrank ℝ E
  · exact high_nonsphere30 P h h24 hL hdegree hker
  · exact high_nonsphere_small P h24 hd (by omega) hdegree hker

#print axioms high_nonsphere28

end Erdos1085
