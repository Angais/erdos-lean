import Erdos1085.HighAvgDefs

/-!
For the threshold average, a singleton incidence counts twice.
Truncation at the slope ensures nonnegative deficits.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High
open Erdos1085.SecondRow
variable {ι : Type*} [Fintype ι]

noncomputable def singleAt (M : Matrix ι ι ℝ) (B : Finset ι) (i : ι) :=
  #((singles M B).filter fun j => M i j ≠ 0)

noncomputable def cap (M : Matrix ι ι ℝ) (B : Finset ι) (L : ℕ) (i : ι) :=
  min L (a M B i + 2 * singleAt M B i)

noncomputable def capGood (M : Matrix ι ι ℝ) (B : Finset ι) (L s : ℕ) :=
  B.filter fun i => s < cap M B L i

noncomputable def capColumns (M : Matrix ι ι ℝ) (B : Finset ι) (L s : ℕ) :=
  ((singles M B) ∪ (doubles M B)).filter fun j => col M B j ⊆ capGood M B L s

end Erdos1085.High
