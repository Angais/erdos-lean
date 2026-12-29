import Erdos1085.HighDefs

/-!
The averaged incidence argument uses a variable cutoff t on twice the
doubleton degree. A row is exceptional when too many singleton columns
are active there.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High
open Erdos1085.SecondRow
variable {ι : Type*} [Fintype ι]

noncomputable def goodAt (M : Matrix ι ι ℝ) (B : Finset ι) (t : ℕ) :=
  B.filter fun i => t < 2 * a M B i

noncomputable def columnsAt (M : Matrix ι ι ℝ) (B : Finset ι) (t : ℕ) :=
  (doubles M B).filter fun j => col M B j ⊆ goodAt M B t

/-- Number of singleton columns active at a given row. -/
noncomputable def u (M : Matrix ι ι ℝ) (B : Finset ι) (v : ι) :=
  #((singles M B).filter fun k => M v k ≠ 0)

end Erdos1085.High
