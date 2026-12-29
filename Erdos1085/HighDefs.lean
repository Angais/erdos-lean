import Erdos1085.SecondRowCount

/-!
Shared definitions for the sparse matrix argument at large slopes.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High
open Erdos1085.SecondRow

variable {ι : Type*}

noncomputable def supp (B : Finset ι) (c : ι → ι → ℝ) (v : ι) :=
  B.filter fun i => c v i ≠ 0

variable [Fintype ι]

/-- Number of doubleton columns incident to a given row. -/
noncomputable def a (M : Matrix ι ι ℝ) (B : Finset ι) (i : ι) :=
  #((doubles M B).filter fun j => M i j ≠ 0)

/-- Positions with more than L/2 + 22 incident doubletons. -/
noncomputable def good (M : Matrix ι ι ℝ) (B : Finset ι) (L : ℕ) :=
  B.filter fun i => L + 44 < 2 * a M B i

/-- Doubleton columns using two good positions. -/
noncomputable def goodCols (M : Matrix ι ι ℝ) (B : Finset ι) (L : ℕ) :=
  (doubles M B).filter fun j => col M B j ⊆ good M B L

end Erdos1085.High
