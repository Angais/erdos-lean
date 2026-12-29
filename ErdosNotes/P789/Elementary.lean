import ErdosNotes.P789.Parity
import ErdosNotes.P789.NineSix
import ErdosNotes.P789.Small.Bridge

set_option autoImplicit false

namespace Erdos789

theorem elementary_nonzero_six (A : Finset ℤ) (ha : 0 ∉ A) (hc : 37 ≤ A.card) :
    HasStrong A 6 :=
  parity_step (n := 21) (r := 9) (k := 5) (by decide) (by decide)
    nonzero_five nine_six A ha hc

theorem elementary_lower_six {m : ℕ} (hm : 38 ≤ m) : 6 ≤ subsetSumThreshold m :=
  lower_of_nonzero elementary_nonzero_six hm

theorem elementary_exact_six {m : ℕ} (hlo : 38 ≤ m) (hhi : m ≤ 43) :
    subsetSumThreshold m = 6 :=
  le_antisymm (Small.bound_43 hhi) (elementary_lower_six hlo)

#print axioms elementary_lower_six
#print axioms elementary_exact_six

end Erdos789
