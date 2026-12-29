import ErdosNotes.P789.Elementary
import ErdosNotes.P789.Ten.Certificate

/-!
The ten-positive result is due to the work recorded at
https://github.com/coleski/erdos789. The proof here uses a separate
parity reduction and a smaller system of constraints.

Using that result sharpens the elementary six-set guarantee from
38 to 36 arbitrary integers.
-/

set_option autoImplicit false

namespace Erdos789

theorem ten_five (A : Finset ℤ) (hp : ∀ x ∈ A, 0 < x) (hc : 10 ≤ A.card) :
    HasStrong A 5 :=
  ten_positive_five Ten.impossible A hp hc

theorem nineteen_five (A : Finset ℤ) (ha : 0 ∉ A) (hc : 19 ≤ A.card) :
    HasStrong A 5 :=
  one_sign (n := 10) ten_five A ha hc

theorem nonzero_six (A : Finset ℤ) (ha : 0 ∉ A) (hc : 35 ≤ A.card) :
    HasStrong A 6 :=
  parity_step (n := 19) (r := 9) (k := 5) (by decide) (by decide)
    nineteen_five nine_six A ha hc

theorem lower_six {m : ℕ} (hm : 36 ≤ m) : 6 ≤ subsetSumThreshold m :=
  lower_of_nonzero nonzero_six hm

theorem exact_six {m : ℕ} (hlo : 36 ≤ m) (hhi : m ≤ 43) :
    subsetSumThreshold m = 6 :=
  le_antisymm (Small.bound_43 hhi) (lower_six hlo)

#print axioms ten_five
#print axioms lower_six
#print axioms exact_six

end Erdos789
