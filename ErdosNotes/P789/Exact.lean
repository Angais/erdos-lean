import ErdosNotes.P789.ClassBounds
import ErdosNotes.P789.ExactSix
import ErdosNotes.P789.SevenForms
import ErdosNotes.P789.Tree.Certificate
import ErdosNotes.P789.Middle.Bridge

/-!
A second parity reduction gives a strong seven-set among 57 nonzero
integers. Together with the verified finite upper bounds this determines
the threshold on the two intervals in the final theorem.
-/

set_option autoImplicit false

namespace Erdos789

theorem twelve_seven (A : Finset ℤ) (hc : 12 ≤ A.card)
    (r : ℤ) (hr : r = 1 ∨ r = 3) (ha : ∀ x ∈ A, x % 4 = r) :
    HasStrong A 7 :=
  Linear.twelve_seven_of_cert Linear.no_twelve A hc r hr ha

theorem nonzero_seven (A : Finset ℤ) (ha : 0 ∉ A) (hc : 57 ≤ A.card) :
    HasStrong A 7 :=
  parity_step (n := 35) (r := 12) (k := 6) (by decide) (by decide)
    nonzero_six twelve_seven A ha hc

theorem lower_seven {m : ℕ} (hm : 58 ≤ m) : 7 ≤ subsetSumThreshold m :=
  lower_of_nonzero nonzero_seven hm

theorem exact_seven {m : ℕ} (hlo : 58 ≤ m) (hhi : m ≤ 59) :
    subsetSumThreshold m = 7 :=
  le_antisymm (Middle.bound_59 hhi) (lower_seven hlo)

theorem exact_intervals (m : ℕ) :
    (36 ≤ m → m ≤ 43 → subsetSumThreshold m = 6) ∧
    (58 ≤ m → m ≤ 59 → subsetSumThreshold m = 7) :=
  ⟨exact_six, exact_seven⟩

#print axioms twelve_seven
#print axioms lower_seven
#print axioms exact_seven
#print axioms exact_intervals

end Erdos789
