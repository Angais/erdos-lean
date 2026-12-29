import ErdosNotes.P789.Tree.Pos048
import ErdosNotes.P789.Tree.Zero030

/-! Kernel-checked linear certificate. -/
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Erdos789.Linear

theorem no_twelve (x : Nat → ℤ)
    (hx : ∀ i < 12, ∀ j < 12, i < j → x i < x j)
    (hn : ∀ i < 12, ∀ j < 12, x i + x j ≠ 0)
    (hc : 0 ≤ x 4 + x 5 + x 6 + x 7)
    (hf : ∀ l : List Nat, l.Nodup → l.length = 7 → (∀ i ∈ l, i < 12) →
      Fails x (sevenForms l)) : False :=
  refutation_sound p1555 z970 x hx hn hc hf

#print axioms no_twelve

end Erdos789.Linear
