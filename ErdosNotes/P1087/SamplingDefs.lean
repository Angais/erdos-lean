import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace D9

noncomputable section

def distinct4 {V : Type} (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def rainbow {E : Type} [Dist E] (a b c d : E) : Prop :=
  [dist a b, dist a c, dist a d, dist b c, dist b d, dist c d].Nodup

open Classical in
def quad {V : Type} [Fintype V] (F : V → V → V → V → Prop) : ℝ :=
  (∑ a, ∑ b, ∑ c, ∑ d, if F a b c d then (1:ℝ) else 0) / (Fintype.card V : ℝ)^4

def rho {V E : Type} [Fintype V] [Dist E] (X : V → E) : ℝ :=
  quad (fun a b c d => rainbow (X a) (X b) (X c) (X d))

end
end D9
