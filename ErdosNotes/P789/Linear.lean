import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Integer linear forms used to express four-sum and six-term collisions. -/

set_option autoImplicit false

namespace Erdos789.Linear

abbrev Form := List Nat × List Nat
abbrev Clause := List Form

def value (x : Nat → ℤ) (f : Form) : ℤ :=
  (f.1.map x).sum - (f.2.map x).sum

def Fails (x : Nat → ℤ) (C : Clause) : Prop :=
  ∃ f ∈ C, value x f = 0

def sevenForms (l : List Nat) : List Form :=
  ((l.sublistsLen 4).map fun t => (t, [])) ++
    ((l.sublistsLen 6).flatMap fun t => t.map fun i => (t.erase i, [i]))

end Erdos789.Linear
