import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel

/-!
# Translation-invariant linear families

A line is a set of points of a finite abelian group. An edge coloring of
the corresponding linear hypergraph gives different colors to distinct
lines passing through any common point.
-/

set_option autoImplicit false

namespace Erdos19
variable {G : Type*} [AddCommGroup G]

/-- Translation of a line by a group element. -/
def tr (g : G) (l : Set G) : Set G := {x | x - g ∈ l}

/-- All translates of one line. -/
def orb (l : Set G) : Set (Set G) := Set.range (fun g : G => tr g l)

/-- Nonzero differences of points of a line. -/
def diff (l : Set G) : Set G := {x | x ≠ 0 ∧ ∃ a ∈ l, ∃ b ∈ l, x = a - b}

/-- Two distinct lines meet in at most one point. -/
def Linear (F : Set (Set G)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ a, ∀ y ∈ a, x ∈ b → y ∈ b → x = y ∨ a = b

/-- A proper line coloring with a palette of size k. -/
def Colorable (F : Set (Set G)) (k : ℕ) : Prop :=
  ∃ c : F → Fin k, ∀ a b : F, ∀ x : G, x ∈ a.val → x ∈ b.val → c a = c b → a = b

/-- Exceptional orbits have trivial stabilizer and every nonzero
difference of a subgroup occurs on a representative. -/
def Exceptional (l : Set G) : Prop :=
  Function.Injective (fun g : G => tr g l) ∧
  ∃ H : AddSubgroup G, diff l = {x | x ∈ H ∧ x ≠ 0}

@[simp] theorem tr_zero (l : Set G) : tr 0 l = l := by
  ext x
  simp [tr]

@[simp] theorem tr_tr (g h : G) (l : Set G) : tr g (tr h l) = tr (g + h) l := by
  ext x
  simp only [tr, Set.mem_ofPred_eq, sub_add_eq_sub_sub]

theorem self_mem_orb (l : Set G) : l ∈ orb l := ⟨0, tr_zero _⟩

end Erdos19
