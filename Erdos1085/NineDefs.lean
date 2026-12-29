import Erdos1085.Orthogonal

/-! Common definitions for the odd-dimensional ninth slope. -/
set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085.Nine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support of a vector on a family of axes. -/
noncomputable def hit (I : Finset E) (x : E) : Finset E :=
  I.filter fun i => inner ℝ x i ≠ 0

@[simp] lemma mem_hit {I : Finset E} {x i : E} :
    i ∈ hit I x ↔ i ∈ I ∧ inner ℝ x i ≠ 0 := Finset.mem_filter

/-- The nonbasis vectors supported on one axis of I, possibly with an
additional component perpendicular to I. -/
noncomputable def singles (V I : Finset E) : Finset E :=
  (V \ I).filter fun x => #(hit I x) = 1

/-- Those singletons using a given axis. -/
noncomputable def fiber (V I : Finset E) (i : E) : Finset E :=
  (V \ I).filter fun x => hit I x = {i}

/-- Orthonormal as an unlabelled finite set, under unit norms. -/
def Indep (I : Finset E) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → inner ℝ x y = 0

/-- A maximal orthogonal subfamily of V. -/
structure MaxInd (V I : Finset E) : Prop where
  sub : I ⊆ V
  orth : Indep I
  dom : ∀ x ∈ V \ I, (hit I x).Nonempty

/-- The only possible counterexample after applying the previous slope. -/
structure Config [FiniteDimensional ℝ E] (V : Finset E) : Prop where
  unit : ∀ v ∈ V, ‖v‖ = 1
  neg : ∀ v ∈ V, -v ∉ V
  odd : Odd (finrank ℝ E)
  card : #V + 1 = 3 * finrank ℝ E
  reg : ∀ v ∈ V, #(nbr V v) = 4

end Erdos1085.Nine
