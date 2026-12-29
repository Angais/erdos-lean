import ErdosNotes.P19.Savings
import ErdosNotes.P19.BySize

/-!
# Erdős–Faber–Lovász for finite abelian translation families

For every k ≥ 3 the lines of size k may use a different abelian group
structure on the points. The resulting bound is one more than the maximum
degree of the point graph. For the clique problem this means that each
vertex multiplicity ≥ 3 can have its own symmetry on the clique indices.
The common cyclic case needs just one shift.
-/

set_option autoImplicit false

namespace Erdos19

/-- Berge–Füredi bound for translation-invariant linear families. The
number of points adjacent to x is independent of x by `point_degree`. -/
theorem berge_furedi {G : Type*} [AddCommGroup G] [Fintype G]
    (F : Set (Set G)) (hl : Linear F) (ht : Stable F)
    (hs : ∀ l ∈ F, 2 ≤ Nat.card l) (x : G) :
    Colorable F (Nat.card {y : G | y ≠ x ∧ ∃ l ∈ F, x ∈ l ∧ y ∈ l} + 1) := by
  rw [point_degree F ht x]
  exact abelian_efl_full F hl ht hs

namespace EFLConfig
variable {V G : Type*} {n : ℕ} (C : EFLConfig V n)

/-- Label the cliques by a finite abelian group. Every translate of the
incidence pattern of a vertex in at least three cliques must occur. No
condition is imposed on the incidence patterns of smaller multiplicity. -/
theorem erdos19_abelian_partial [AddCommGroup G] (e : Fin n ≃ G)
    (ha : ∀ g : G, ∀ v, 3 ≤ Nat.card {i : Fin n // v ∈ C.A i} → ∃ w,
      ∀ x, v ∈ C.A (e.symm x) ↔ w ∈ C.A (e.symm (x + g))) :
    C.graph.chromaticNumber = n := by
  let : Fintype G := Fintype.ofEquiv _ e
  apply C.chromatic_of_lines e
  have hc := abelian_efl_partial _ (C.lines_linear e)
    (C.lines_stable_partial e ha) (C.lines_two e)
  rwa [← Fintype.card_congr e, Fintype.card_fin] at hc

/-- A permutation realizing each translation on the cliques suffices.
The chosen permutations need not form a group action on the vertices. -/
theorem erdos19_abelian [AddCommGroup G] (e : Fin n ≃ G)
    (ha : ∀ g : G, ∃ σ : Equiv.Perm V, ∀ v x,
      v ∈ C.A (e.symm x) ↔ σ v ∈ C.A (e.symm (x + g))) :
    C.graph.chromaticNumber = n := by
  apply C.erdos19_abelian_partial e
  intro g v _
  obtain ⟨σ,hσ⟩ := ha g
  exact ⟨σ v,hσ v⟩

/-- It suffices that shifting clique indices by one preserves all
incidence patterns of size at least three. -/
theorem erdos19_cyclic_partial [NeZero n]
    (hs : ∀ v, 3 ≤ Nat.card {i : Fin n // v ∈ C.A i} → ∃ w,
      ∀ i, v ∈ C.A i ↔ w ∈ C.A (i + 1)) :
    C.graph.chromaticNumber = n := by
  let e := Equiv.refl (Fin n)
  apply C.chromatic_of_lines e
  have hc := abelian_efl_partial _ (C.lines_linear e)
    (C.lines_stable_of_cycle_partial hs) (C.lines_two e)
  rwa [Fintype.card_fin] at hc

/-- The cyclic case of Erdős problem 19 at every positive order. -/
theorem erdos19_cyclic [NeZero n] (σ : Equiv.Perm V)
    (hs : ∀ v i, v ∈ C.A i ↔ σ v ∈ C.A (i + 1)) :
    C.graph.chromaticNumber = n :=
  C.erdos19_cyclic_partial (fun v _ => ⟨σ v,hs v⟩)

end EFLConfig

#print axioms Erdos19.berge_furedi_abelian_by_size
#print axioms Erdos19.EFLConfig.erdos19_by_size
#print axioms Erdos19.berge_furedi
#print axioms Erdos19.berge_furedi_partial
#print axioms Erdos19.EFLConfig.erdos19_abelian_partial
#print axioms Erdos19.EFLConfig.erdos19_abelian
#print axioms Erdos19.EFLConfig.erdos19_cyclic_partial
#print axioms Erdos19.EFLConfig.erdos19_cyclic

end Erdos19
