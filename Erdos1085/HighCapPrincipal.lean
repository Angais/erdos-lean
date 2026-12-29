import Erdos1085.HighPrincipal
import Erdos1085.HighCapDefs

/-!
# Principal block with a threshold on singleton incidences

A retained row already has an expansion on its own position. Use it
regardless of the number of active singletons. Other rows in the block
have at most one good position by the incidence estimate.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High
open Erdos1085.SecondRow

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {B : Finset ι} {c : ι → ι → ℝ}

/-- The diagonal and symmetry allow at most two rows per good position
among retained rows and rows passing the singleton threshold. -/
theorem high_cap_principal {L s : ℕ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hlt : ∀ i j, i ≠ j → M i j < 1)
    (hexp : ∀ v j, M v j = ∑ i ∈ B, c v i * M i j)
    (hinc : ∀ v, v ∉ B → L + u M B v + 1 ≤ 2*s →
      #(supp B c v ∩ capGood M B L s) ≤ 1) :
    #((capColumns M B L s).filter fun v => v ∈ B ∨ L + u M B v + 1 ≤ 2*s)
      ≤ 2 * #(capGood M B L s) := by
  let c' : ι → ι → ℝ := fun v => if v ∈ B then Pi.single v 1 else c v
  have hexp' : ∀ v j, M v j = ∑ i ∈ B, c' v i * M i j := by
    intro v j
    by_cases hv : v ∈ B
    · rw [Finset.sum_eq_single_of_mem v hv ?_]
      · simp [c', hv]
      · intro i _ hne
        simp [c', hv, Pi.single_eq_of_ne hne]
    · simpa only [c', ite_eq_right hv] using hexp v j
  refine principal_block_count hsymm hdiag hlt hexp'
    (fun _ hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2) ?_
  intro v hv
  by_cases hvB : v ∈ B
  · have hs : ∀ i ∈ supp B c' v, i = v := by
      intro i hi
      by_contra hne
      exact (Finset.mem_filter.mp hi).2 (by simp [c', hvB, Pi.single_eq_of_ne hne])
    exact Finset.card_le_one.mpr fun i hi j hj =>
      (hs i (Finset.mem_inter.mp hi).1).trans (hs j (Finset.mem_inter.mp hj).1).symm
  · have hsize := hinc v hvB ((Finset.mem_filter.mp hv).2.resolve_left hvB)
    simpa only [supp, c', ite_eq_right hvB] using hsize

#print axioms high_cap_principal

end Erdos1085.High
