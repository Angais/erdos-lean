import Erdos1085.SecondRowTriple
import Erdos1085.SecondRowPrefix
import Erdos1085.SecondRowSymm

/-!
# A sparse matrix bound for a distance matrix whose kernel sums to zero

After removal of high-degree vertices, assign each row its deficit from
the degree bound. A row basis adapted to the weight filtration captures
enough of the total deficit to apply the support count. The additional
symmetric count and a second basis at the boundary improve the threshold
for slope five to dimension eight.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
open Classical

namespace Erdos1085
open SecondRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- At slope L, the deficit from the count of exceptional pairs is at most
L²(L+1)(d+2)/(4L-2). Exceptional pairs are counted twice here. -/
theorem nonsphere_rows (P : Finset E) {L : ℕ} (hL : 4 ≤ L)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < L)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    (2 * L - 1) * (2 * L * #P) ≤
      (2 * L - 1) * nonUnit2 P + L^2 * (L+1) * (finrank ℝ E + 2) := by
  obtain ⟨hsymm,hdiag,hlt⟩ := matrix_data P
  have hshort := short_of_sum_zero hsymm hdiag hlt hker
  let w := fun i => L - 1 - #{j : P | adjM (distM P) i j}
  have hw : ∀ i, w i ≤ L - 1 := fun i => Nat.sub_le _ _
  have hdeg : ∀ i, #{j : P | adjM (distM P) i j} ≤ L - 1 := by
    intro i
    have := hdegree i
    omega
  obtain ⟨B,hli,hspan,hp⟩ := weight_basis (fun i => distM P i) w hw 2 L
    (fun S hS => prefix_global hL hsymm hdiag hlt hdegree hker S (by
      intro i hi
      have := hS i hi
      unfold w at this
      omega))
  have hc := count_global B hL hdiag hdegree (restrict_short hshort hspan)
  rw [Fintype.card_coe] at hc
  exact combine hL (card_le_dim hli) (weight_identity P hdeg) hp hc

/-- At slope five the desired inequality holds already in dimension eight,
including the integer correction for odd dimensions. -/
theorem second_nonsphere (P : Finset E) (hd : 8 ≤ finrank ℝ E)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} ≤ 4)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    10 * #P + 2 * (finrank ℝ E % 2) ≤ nonUnit2 P + 20 * finrank ℝ E := by
  obtain ⟨hsymm,hdiag,hlt⟩ := matrix_data P
  have hshort := short_of_sum_zero hsymm hdiag hlt hker
  let w := fun i => 4 - #{j : P | adjM (distM P) i j}
  have hw : ∀ i, w i ≤ 4 := fun i => Nat.sub_le _ _
  obtain ⟨B,hli,hspan,hp⟩ := weight_basis (fun i => distM P i) w hw 7 16
    (fun S hS => second_prefix_strong hsymm hdiag hlt hdegree hker S (by
      intro i hi
      have := hS i hi
      unfold w at this
      omega))
  have hc := second_count_symm B hdiag hsymm hdegree (restrict_short hshort hspan)
  rw [Fintype.card_coe] at hc
  by_contra hbad
  obtain ⟨he, hn, hD⟩ := boundary hd (card_le_dim hli) (weight_identity P hdegree)
    hp hc (unitDistNum_add P) hbad
  -- In the only possible equality case all vertices have degree four.
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < #P by omega)
  let j : P := ⟨x,hx⟩
  have hj : 3 ≤ #{i : P | adjM (distM P) j i} := by
    have h := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    change (∑ i, w i) = 0 at hD
    have hz : w j = 0 := by omega
    unfold w at hz
    omega
  obtain ⟨C,hC,hsp,hlarge⟩ := exists_large_basis hsymm hshort j hj
  have hcnt := second_count_large C hdiag hsymm hdegree (restrict_short hshort hsp) hlarge
  rw [Fintype.card_coe] at hcnt
  have hdim := card_le_dim hC
  omega

#print axioms nonsphere_rows
#print axioms second_nonsphere

end Erdos1085
