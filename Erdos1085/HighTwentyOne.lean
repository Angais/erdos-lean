import Erdos1085.HighCap
import Erdos1085.SecondRows

/-!
# An additional nonspherical bound from occupied positions

A doubleton column through an occupied position must end outside the set
of occupied positions, and no two such doubletons have the same endpoints.
This gives 2q ≤ (L+p)(r-p). Using it in the weighted basis count leaves a
quadratic in p, whose maximum gives a separate bound at intermediate slopes.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)

namespace Erdos1085
open High SecondRow

/-- Eliminate weights and complete the square in the singleton count.
Here e counts ordered exceptional pairs, W and D are respectively the
basis and total deficits, and z counts all incidences on the row basis. -/
private theorem quadratic_count {L d n e D W r p q z : ℕ} (hL : 4 ≤ L)
    (hr : r ≤ d+2) (hD : D + e = (L-1)*n) (hw : 2*D ≤ L*W)
    (h2 : 2*n ≤ z+p) (h3 : 3*n ≤ z+2*p+q) (hz : z+W = L*r)
    (hq : 2*q + p*(L+p) ≤ L*r + p*r) :
    8 * (2*L*n) ≤ 8*e + 4*L*(L+1)*(d+2) + (d+4)^2 := by
  obtain ⟨l,rfl⟩ : ∃ l, L = l + 2 := ⟨L-2, by omega⟩
  rw [show l+2-1 = l+1 by omega] at hD
  have ha : 2*n+W ≤ (l+2)*r+p := by omega
  have hb : 3*n+W ≤ (l+2)*r+2*p+q := by omega
  have hmid : 2*(2*(l+2)*n) + p^2 ≤
      2*e + (l+2)*(l+3)*r + (r+2)*p := by
    linarith only [hD, hw, Nat.mul_le_mul_left l ha, hb, hq]
  have h₁ := Nat.mul_le_mul_left ((l+2)*(l+3)) hr
  have h₂ := Nat.mul_le_mul_right p hr
  have h₃ := two_mul_le_add_sq (2*p) (d+4)
  linarith only [hmid,h₁,h₂,h₃]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- A second estimate for a nonspherical configuration after deleting
vertices of high exceptional degree. At a slope with 4C = L(L+3), the
estimate suffices when 8L(d-L-1) ≥ (d+4)². -/
theorem quadratic_nonsphere (P : Finset E) {L : ℕ} (hL : 4 ≤ L)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < L)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    8 * (2*L*#P) ≤ 8 * nonUnit2 P + 4*L*(L+1)*(finrank ℝ E+2) +
      (finrank ℝ E+4)^2 := by
  obtain ⟨hsymm,hdiag,hlt⟩ := matrix_data P
  have hshort := short_of_sum_zero hsymm hdiag hlt hker
  let : DecidableEq P := fun i j => Classical.propDecidable (i = j)
  let M := distM P
  have hrow : ∀ i, #(row M i) ≤ L := fun i => by
    rw [row_size hdiag]
    exact hdegree i
  let w := fun i => L - 1 - #{j : P | adjM M i j}
  have hw : ∀ i, w i ≤ L - 1 := fun i => Nat.sub_le _ _
  have hdeg : ∀ i, #{j : P | adjM M i j} ≤ L - 1 := by
    intro i
    have := hdegree i
    unfold M
    omega
  obtain ⟨B,hli,hspan,hp⟩ := weight_basis (fun i => M i) w hw 2 L
    (fun S hS => prefix_global hL hsymm hdiag hlt hdegree hker S (by
      intro i hi
      have := hS i hi
      unfold w M at this
      omega))
  have hfree : Free M B := restrict_short hshort hspan
  obtain ⟨h2,h3⟩ := col_sums hfree
  rw [Fintype.card_coe] at h2 h3
  exact quadratic_count hL (card_le_dim hli) (weight_identity P hdeg) hp h2 h3
    (sum_eq B hdiag hdegree) (mixed_double_bound hfree hrow)

/-- At dimension thirty the intermediate estimate covers slope 21. -/
theorem twentyone_nonsphere (P : Finset E) (hd : finrank ℝ E = 30)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < 21)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    2 * 21 * #P ≤ nonUnit2 P + 2 * 126 * finrank ℝ E := by
  have h := quadratic_nonsphere P (L := 21) (by decide) hdegree hker
  rw [hd] at h ⊢
  norm_num at h
  omega

#print axioms quadratic_nonsphere
#print axioms twentyone_nonsphere
end Erdos1085
