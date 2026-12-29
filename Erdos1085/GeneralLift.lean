import Erdos1085.SecondRows
import Erdos1085.SecondSphere
import Erdos1085.BandPeel

/-!
# An explicit sufficient dimension for the general bound

The symmetric column count reserves one entry per unoccupied row. The
resulting estimate is strong enough for the simple threshold 3d ≥ 4L+7.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

open SecondRow

private lemma combine_symm {L d n e D W r : ℕ} (hL : 4 ≤ L)
    (hd : r ≤ d + 2) (hD : D + e = (L-1) * n)
    (hp : 2 * D ≤ L * W) (hc : (2*L-3)*n + (L-2)*W ≤ (L^2-L-1) * r) :
    (2 * L - 3) * (2 * L * n) ≤ (2 * L - 3) * e + (L^2-L-1) * (L+1) * (d+2) := by
  have ha : 2*L - 3 + 3 = 2*L := by omega
  have hb : L - 1 + 1 = L := by omega
  have hc' : L - 2 + 2 = L := by omega
  have hprod : (2*L-3)*L ≤ 2*(L+1)*(L-2) := by
    linarith only [congrArg (· * L) ha, congrArg (· * (L+1)) hc', hL]
  have hw : (2*L-3)*D ≤ (L+1)*(L-2)*W := by
    linarith only [Nat.mul_le_mul_left (2*L-3) hp, Nat.mul_le_mul_right W hprod]
  have he : 2*L*n = e + (L+1)*n + D := by
    linarith only [hD, congrArg (· * n) hb]
  rw [he]
  linarith only [hw, Nat.mul_le_mul_left (L+1) hc,
    Nat.mul_le_mul_left ((L^2-L-1)*(L+1)) hd]

/-- At the indicated dimension, the symmetric count has strict slack.
The strict inequality also gives one extra unordered exceptional pair. -/
theorem symmetric_threshold {L C d : ℕ} (hL : 4 ≤ L)
    (hC : 4*C = L^2 + 3*L) (hd : 4*L + 7 ≤ 3*d) :
    (L^2-L-1) * (L+1) * (d+2) < (2*L-3) * (2*C*d) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hL
  have hs : (4+l)^2 - (4+l) - 1 = 11 + 7*l + l^2 := by
    rw [show (4+l)^2 = 16 + 8*l + l^2 by ring]
    omega
  rw [hs, show 2*(4+l)-3 = 5+2*l by omega]
  have h₁ := Nat.mul_le_mul_right ((10+3*l)*(3+l)) hd
  have h₂ := congrArg (· * ((5+2*l)*d)) hC
  linarith only [h₁, h₂, Nat.zero_le l, Nat.zero_le (l^2)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Symmetry improves the coefficient in the non-spherical row estimate. -/
theorem nonsphere_rows_symm (P : Finset E) {L : ℕ} (hL : 4 ≤ L)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < L)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    (2 * L - 3) * (2 * L * #P) ≤
      (2 * L - 3) * nonUnit2 P + (L^2-L-1) * (L+1) * (finrank ℝ E + 2) := by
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
  have hc := count_global_symm B hL hdiag hsymm hdegree (restrict_short hshort hspan)
  rw [Fintype.card_coe] at hc
  exact combine_symm hL (card_le_dim hli) (weight_identity P hdeg) hp hc

theorem nonsphere_threshold (P : Finset E) {L C : ℕ} (hL : 4 ≤ L)
    (hC : 4*C = L^2 + 3*L) (hd : 4*L + 7 ≤ 3*finrank ℝ E)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < L)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    2 * L * #P + 2 ≤ nonUnit2 P + 2 * C * finrank ℝ E := by
  have ha := nonsphere_rows_symm P hL hdegree hker
  have hb := symmetric_threshold hL hC hd
  have hc : 2 * L * #P < nonUnit2 P + 2 * C * finrank ℝ E := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * L - 3)
    rw [Nat.mul_add]
    exact lt_of_le_of_lt ha (Nat.add_lt_add_left hb _)
  have he := unitDistNum_add P
  rw [Nat.mul_assoc, Nat.mul_assoc 2 C] at hc ⊢
  omega

/-- A spherical estimate transfers to unrestricted configurations whenever
the symmetric row count is smaller than the next possible even violation. -/
theorem transfer_poly (P : Finset E) (L C η : ℕ) (hL : 4 ≤ L)
    (ht : (L^2-L-1)*(L+1)*(finrank ℝ E+2) + (2*L-3)*(2*η) <
      (2*L-3)*(2*C*finrank ℝ E+2))
    (hsph : ∀ V : Finset E, (∀ v ∈ V, ‖v‖ = 1) →
      2 * L * #V + 2 * η ≤ dn V + 2 * C * finrank ℝ E) :
    2 * L * #P + 2 * η ≤ nonUnit2 P + 2 * C * finrank ℝ E := by
  refine peel_general L _ _ ?_ P
  intro Q hdegree
  by_cases hcase : ∃ y : Q → ℝ, (∀ p, ∑ q, distM Q p q * y q = 0) ∧ ∑ q, y q ≠ 0
  · obtain ⟨y, hy, hs⟩ := hcase
    obtain ⟨c, hc⟩ := sphere_of_ker hy hs
    obtain ⟨V, hcard, hV, he⟩ := unit_of_sphere hc
    have h := hsph V hV
    rwa [hcard, he] at h
  push Not at hcase
  have ha := nonsphere_rows_symm Q hL hdegree hcase
  have hc : 2 * L * #Q + 2 * η < nonUnit2 Q + (2 * C * finrank ℝ E + 2) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * L - 3)
    rw [Nat.mul_add, Nat.mul_add (2*L-3) (nonUnit2 Q)]
    omega
  have he := unitDistNum_add Q
  rw [Nat.mul_assoc, Nat.mul_assoc 2 C] at hc ⊢
  omega

end Erdos1085
