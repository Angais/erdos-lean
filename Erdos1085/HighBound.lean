import Erdos1085.GeneralThreshold
import Erdos1085.SecondMain
import Erdos1085.HighFinal28
import Erdos1085.HighTwenty
import Erdos1085.GeneralLift
import Erdos1085.GeneralSphereOdd

/-!
# Unrestricted upper bounds at every cardinality

The two slopes 4h and 4h+1 have coefficients C satisfying 4C = L(L+3).
On a sphere the bounds follow from the line estimates. Otherwise the
sparse matrix argument suffices for low slopes. At higher slopes the
cardinality bound lets us invoke the previous inequality.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The uniform lower bound on the ordered number of exceptional pairs. -/
def Slope (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L C : ℕ) : Prop :=
  ∀ P : Finset E, 2 * L * #P + 2 * slopeCorrection (finrank ℝ E) L ≤
    nonUnit2 P + 2 * C * finrank ℝ E

/-- Reduction to the corresponding spherical inequality and a bound
valid only below the new cardinality threshold. -/
private theorem slope_transfer {L C : ℕ} (hL : 4 ≤ L) (hmod : L % 4 ≤ 1)
    (hc : 4 * C = L * (L+3)) (hd : 28 ≤ finrank ℝ E)
    (hsph : ∀ V : Finset E, (∀ v ∈ V, ‖v‖ = 1) →
      2 * L * #V + 2 * ((L - 4) * (finrank ℝ E % 2)) ≤ dn V + 2 * C * finrank ℝ E)
    (hstep : ∀ P : Finset E, 2 * #P < L * finrank ℝ E + (L % 2) * finrank ℝ E →
      2 * L * #P + 2 * slopeCorrection (finrank ℝ E) L ≤ nonUnit2 P + 2 * C * finrank ℝ E) :
    Slope E L C := by
  intro P
  refine peel_general L _ _ ?_ P
  intro Q hdegree
  by_cases hcase : ∃ y : Q → ℝ, (∀ p, ∑ q, distM Q p q * y q = 0) ∧ ∑ q, y q ≠ 0
  · obtain ⟨y, hy, hs⟩ := hcase
    obtain ⟨c, hc'⟩ := sphere_of_ker hy hs
    obtain ⟨V, hcard, hV, he⟩ := unit_of_sphere hc'
    have h := hsph V hV
    rw [hcard, he] at h
    have := slopeCorrection_le (finrank ℝ E) L
    omega
  push Not at hcase
  -- Below dimension fifty the symmetric estimate saves one extra pair.
  by_cases hs : 4*L + 7 ≤ 3*finrank ℝ E ∧ finrank ℝ E < 50
  · have hh := nonsphere_threshold Q hL (show 4*C = L^2 + 3*L by linarith only [hc])
      hs.1 hdegree hcase
    have hη : slopeCorrection (finrank ℝ E) L ≤ 1 := by
      rw [slopeCorrection, ite_eq_right (by omega)]
      rcases (show finrank ℝ E % 2 = 0 ∨ finrank ℝ E % 2 = 1 by omega) with he | he <;>
        rw [he] <;> omega
    omega
  by_cases ht : 3 * L < 2 * (finrank ℝ E + 2) ∧ 50 ≤ finrank ℝ E
  · exact low_nonsphere Q hL ht.2 hc ht.1 hdegree hcase
  have hcases : (L = 20 ∧ finrank ℝ E = 28) ∨ (L = 21 ∧ finrank ℝ E ≤ 30) ∨
      (24 ≤ L ∧ 2 * (finrank ℝ E + 2) ≤ 3 * L) := by omega
  rcases hcases with ⟨rfl, h28⟩ | ⟨rfl, h30⟩ | ⟨h24, hlarge⟩
  · -- The remaining even slope at the lower dimension boundary.
    have hh := low_twenty Q (Or.inl h28) hdegree hcase
    have hC : C = 115 := by omega
    rw [hC, h28]
    rw [h28] at hh
    norm_num [slopeCorrection] at hh ⊢
    exact hh
  · -- At an odd slope there is room for one more dimension term.
    apply hstep Q
    rw [show 21 % 2 = 1 by decide, one_mul]
    exact high_nonsphere_transition Q (by decide) (by omega) (by omega) (by omega)
      hdegree hcase
  · apply hstep Q
    exact lt_of_lt_of_le (high_nonsphere28 Q hd h24 hlarge hdegree hcase)
      (Nat.le_add_right _ _)

/-- The two supporting inequalities for each h, in every dimension
at least twenty-eight and for every number of points. -/
theorem all_slopes (hd : 28 ≤ finrank ℝ E) (h : ℕ) (hh : 1 ≤ h) :
    Slope E (4*h) (h*(4*h+3)) ∧ Slope E (4*h+1) ((h+1)*(4*h+1)) := by
  induction h, hh using Nat.le_induction with
  | base =>
    constructor
    · intro P
      have h := band_exceptional P (by omega)
      have hz : slopeCorrection (finrank ℝ E) (4*1) = 0 := by simp [slopeCorrection]
      rw [hz]
      omega
    · intro P
      have h := second_exceptional P (by omega)
      have hz : slopeCorrection (finrank ℝ E) (4*1+1) = finrank ℝ E % 2 := by
        norm_num [slopeCorrection]
      rw [hz]
      omega
  | succ h _ ih =>
    have h₁ : Slope E (4*(h+1)) ((h+1)*(4*(h+1)+3)) := by
      refine slope_transfer (by omega) (by omega) (by ring) hd
        (fun V hV => general_unit_even_bound_strong V hV (h+1)) ?_
      intro P hs
      rw [show 4*(h+1) % 2 = 0 by omega, zero_mul, add_zero] at hs
      exact high_step_three hs (ih.2 P)
    refine ⟨h₁, slope_transfer (by omega) (by omega) (by ring) hd
      (fun V hV => general_unit_odd_bound_strong V hV (h+1)) ?_⟩
    intro P hs
    rw [show (4*(h+1)+1) % 2 = 1 by omega, one_mul] at hs
    exact high_step_one hs (h₁ P)

/-- Upper bound on the number of unit distances at the first slope. -/
theorem all_upper_even (d h : ℕ) (hd : 28 ≤ d) (hh : 1 ≤ h)
    (s : Finset (EuclideanSpace ℝ (Fin d))) :
    unitDistNum s + (4*h)* #s + slopeCorrection d (4*h) ≤ (#s).choose 2 + h*(4*h+3)*d := by
  have hb := (all_slopes (E := EuclideanSpace ℝ (Fin d))
    (by rwa [finrank_euclideanSpace_fin]) h hh).1 s
  rw [finrank_euclideanSpace_fin] at hb
  have ha := unitDistNum_add s
  linarith only [hb, ha]

/-- Upper bound on the number of unit distances at the next slope. -/
theorem all_upper_odd (d h : ℕ) (hd : 28 ≤ d) (hh : 1 ≤ h)
    (s : Finset (EuclideanSpace ℝ (Fin d))) :
    unitDistNum s + (4*h+1)* #s + slopeCorrection d (4*h+1) ≤
      (#s).choose 2 + (h+1)*(4*h+1)*d := by
  have hb := (all_slopes (E := EuclideanSpace ℝ (Fin d))
    (by rwa [finrank_euclideanSpace_fin]) h hh).2 s
  rw [finrank_euclideanSpace_fin] at hb
  have ha := unitDistNum_add s
  linarith only [hb, ha]

end Erdos1085
