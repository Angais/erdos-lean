import Erdos1085.Main
import Erdos1085.BandShort
import Erdos1085.BandForce
import Erdos1085.BandPeel
import Erdos1085.BandPack
import Erdos1085.BandOdd
import Erdos1085.BandEven

/-!
# An exact band of unrestricted unit-distance counts

We use Fernando Moreno Ruiz's matrix dichotomy, lower construction and
elementary counting results, imported above. The new upper bound uses
deletion followed by zero forcing in subcubic support graphs.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Every finite point set in dimension at least five has at least
`4n - 7d` exceptional pairs. We count ordered pairs and avoid subtraction. -/
theorem band_exceptional (P : Finset E) (hd : 5 ≤ finrank ℝ E) :
    8 * #P ≤ nonUnit2 P + 14 * finrank ℝ E := by
  refine peel_bound _ ?_ P
  intro Q hdegree
  by_cases hcase : ∃ y : Q → ℝ, (∀ p, ∑ q, distM Q p q * y q = 0) ∧ ∑ q, y q ≠ 0
  · obtain ⟨y, hy, hs⟩ := hcase
    obtain ⟨c, hc⟩ := sphere_of_ker hy hs
    exact sphere_bound hc
  push Not at hcase
  have hsymm : ∀ i j, distM Q i j = distM Q j i := fun i j => by
    rw [distM, distM, norm_sub_rev]
  have hdiag : ∀ i, distM Q i i = 1 := fun i => by simp [distM]
  have hlt : ∀ i j, i ≠ j → distM Q i j < 1 := by
    intro i j h
    have hpos : 0 < ‖(i : E) - j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h (Subtype.ext e))
    exact sub_lt_self _ (pow_pos hpos 2)
  have hshort := short_of_sum_zero hsymm hdiag hlt hcase
  have hk := band_closed_budget hsymm
    (fun _ hu => ⟨band_comp_bound hsymm hdiag hdegree hshort hu,
      band_comp_regular hsymm hdiag hdegree hshort hu,
      band_comp_odd hsymm hdiag hdegree hshort hlt hcase hu,
      band_comp_even hsymm hdiag hdegree hshort hlt hcase hu⟩)
    Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_coe, deg2_distM] at hk
  unfold BandBudget at hk
  have hdim := finrank_ker Q
  have hb := closed_bound hsymm hdiag hlt hcase Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)
  rw [deg2_distM] at hb
  rcases hb with hb | hb
  · rw [hb, finrank_bot] at hdim
    omega
  · omega

/-- An unrestricted upper bound, valid for every cardinality. -/
theorem band_upper (d : ℕ) (hd : 5 ≤ d) (s : Finset (EuclideanSpace ℝ (Fin d))) :
    unitDistNum s + 4 * #s ≤ (#s).choose 2 + 7 * d := by
  have hb := band_exceptional s
  rw [finrank_euclideanSpace_fin] at hb
  have := hb hd
  have := unitDistNum_add s
  omega

/-- Exact value in the full interval from twice the dimension to three
times the dimension (one less at odd dimension). -/
theorem band_exact (d n : ℕ) (hd : 5 ≤ d)
    (h1 : 2 * d ≤ n) (h2 : n ≤ 2 * d + 2 * (d / 2)) :
    f d n + 4 * n = n.choose 2 + 7 * d := by
  obtain ⟨s, hs, he⟩ := exists_points d n h1 h2
  have hl := unitDistNum_le_f s hs
  have hu : f d n ≤ unitDistNum s := f_le fun t ht => by
    have h := band_upper d hd t
    rw [ht] at h
    omega
  omega

/-- The same result without the supremum or any project-specific definition.
This version counts ordered pairs. The counting translation follows
Moreno Ruiz's original `Statement.lean`. -/
theorem band_mathlib (d n : ℕ) (hd : 5 ≤ d)
    (h1 : 2 * d ≤ n) (h2 : n ≤ 2 * d + 2 * (d / 2)) :
    IsGreatest {m : ℤ | ∃ s : Finset (EuclideanSpace ℝ (Fin d)), s.card = n ∧
        m = ((s ×ˢ s).filter (fun p => dist p.1 p.2 = 1)).card}
      (2 * ((n.choose 2 : ℤ) - 4 * n + 7 * d)) := by
  have key : ∀ s : Finset (EuclideanSpace ℝ (Fin d)),
      ((s ×ˢ s).filter (fun p => dist p.1 p.2 = 1)).card = 2 * unitDistNum s := by
    intro s
    rw [two_mul_unitDistNum, dnum_eq_card]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨ha, hb⟩, h⟩
      exact ⟨⟨ha, hb, fun e => by simp [e] at h⟩, h⟩
    · rintro ⟨⟨ha, hb, _⟩, h⟩
      exact ⟨⟨ha, hb⟩, h⟩
  constructor
  · obtain ⟨s, hs, he⟩ := exists_points d n h1 h2
    exact ⟨s, hs, by rw [key]; omega⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hu := band_upper d hd s
    rw [hs] at hu
    rw [key]
    omega

/-- An odd-dimensional endpoint. -/
example : f 5 14 = 70 := by
  have h := band_exact 5 14 (by decide) (by decide) (by decide)
  norm_num [Nat.choose] at h
  omega

/-- An even-dimensional endpoint. -/
example : f 6 18 = 123 := by
  have h := band_exact 6 18 (by decide) (by decide) (by decide)
  norm_num [Nat.choose] at h
  omega

#print axioms band_exact
#print axioms band_mathlib
#print axioms band_upper

end Erdos1085
