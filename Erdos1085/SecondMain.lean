import Erdos1085.BandMain
import Erdos1085.SecondLower
import Erdos1085.SecondSphere
import Erdos1085.SecondRows

/-!
# A second exact interval of unrestricted unit-distance counts

Use the graph of non-unit pairs. Peeling vertices of degree at least
five leaves a set for which either a spherical inequality or a sparse
matrix estimate applies. In odd dimensions one extra non-unit pair is
necessary. The two formulas coincide at n = 3d − (d mod 2).
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Every finite point set has at least 5n − 10d + (d mod 2) exceptional
pairs in the indicated dimensions. The ordered count is doubled. -/
theorem second_exceptional (P : Finset E) (hd : 8 ≤ finrank ℝ E) :
    10 * #P + 2 * (finrank ℝ E % 2) ≤ nonUnit2 P + 20 * finrank ℝ E := by
  refine peel_general 5 _ _ ?_ P
  intro Q hdegree
  by_cases hcase : ∃ y : Q → ℝ, (∀ p, ∑ q, distM Q p q * y q = 0) ∧ ∑ q, y q ≠ 0
  · obtain ⟨y, hy, hs⟩ := hcase
    obtain ⟨c, hc⟩ := sphere_of_ker hy hs
    exact second_sphere hc
  push Not at hcase
  exact second_nonsphere Q hd (fun i => Nat.le_of_lt_succ (hdegree i)) hcase

/-- An upper bound for unit distances, valid for every cardinality. -/
theorem second_upper (d : ℕ) (hd : 8 ≤ d) (s : Finset (EuclideanSpace ℝ (Fin d))) :
    unitDistNum s + 5 * #s + d % 2 ≤ (#s).choose 2 + 10 * d := by
  have hb := second_exceptional s
  rw [finrank_euclideanSpace_fin] at hb
  have := hb hd
  have := unitDistNum_add s
  omega

/-- Exact value in the second interval, with the appropriate parity adjustment. -/
theorem second_exact (d n : ℕ) (hd : 8 ≤ d)
    (h1 : 2 * d + 2 * (d / 2) ≤ n) (h2 : n ≤ 2 * d + 4 * (d / 2)) :
    f d n + 5 * n + d % 2 = n.choose 2 + 10 * d := by
  obtain ⟨s, hs, he⟩ := second_exists_points d n h1 h2
  have hl := unitDistNum_le_f s hs
  have hu : f d n ≤ unitDistNum s := f_le fun t ht => by
    have h := second_upper d hd t
    rw [ht] at h
    omega
  omega

/-- Both exact intervals in one formula, in the integers. -/
theorem extended_band (d n : ℕ) (hd : 8 ≤ d)
    (h1 : 2 * d ≤ n) (h2 : n ≤ 2 * d + 4 * (d / 2)) :
    (f d n : ℤ) = (n.choose 2 : ℤ) -
      max (4 * (n : ℤ) - 7 * d) (5 * (n : ℤ) - 10 * d + ↑(d % 2)) := by
  rcases le_total n (2 * d + 2 * (d / 2)) with h | h
  · have := band_exact d n (by omega) h1 h
    omega
  · have := second_exact d n hd h h2
    omega

/-- The second interval without a supremum or any project-specific definition.
This version counts ordered pairs. The counting translation follows
Moreno Ruiz's original statement in Lean. -/
theorem second_mathlib (d n : ℕ) (hd : 8 ≤ d)
    (h1 : 2 * d + 2 * (d / 2) ≤ n) (h2 : n ≤ 2 * d + 4 * (d / 2)) :
    IsGreatest {m : ℤ | ∃ s : Finset (EuclideanSpace ℝ (Fin d)), s.card = n ∧
        m = ((s ×ˢ s).filter (fun p => dist p.1 p.2 = 1)).card}
      (2 * ((n.choose 2 : ℤ) - 5 * n + 10 * d - ↑(d % 2))) := by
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
  · obtain ⟨s, hs, he⟩ := second_exists_points d n h1 h2
    exact ⟨s, hs, by rw [key]; omega⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hu := second_upper d hd s
    rw [hs] at hu
    rw [key]
    omega

example : f 10 40 = 680 := by
  have h := second_exact 10 40 (by decide) (by decide) (by decide)
  norm_num [Nat.choose] at h
  omega

example : f 11 42 = 760 := by
  have h := second_exact 11 42 (by decide) (by decide) (by decide)
  norm_num [Nat.choose] at h
  omega

#print axioms second_upper
#print axioms second_exact
#print axioms extended_band
#print axioms second_mathlib

end Erdos1085
