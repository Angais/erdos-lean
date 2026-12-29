import Erdos1085.GeneralOddTwo
import Erdos1085.GeneralLift
import Erdos1085.OddLower
import Erdos1085.SecondMain

/-!
# Sharpness of the eighth slope in odd dimensions

In dimension at least fifteen the symmetry-improved row bound transfers
the seven-pair correction from the sphere to arbitrary configurations.
The attaining construction uses one extra antipodal pair on a spare axis.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- At slope eight the correction in every odd dimension is seven pairs. -/
theorem eight_exceptional (P : Finset E) (hd : 13 + 2 * (finrank ℝ E % 2) ≤ finrank ℝ E) :
    16 * #P + 14 * (finrank ℝ E % 2) ≤ nonUnit2 P + 44 * finrank ℝ E := by
  have h := transfer_poly P 8 22 (7 * (finrank ℝ E % 2)) (by decide)
    (by norm_num; omega) (fun V hV => by
      have := general_unit_eight_bound V hV
      omega)
  omega

/-- An upper bound for unit distances at every cardinality. -/
theorem eight_upper (d : ℕ) (hd : 13 + 2 * (d % 2) ≤ d) (s : Finset (EuclideanSpace ℝ (Fin d))) :
    unitDistNum s + 8 * #s + 7 * (d % 2) ≤ (#s).choose 2 + 22 * d := by
  have he := eight_exceptional s
  rw [finrank_euclideanSpace_fin] at he
  have := he hd
  have := unitDistNum_add s
  omega

/-- Exact answer on the third interval of odd-dimensional cardinalities. -/
theorem odd_eight_exact (d n : ℕ) (ho : Odd d) (hd : 15 ≤ d)
    (h1 : 4 * d - 2 ≤ n) (h2 : n ≤ 5 * d - 3) :
    f d n + 8 * n + 7 = n.choose 2 + 22 * d := by
  obtain ⟨s, hs, he⟩ := odd_eight_exists_points d n ho h1 h2
  have hl := unitDistNum_le_f s hs
  have hu : f d n ≤ unitDistNum s := f_le fun t ht => by
    have h := eight_upper d (by omega) t
    rw [ht, Nat.odd_iff.mp ho] at h
    omega
  omega

/-- All three intervals of the odd-dimensional formula from 2d through 5d−3. -/
theorem odd_eight_band (d n : ℕ) (ho : Odd d) (hd : 15 ≤ d)
    (h1 : 2 * d ≤ n) (h2 : n ≤ 5 * d - 3) :
    (f d n : ℤ) = (n.choose 2 : ℤ) -
      max (max (4 * (n : ℤ) - 7 * d) (5 * (n : ℤ) - 10 * d + 1))
        (8 * (n : ℤ) - 22 * d + 7) := by
  have hm := Nat.odd_iff.mp ho
  rcases le_total n (4 * d - 2) with h | h
  · have := extended_band d n (by omega) h1 (by omega)
    omega
  · have := odd_eight_exact d n ho hd h h2
    omega

/-- The matching interval in even dimensions, from dimension fourteen. -/
theorem even_eight_exact (d n : ℕ) (ho : Even d) (hd : 14 ≤ d)
    (h1 : 4 * d ≤ n) (h2 : n ≤ 5 * d) :
    f d n + 8 * n = n.choose 2 + 22 * d := by
  obtain ⟨s, hs, he⟩ := even_exists_points d 2 n ho h1 h2
  have hm := Nat.even_iff.mp ho
  have hl := unitDistNum_le_f s hs
  have hu : f d n ≤ unitDistNum s := f_le fun t ht => by
    have h := eight_upper d (by omega) t
    rw [ht, hm] at h
    omega
  omega

#print axioms even_eight_exact
#print axioms eight_exceptional
#print axioms odd_eight_exact
#print axioms odd_eight_band

end Erdos1085
