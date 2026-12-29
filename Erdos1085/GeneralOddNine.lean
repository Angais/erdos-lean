import Erdos1085.GeneralOddEight
import Erdos1085.NineRegular
import Erdos1085.NineGeometry
import Erdos1085.NineClique
import Erdos1085.NineFull

/-!
# Sharpness of the ninth slope

The four-regular exception allowed by the preceding line estimates would
contain a maximal orthogonal family of size d or d−1. The first case is
excluded by the support count on a full orthogonal basis. In the second,
two orthogonal one-coordinate vectors could replace their shared axis to
give a full basis. Hence these vectors form a clique, contradicting parity
on the remaining lines.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Nine

private theorem impossible {V : Finset E} (hV : Config V) : False := by
  obtain ⟨I, _, hI⟩ := Nine.extend hV (Finset.empty_subset V)
    (show Indep ∅ by simp [Indep])
  rcases maximal_size hV hI with hs | hs
  · have hcl : ∀ x ∈ singles V I, ∀ y ∈ singles V I, x ≠ y → inner ℝ x y ≠ 0 := by
      intro x hx y hy hne hxy
      have he := singles_same hV hI hs hx hy hxy
      obtain ⟨J, hJ, hdim⟩ := Nine.swap hV hI hs hx hy hne hxy he
      exact full_impossible hV hJ hdim
    obtain ⟨hc, hr⟩ := singles_cases hV hI hs hcl
    exact clique_false hV hI hs hc hr hcl
  · exact full_impossible hV hI hs

end Nine

/-- At least three extra nonorthogonal pairs at line slope four once
the cardinality reaches 3d−1 in odd dimension. -/
theorem nine_lines (U : Finset E) (hu : ∀ u ∈ U, ‖u‖ = 1)
    (hn : ∀ u ∈ U, -u ∉ U) (ho : Odd (finrank ℝ E))
    (hm : 3 * finrank ℝ E ≤ #U + 1) :
    8 * #U + 6 ≤ dn U + 12 * finrank ℝ E := by
  by_contra! h
  have hp := dn_eq U
  exact Nine.impossible (Nine.regular U hu hn ho hm (by omega))

/-- The extra line bound leaves a ten-pair correction after rounding
the unit vectors into antipodal pairs in odd dimension. -/
theorem general_unit_nine_bound (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) :
    18 * #V + 20 * (finrank ℝ E % 2) ≤ dn V + 54 * finrank ℝ E := by
  have hb : ∀ U : Finset E, (∀ v ∈ U, ‖v‖ = 1) → (∀ v ∈ U, -v ∉ U) →
      2 * 9 * #U + 10 * (finrank ℝ E % 2) ≤ #U + 2 * dn U + 27 * finrank ℝ E := by
    intro U hu hn
    have h₂ := general_line_two_bound U hu hn
    have h₃ := general_line_bound U hu hn 3
    have hr := Submodule.finrank_le (Submodule.span ℝ (U : Set E))
    by_cases h : Odd (finrank ℝ E) ∧ 3 * finrank ℝ E ≤ #U + 1
    · have h₄ := nine_lines U hu hn h.1 h.2
      omega
    · rw [Nat.odd_iff] at h
      omega
  have := general_from_lines V hV 9 (27 * finrank ℝ E) (10 * (finrank ℝ E % 2)) hb
  omega

/-- Transfer to arbitrary configurations from dimension fourteen in
even dimensions and seventeen in odd dimensions. -/
theorem nine_exceptional (P : Finset E) (hd : 14 + 3 * (finrank ℝ E % 2) ≤ finrank ℝ E) :
    18 * #P + 20 * (finrank ℝ E % 2) ≤ nonUnit2 P + 54 * finrank ℝ E := by
  have h := transfer_poly P 9 27 (10 * (finrank ℝ E % 2)) (by decide)
    (by norm_num; omega) (fun V hV => by
      have := general_unit_nine_bound V hV
      omega)
  omega

/-- An upper bound for unit distances at every cardinality. -/
theorem nine_upper (d : ℕ) (hd : 14 + 3 * (d % 2) ≤ d)
    (s : Finset (EuclideanSpace ℝ (Fin d))) :
    unitDistNum s + 9 * #s + 10 * (d % 2) ≤ (#s).choose 2 + 27 * d := by
  have he := nine_exceptional s
  rw [finrank_euclideanSpace_fin] at he
  have := he hd
  have := unitDistNum_add s
  omega

/-- The fourth interval in odd dimensions. -/
theorem odd_nine_exact (d n : ℕ) (ho : Odd d) (hd : 17 ≤ d)
    (h1 : 5 * d - 3 ≤ n) (h2 : n ≤ 6 * d - 4) :
    f d n + 9 * n + 10 = n.choose 2 + 27 * d := by
  obtain ⟨s, hs, he⟩ := odd_nine_exists_points d n ho h1 h2
  have hl := unitDistNum_le_f s hs
  have hu : f d n ≤ unitDistNum s := f_le fun t ht => by
    have h := nine_upper d (by omega) t
    rw [ht, Nat.odd_iff.mp ho] at h
    omega
  omega

/-- Combined odd-dimensional formula over all four intervals. -/
theorem odd_nine_band (d n : ℕ) (ho : Odd d) (hd : 17 ≤ d)
    (h1 : 2 * d ≤ n) (h2 : n ≤ 6 * d - 4) :
    (f d n : ℤ) = (n.choose 2 : ℤ) -
      max (max (4 * (n : ℤ) - 7 * d) (5 * (n : ℤ) - 10 * d + 1))
        (max (8 * (n : ℤ) - 22 * d + 7) (9 * (n : ℤ) - 27 * d + 10)) := by
  rcases le_total n (5 * d - 3) with h | h
  · have := odd_eight_band d n ho (by omega) h1 h
    omega
  · have := odd_nine_exact d n ho hd h h2
    omega

/-- The fourth interval in even dimensions. -/
theorem even_nine_exact (d n : ℕ) (ho : Even d) (hd : 14 ≤ d)
    (h1 : 5 * d ≤ n) (h2 : n ≤ 6 * d) :
    f d n + 9 * n = n.choose 2 + 27 * d := by
  obtain ⟨s, hs, he⟩ := odd_exists_points d 2 n ho h1 h2
  have hm := Nat.even_iff.mp ho
  have hl := unitDistNum_le_f s hs
  have hu : f d n ≤ unitDistNum s := f_le fun t ht => by
    have h := nine_upper d (by omega) t
    rw [ht, hm] at h
    omega
  omega

/-- Combined even-dimensional formula from dimension fourteen onward. -/
theorem even_nine_band (d n : ℕ) (ho : Even d) (hd : 14 ≤ d)
    (h1 : 2 * d ≤ n) (h2 : n ≤ 6 * d) :
    (f d n : ℤ) = (n.choose 2 : ℤ) -
      max (max (4 * (n : ℤ) - 7 * d) (5 * (n : ℤ) - 10 * d))
        (max (8 * (n : ℤ) - 22 * d) (9 * (n : ℤ) - 27 * d)) := by
  have hm := Nat.even_iff.mp ho
  rcases le_total n (4 * d) with h | h
  · have := extended_band d n (by omega) h1 (by omega)
    omega
  rcases le_total n (5 * d) with h' | h'
  · have := even_eight_exact d n ho hd h h'
    omega
  · have := even_nine_exact d n ho hd h' h2
    omega

#print axioms nine_lines
#print axioms general_unit_nine_bound
#print axioms nine_exceptional
#print axioms odd_nine_band
#print axioms even_nine_band

end Erdos1085
