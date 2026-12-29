import Erdos1085.AllBasic
import Erdos1085.GeneralSphere
import Erdos1085.SecondSphere

/-!
# The maximum on a sphere of radius 1/√2

This calculation works in every positive even dimension and at every
cardinality. Both the upper bound and the realizing set are included.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

/-- Spherical upper bound, with arbitrary center. -/
theorem sphere_lenz_upper {d n : ℕ} (he : Even d)
    (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : #s = n)
    (hc : ∃ c, ∀ p ∈ s, ‖p - c‖ ^ 2 = 1 / 2) :
    unitDistNum s + lenzLoss d n ≤ n.choose 2 := by
  let h := n / (2*d)
  obtain ⟨c, hc⟩ := hc
  obtain ⟨V, hcard, hV, hdn⟩ := unit_of_sphere hc
  have ha := general_unit_even_bound V hV h
  have hb := general_unit_odd_bound V hV h
  have heq := unitDistNum_add s
  rw [hs] at heq
  rw [finrank_euclideanSpace_fin, Nat.even_iff.mp he, hcard, hs, hdn] at ha hb
  simp only [ite_self, mul_zero, add_zero] at ha hb
  apply loss_upper hs h rfl
  · linarith only [ha, heq]
  · linarith only [hb, heq]

/-- Every size has a realizing set on the sphere, centered at zero. -/
theorem sphere_lenz_exists (d n : ℕ) (hd : 0 < d) (he : Even d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
      (∀ p ∈ s, ‖p‖ ^ 2 = 1 / 2) ∧ unitDistNum s + lenzLoss d n = n.choose 2 := by
  let h := n / (2*d)
  have hr : 2*h*d ≤ n ∧ n < (2*h+2)*d := layer_range hd
  have hv : ∃ V : Finset (EuclideanSpace ℝ (Fin d)), #V = n ∧ (∀ v ∈ V, ‖v‖ = 1) ∧
      (dn V + 2 * (h*(4*h+3)) * d = 2 * (4*h) * n ∨
       dn V + 2 * ((h+1)*(4*h+1)) * d = 2 * (4*h+1) * n) := by
    rcases le_total n ((2*h+1)*d) with h₁ | h₂
    · obtain ⟨V, hcard, hu, heq⟩ := even_exists_unit d h n he hr.1 h₁
      exact ⟨V, hcard, hu, Or.inl heq⟩
    · obtain ⟨V, hcard, hu, heq⟩ := odd_exists_unit d h n he h₂ hr.2.le
      exact ⟨V, hcard, hu, Or.inr heq⟩
  obtain ⟨V, hcard, hu, heq⟩ := hv
  obtain ⟨s, hs, hc, hb⟩ := sphere_of_unit V hu
  have hsn := hs.trans hcard
  refine ⟨s, hsn, hc, le_antisymm (sphere_lenz_upper he s hsn ⟨0, by simpa using hc⟩) ?_⟩
  have hadd := unitDistNum_add s
  rw [hsn, hb] at hadd
  apply loss_lower h rfl
  rcases heq with heq | heq
  · left
    linarith only [heq, hadd]
  · right
    linarith only [heq, hadd]

/-- The maximum ordered count on the prescribed sphere, with only
Mathlib definitions in the statement. -/
theorem spherical_maximum (d n : ℕ) (hd : 0 < d) (he : Even d) :
    let h := n / (2*d)
    let e := max ((4*h)*n - h*(4*h+3)*d) ((4*h+1)*n - (h+1)*(4*h+1)*d)
    IsGreatest {m : ℕ | ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
        (∃ c, ∀ p ∈ s, ‖p - c‖ ^ 2 = 1 / 2) ∧
        m = ((s ×ˢ s).filter (fun p => dist p.1 p.2 = 1)).card}
      (2 * (n.choose 2 - e)) := by
  apply ordered_maximum d n (lenzLoss d n) (fun s => ∃ c, ∀ p ∈ s, ‖p - c‖ ^ 2 = 1 / 2)
  · exact fun s hs hc => sphere_lenz_upper he s hs hc
  · obtain ⟨s, hs, hc, heq⟩ := sphere_lenz_exists d n hd he
    exact ⟨s, hs, ⟨0, by simpa using hc⟩, heq⟩

#print axioms spherical_maximum

end Erdos1085
