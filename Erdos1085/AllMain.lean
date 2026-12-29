import Erdos1085.AllSphere
import Erdos1085.HighBound

/-!
# Exact unit-distance maxima at every cardinality in large even dimensions

The unrestricted maximum here is for arbitrary finite sets of distinct
points. There is no assumption on minimum distance, diameter, or position
on a sphere. The separate spherical theorem starts in dimension two.

The general problem in the remaining dimensions is open.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

/-- An upper bound for every finite set. -/
theorem all_lenz_upper {d n : ℕ} (hd : 28 ≤ d) (he : Even d)
    (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : #s = n) :
    unitDistNum s + exactLoss d n ≤ n.choose 2 := by
  rcases lt_or_ge n (2*d) with hn | hn
  · rw [exactLoss_small hn]
    have h := short_upper_general s
    rwa [hs, finrank_euclideanSpace_fin] at h
  · let h := n / (2*d)
    have hh : 1 ≤ h := layer_pos (by omega) hn
    have hu := all_upper_even d h hd hh s
    have hv := all_upper_odd d h hd hh s
    rw [slopeCorrection_even he, add_zero, hs] at hu hv
    rw [exactLoss_large (by omega) hn]
    exact loss_upper hs h rfl hu hv

/-- A set attaining the bound, for each n. -/
theorem all_lenz_exists (d n : ℕ) (hd : 28 ≤ d) (he : Even d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
      unitDistNum s + exactLoss d n = n.choose 2 := by
  rcases lt_or_ge n (2*d) with hn | hn
  · rw [exactLoss_small hn]
    exact small_exists_points_all d n hn.le
  · obtain ⟨s, hs, _, h⟩ := sphere_lenz_exists d n (by omega) he
    rw [exactLoss_large (by omega) hn]
    exact ⟨s, hs, h⟩

/-- The exact value of the extremal function of Erdős problem 1085. -/
theorem all_exact (d n : ℕ) (hd : 28 ≤ d) (he : Even d) :
    f d n + exactLoss d n = n.choose 2 := by
  obtain ⟨s, hs, ha⟩ := all_lenz_exists d n hd he
  have hl := unitDistNum_le_f s hs
  have hu : f d n ≤ unitDistNum s := f_le fun t ht => by
    have := all_lenz_upper hd he t ht
    omega
  omega

/-- The same result in the form of a maximum, using only Mathlib
definitions. The product counts ordered pairs, hence the factor two. -/
theorem all_maximum (d n : ℕ) (hd : 28 ≤ d) (he : Even d) :
    let h := n / (2*d)
    let e := if n ≤ d+1 then 0 else if n = d+2 then 1 else
      max ((4*h)*n - h*(4*h+3)*d) ((4*h+1)*n - (h+1)*(4*h+1)*d)
    IsGreatest {m : ℕ | ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
        m = ((s ×ˢ s).filter (fun p => dist p.1 p.2 = 1)).card}
      (2 * (n.choose 2 - e)) := by
  have h := ordered_maximum d n (exactLoss d n) (fun _ => True)
    (fun s hs _ => all_lenz_upper hd he s hs) (by
      obtain ⟨s, hs, ha⟩ := all_lenz_exists d n hd he
      exact ⟨s, hs, trivial, ha⟩)
  simpa only [true_and, exactLoss, lenzLoss] using h

/-- The first dimension in the unrestricted theorem. -/
example : f 28 168 = 13272 := by
  have h := all_exact 28 168 (by decide) (by decide)
  norm_num [exactLoss, lenzLoss, Nat.choose_two_right] at h
  omega

/-- The first interval above twice the dimension. -/
example : f 50 130 = 8215 := by
  have h := all_exact 50 130 (by decide) (by decide)
  norm_num [exactLoss, lenzLoss, Nat.choose_two_right] at h
  omega

/-- A cardinality well beyond a fixed multiple of the dimension. -/
example : f 100 3700 = 6711750 := by
  have h := all_exact 100 3700 (by decide) (by decide)
  norm_num [exactLoss, lenzLoss, Nat.choose_two_right] at h
  omega

#print axioms all_slopes
#print axioms all_exact
#print axioms all_maximum

end Erdos1085
