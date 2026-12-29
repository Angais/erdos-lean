import Erdos1085.HighCapDefs

/-!
Numerical estimates for the threshold average. The parameter e is an
optional increase in the transition cardinality between two slopes.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High
open Erdos1085.SecondRow

/-- Under a putative counterexample, fewer than r/2 + 5 columns
are singletons. -/
theorem cap_singletons {L d n r p q e : ℕ} (hL : 3 ≤ L) (hr : r ≤ d+2)
    (hfirst : 2*(d+2) + 20 < 4*L + 3*e) (hn : L*d + e ≤ 2*n)
    (hp : p ≤ r) (h3 : 3*n ≤ L*r + 2*p + q) (hq : q ≤ L * (r-p)) :
    2*p ≤ r+9 := by
  have hq' : q + L*p ≤ L*r := by
    refine le_trans (Nat.add_le_add_right hq _) ?_
    rw [← Nat.mul_add, Nat.sub_add_cancel hp]
  by_contra! h
  have he : L-2+2 = L := by omega
  have hm := Nat.mul_le_mul_left (L-2) (show r+10 ≤ 2*p from h)
  linarith only [hn, hr, h3, hq', hfirst, Nat.mul_le_mul_left L hr, hm,
    he, congrArg (· * r) he, congrArg (· * p) he]

/-- Every singleton column already has one nonzero entry on B.
Thus outside B it contributes at most L − 1 to the activity count. -/
theorem cap_outside {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {L : ℕ}
    (hsymm : ∀ i j, M i j = M j i) (hrow : ∀ i, #(row M i) ≤ L) (B : Finset ι) :
    (∑ v ∈ Finset.univ \ B, u M B v) ≤ (L-1) * #(singles M B) := by
  let T := Finset.univ \ B
  calc
    _ = ∑ j ∈ singles M B, #(col M T j) := by
      simp only [u, col, Finset.card_filter, T]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j ∈ singles M B, (L-1) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hc : #(col M B j) = 1 := (Finset.mem_filter.mp hj).2
      have hsub : col M B j ⊆ row M j := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hsymm]
          exact (Finset.mem_filter.mp hi).2⟩
      have hs : col M T j ⊆ row M j \ col M B j := by
        intro i hi
        obtain ⟨hiT, hij⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rwa [hsymm]⟩, fun h =>
          (Finset.mem_sdiff.mp hiT).2 (Finset.mem_filter.mp h).1⟩
      have ht := Finset.card_le_card hs
      rw [Finset.card_sdiff_of_subset hsub, hc] at ht
      exact ht.trans (Nat.sub_le_sub_right (hrow j) _)
    _ = _ := by simp [Nat.mul_comm]

/-- Combining the capped incidence estimate and the threshold average
forces Ld + 9e ≤ 16L + 9d + 63. -/
theorem cap_impossible {L d n r p q e F : ℕ} (hr : r ≤ d+2)
    (hlast : 16*L + 9*d + 63 < L*d + 9*e) (hn : L*d + e ≤ 2*n)
    (hp : 2*p ≤ r+9) (h3 : 3*n ≤ L*r + 2*p + q)
    (hc1 : L*r ≤ F + 2*q + 2*p) (hc2 : F + 2*q + 4*p ≤ L*r + r + 9)
    (ht : p + q ≤ 2*r + F + 2*p) : False := by
  have hF : F + 6*n ≤ 3*L*r + r + 9 := by linarith only [hc2, h3]
  have hineq : L*r ≤ 6*r + 3*F + 18 := by linarith only [hc1, ht, hp]
  linarith only [hF, hineq, hlast, hn, hr, Nat.mul_le_mul_left L hr]

theorem cap_last {d L : ℕ} (hd : 30 ≤ d) (hL : 24 ≤ L) :
    16*L + 9*d + 63 < L*d + 9*0 := by
  have hs : d-16+16 = d := by omega
  linarith only [hd, Nat.mul_le_mul_right (d-16) hL, hs, congrArg (L * ·) hs]

end Erdos1085.High
