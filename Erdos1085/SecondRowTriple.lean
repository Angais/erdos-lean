import Erdos1085.SecondRowBasis

/-!
The geometric facts needed by the two support counts. A row basis preserves
all linear relations among columns, and the distance matrix has rank at most
two more than the dimension of the ambient space.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
open Classical

namespace Erdos1085
namespace SecondRow

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {B : Finset ι}

theorem restrict_short (h : ShortFree M)
    (hspan : Set.range (fun i => M i) ⊆
      Submodule.span ℝ ((fun i => M i) '' (B : Set ι))) :
    ∀ T : Finset ι, #T ≤ 3 → ∀ x : ι → ℝ, (∀ i ∈ B, ∑ j, M i j * x j = 0) →
      (∀ j, j ∉ T → x j = 0) → x = 0 := by
  intro T hT x hx hvan
  refine h T hT x (fun i => ?_) hvan
  have hm := hspan (Set.mem_range_self i)
  refine Submodule.span_induction (p := fun v _ => ∑ j, v j * x j = 0)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨k,hk,rfl⟩
    exact hx k hk
  · simp
  · intro v w _ _ hv hw
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hv, hw, add_zero]
  · intro a v _ hv
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hv, mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem matrix_data (P : Finset E) :
    (∀ i j, distM P i j = distM P j i) ∧ (∀ i, distM P i i = 1) ∧
    (∀ i j, i ≠ j → distM P i j < 1) := by
  refine ⟨fun i j => by rw [distM, distM, norm_sub_rev], fun i => by simp [distM], ?_⟩
  intro i j h
  have hp : 0 < ‖(i : E) - j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h (Subtype.ext e))
  exact sub_lt_self _ (pow_pos hp 2)

omit [InnerProductSpace ℝ E] in
theorem weight_identity (P : Finset E) {m : ℕ}
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} ≤ m) :
    (∑ i, (m - #{j : P | adjM (distM P) i j})) + nonUnit2 P = m * #P := by
  rw [← deg2_distM, deg2]
  simp only [← Finset.card_filter, ← Finset.sum_add_distrib,
    fun i => Nat.sub_add_cancel (hdegree i), Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

theorem card_le_dim [FiniteDimensional ℝ E] {P : Finset E} {C : Finset P}
    (hc : LinearIndepOn ℝ (fun i => distM P i) (C : Set P)) :
    #C ≤ finrank ℝ E + 2 := by
  have h1 : #C ≤ (distM P).rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hsub : Submodule.span ℝ (Set.range (fun i : C => distM P i)) ≤
        Submodule.span ℝ (Set.range (distM P).row) := by
      exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)
    have hh := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card (show LinearIndependent ℝ (fun i : C => distM P i) from hc),
      Fintype.card_coe] at hh
    exact hh
  have h2 : kerOn (distM P) Finset.univ ≤ LinearMap.ker (distM P).mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker]
    funext i
    exact hx.1 i
  have h3 := Submodule.finrank_mono h2
  have h4 := LinearMap.finrank_range_add_finrank_ker (distM P).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h4
  change (distM P).rank + _ = _ at h4
  have h5 := finrank_ker P
  omega

/-- Eliminate both weights. The estimate `2 * D ≤ L * W` is exactly
what is needed to absorb the deficit in the total support size. -/
theorem combine {L d n e D W r : ℕ} (hL : 4 ≤ L)
    (hd : r ≤ d + 2) (hD : D + e = (L-1) * n)
    (hp : 2 * D ≤ L * W) (hc : (2*L-1)*n + (L-1)*W ≤ L^2 * r) :
    (2 * L - 1) * (2 * L * n) ≤ (2 * L - 1) * e + L^2 * (L+1) * (d+2) := by
  have ha : 2*L - 1 + 1 = 2*L := by omega
  have hb : L - 1 + 1 = L := by omega
  have hprod : (2*L-1)*L ≤ 2*(L+1)*(L-1) := by
    linarith only [congrArg (· * L) ha, congrArg (· * (L+1)) hb, hL]
  have hw : (2*L-1)*D ≤ (L+1)*(L-1)*W := by
    linarith only [Nat.mul_le_mul_left (2*L-1) hp, Nat.mul_le_mul_right W hprod]
  have he : 2*L*n = e + (L+1)*n + D := by
    linarith only [hD, congrArg (· * n) hb]
  rw [he]
  linarith only [hw, Nat.mul_le_mul_left (L+1) hc, Nat.mul_le_mul_left (L^2*(L+1)) hd]

/-- The extra count in dimension eight uses another basis, containing
three independent rows incident to the same column. -/
theorem exists_large_basis (hsymm : ∀ i j, M i j = M j i)
    (hshort : ShortFree M) (j : ι) (hj : 3 ≤ #{i : ι | adjM M j i}) :
    ∃ B : Finset ι, LinearIndepOn ℝ (fun i => M i) (B : Set ι) ∧
      Set.range (fun i => M i) ⊆ Submodule.span ℝ ((fun i => M i) '' (B : Set ι)) ∧
      (∃ k, 3 ≤ #{i ∈ B | M i k ≠ 0}) := by
  obtain ⟨T,ht,hcard⟩ := Finset.exists_subset_card_eq hj
  have hi : LinearIndepOn ℝ (fun i => M i) (T : Set ι) := by
    change LinearIndependent ℝ (fun i : T => M i)
    rw [Fintype.linearIndependent_iff]
    intro x hx a
    let y : ι → ℝ := fun i => if h : i ∈ T then x ⟨i,h⟩ else 0
    have hz : y = 0 := by
      apply hshort T hcard.le y
      · intro t
        rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ h => by simp [y,h]),
          ← Finset.sum_coe_sort T]
        have e := congrFun hx t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
        rw [hsymm]
        simp [y, mul_comm]
      · intro i h
        simp [y, h]
    simpa [y] using congrFun hz a.val
  obtain ⟨C, _, hsub, hspan, hli⟩ := exists_linearIndepOn_extension hi (Set.subset_univ _)
  refine ⟨C.toFinset, by simpa only [Set.coe_toFinset], by simpa using hspan,
    j, hcard.ge.trans (Finset.card_le_card ?_)⟩
  intro i h
  have hiC : i ∈ C := hsub h
  exact Finset.mem_filter.mpr ⟨by simpa using hiC, by
    rw [hsymm]
    exact (Finset.mem_filter.mp (ht h)).2.2⟩

theorem boundary {d n e D W r u v : ℕ} (hd : 8 ≤ d) (hr : r ≤ d+2)
    (hD : D + e = 4*n) (hp : 7*D ≤ 16*W) (hc : 7*n + 3*W ≤ 19*r)
    (he : 2*u + e = 2*v) (hbad : ¬ 10*n + 2*(d%2) ≤ e + 20*d) :
    d = 8 ∧ n = 27 ∧ D = 0 := by
  have hΔ : e + 20*d + 2 ≤ 10*n + 2*(d%2) := by omega
  have hW : 26*d + 2*W ≤ 214 + 14*(d%2) := by omega
  have hd8 : d = 8 := by omega
  subst d
  have hw : W = 0 ∨ W = 1 ∨ W = 2 ∨ W = 3 := by omega
  rcases hw with hw|hw|hw|hw <;> omega

end SecondRow
end Erdos1085
