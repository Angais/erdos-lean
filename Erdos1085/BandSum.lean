import Erdos1085.BandCommon

/-!
# Summing kernel bounds over components

Adapted from Fernando Moreno Ruiz's `closed_bound` in
`Erdos1085/Components.lean` (copyright 2026 Fernando Moreno Ruiz, MIT).
Here the split is by vertex count. Restricting only one of the two pieces
suffices, since subtracting that projection gives the complementary piece.
-/

open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {ι : Type*} [Fintype ι]

open Classical in
/-- Restricting a kernel vector to a closed block preserves the row equations. -/
private theorem band_cut {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    {C : Finset ι} (hC : Closed (adjM M) C)
    {x : ι → ℝ} (hx : ∀ i, ∑ j, M i j * x j = 0) :
    (fun i => if i ∈ C then x i else 0) ∈ kerOn M C := by
  classical
  refine ⟨fun i => ?_, fun i hi => ite_eq_right hi⟩
  have eq : ∀ j, M i j * (if j ∈ C then x j else 0) =
      (if i ∈ C then M i j * x j else 0) := by
    intro j
    by_cases hz : M i j = 0
    · simp [hz]
    by_cases hij : i = j
    · subst j
      split_ifs <;> simp
    have hmem : i ∈ C ↔ j ∈ C :=
      ⟨fun hi => hC i hi j ⟨hij, hz⟩,
       fun hj => hC j hj i ⟨Ne.symm hij, by rwa [hsymm]⟩⟩
    simp only [hmem]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => eq j]
  by_cases hi : i ∈ C <;> simp [hi, hx i]

omit [Fintype ι] in
open Classical in
/-- Closed pieces have no crossing edges, so ordered edge counts add without a
boundary term. -/
private theorem band_edge_split {R : ι → ι → Prop} {U C : Finset ι}
    (hCU : C ⊆ U) (hc : Closed R C) (hr : Closed R (U \ C)) :
    deg2 R (U \ C) + deg2 R C = deg2 R U := by
  classical
  have restrict : ∀ W ⊆ U, Closed R W → deg2 R W =
      ∑ i ∈ W, ∑ j ∈ U, if R i j then (1 : ℕ) else 0 := by
    intro W hWU hW
    unfold deg2
    refine Finset.sum_congr rfl fun i hi => Finset.sum_subset hWU ?_
    intro j _ hj
    exact ite_eq_right (fun hij => hj (hW i hi j hij))
  rw [restrict _ Finset.sdiff_subset hr, restrict _ hCU hc, Finset.sum_sdiff hCU]
  rfl

/-- An induction principle for estimates in terms of vertex count, nullity,
and ordered edge count. The hypothesis on `P` lets the nullity of a union
be bounded from above by the sum of the two nullities. -/
theorem band_closed_induction {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    (P : ℕ → ℕ → ℕ → Prop)
    (hsplit : ∀ {m k a n l b t : ℕ},
      P m k a → P n l b → t ≤ k + l → P (m + n) t (a + b))
    (hcomp : ∀ U, IsComp (adjM M) U → P #U (finrank ℝ (kerOn M U)) (deg2 (adjM M) U))
    (U : Finset ι) (hU : Closed (adjM M) U) :
    P #U (finrank ℝ (kerOn M U)) (deg2 (adjM M) U) := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases hc : IsComp (adjM M) U
    · exact hcomp U hc
    obtain ⟨C, hCU, hne, hC, hproper⟩ :
        ∃ C ⊆ U, C.Nonempty ∧ Closed (adjM M) C ∧ C ≠ U := by
      by_contra! h
      exact hc ⟨hU, h⟩
    have hrest : Closed (adjM M) (U \ C) := by
      intro i hi j hij
      obtain ⟨hiU, hiC⟩ := Finset.mem_sdiff.mp hi
      have hji : adjM M j i := ⟨hij.1.symm, by rw [hsymm]; exact hij.2⟩
      exact Finset.mem_sdiff.mpr ⟨hU i hiU j hij, fun hj => hiC (hC j hj i hji)⟩
    have split : kerOn M U ≤ kerOn M C ⊔ kerOn M (U \ C) := by
      intro x hx
      let y : ι → ℝ := fun i => if i ∈ C then x i else 0
      have hy : y ∈ kerOn M C := band_cut hsymm hC hx.1
      refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, add_sub_cancel _ _⟩
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hx.1, hy.1, sub_zero]
      · by_cases hiC : i ∈ C
        · simp [y, hiC]
        have hiU : i ∉ U := fun h => hi (Finset.mem_sdiff.mpr ⟨h, hiC⟩)
        simp [y, hiC, hx.2 i hiU]
    have hdim := (Submodule.finrank_mono split).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
    have hleft := ih C (lt_of_le_of_ne hCU hproper) hC
    have hright := ih (U \ C) (Finset.sdiff_ssubset hCU hne) hrest
    have hcard := Finset.card_sdiff_add_card_eq_card hCU
    have hdeg := band_edge_split hCU hC hrest
    have hg := hsplit hright hleft (hdim.trans_eq (Nat.add_comm _ _))
    rwa [hcard, hdeg] at hg

/-- The subcubic nullity estimate is additive across disconnected blocks. -/
theorem band_closed_bound {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    (hcomp : ∀ U, IsComp (adjM M) U → 2 * finrank ℝ (kerOn M U) ≤ #U)
    (U : Finset ι) (hU : Closed (adjM M) U) :
    2 * finrank ℝ (kerOn M U) ≤ #U := by
  exact band_closed_induction hsymm (fun m k _ => 2 * k ≤ m)
    (by intros; omega) hcomp U hU

end Erdos1085
