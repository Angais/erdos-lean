import ErdosNotes.P1087.Pattern
import ErdosNotes.P1087.Dense
import ErdosNotes.P1087.Transfer
import ErdosNotes.P1087.Choices

/-!
Sharp asymptotic lower bound on the share of ordered samples
with six distinct distances in dimensions at most nine.
-/

namespace D9

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every monochromatic box of side three has a large rainbow share.
Indices may repeat in the sampling model. Their total contribution to the
argument is bounded by the collision probability of the four positions. -/
theorem rainbow_box {m n : ℕ} (hm : 0 < m) (X : Fin n → E)
    (hdim : Module.finrank ℝ E ≤ 9) (hinj : Function.Injective X)
    (A : Fin m → Fin 3 → Fin n) (ha : ∀ i, Function.Injective (A i))
    (hmon : ∀ f : Fin m → Fin 3,
       colour X (fun i => A i (f i)) = colour X (fun i => A i 0)) :
    m4 ≤ rho (X ∘ (fun i => A i 0)) + 6 / (m : ℝ) := by
  let B (i : Fin m) (z : Fin 3) := X (A i z)
  have hc : ∀ (f : Fin m → Fin 3) (i j k l : Fin m),
      (dist (B i (f i)) (B j (f j)) = dist (B k (f k)) (B l (f l))) ↔
      (dist (B i 0) (B j 0) = dist (B k 0) (B l 0)) := by
    intro f i j k l
    have h := congrFun (congrFun (congrFun (congrFun (hmon f) i) j) k) l
    rw [Bool.eq_iff_iff] at h
    simpa only [colour, B, decide_eq_true_eq] using h
  obtain ⟨U, hU⟩ := choices_clean B (fun i => hinj.comp (ha i)) hc
  let R (i j k l : Fin m) := rainbow (B i 0) (B j 0) (B k 0) (B l 0)
  let C (i j k l : Fin m) := ¬ distinct4 i j k l
  have huv : quad (Clean U) ≤ quad R + quad C := by
    apply quad_union
    intro i j k l h
    by_cases hdis : distinct4 i j k l
    · exact Or.inl (hU i j k l hdis h)
    · exact Or.inr hdis
  exact (quad_clean hm U hdim).trans
    (huv.trans (add_le_add (le_refl _) (collision_bound m hm)))

/-- The order of the quantifiers is uniform in the cloud. The threshold
depends on ε alone, including when the dimension is smaller than nine. -/
theorem rainbow_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F], Module.finrank ℝ F ≤ 9 →
      ∀ X : Fin n → F, Function.Injective X → m4 - ε ≤ rho X := by
  let δ := ε / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / δ)
  have hmp : (0 : ℝ) < m := (by positivity : 0 < 6 / δ).trans hm
  have hmn : 0 < m := Nat.cast_pos.mp hmp
  have hcol : 6 / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hmp, mul_comm]
    exact (div_lt_iff₀ hδ).mp hm
  have hpat : 0 < (Fintype.card (Pattern m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨N, hN⟩ := dense_box m (δ / (Fintype.card (Pattern m) : ℝ)) (div_pos hδ hpat)
  refine ⟨max 1 N, ?_⟩
  intro n hn F _ _ _ hd X hi
  have hn' : 0 < n := (max_le_iff.mp hn).1
  by_contra! hsmall
  let R (a b c d : Fin n) := rainbow (X a) (X b) (X c) (X d)
  have hR : ∀ i j k l, R i j k l → distinct4 i j k l := by
    intro i j k l h
    obtain ⟨ij,ik,il,jk,jl,kl⟩ := rainbow_distinct h
    exact ⟨ne_of_apply_ne X ij, ne_of_apply_ne X ik, ne_of_apply_ne X il,
      ne_of_apply_ne X jk, ne_of_apply_ne X jl, ne_of_apply_ne X kl⟩
  have hmean : (∑ x : Fin m → Fin n, rho (X ∘ x)) / (n:ℝ)^m < m4 - 2*δ := by
    rw [show 2*δ = ε by unfold δ; ring]
    exact lt_of_le_of_lt (transfer hn' hmn R hR) hsmall
  obtain ⟨S, hS, hbad, hc⟩ := bad_samples hn' X δ hδ hmean
  obtain ⟨A, ha, hf⟩ := hN n (max_le_iff.mp hn).2 S hS
  have h0 := hf (fun _ => 0)
  have hlow := hbad _ h0
  have hup := rainbow_box hmn X hd hi A ha (fun f => hc _ (hf f) _ h0)
  linarith only [hup, hlow, hcol]

end
end D9
