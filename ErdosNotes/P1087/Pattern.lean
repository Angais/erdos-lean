import ErdosNotes.P1087.SamplingDefs
import ErdosNotes.P1087.LinesPlanes
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
The sampling argument has two stages. First find many samples with
the same pattern of equal distances and few rainbow quadruples.
A dense Cartesian product of such samples yields direction spaces.
Then compare the proportion of clean quadruples of direction spaces
with the rainbow quadruples in one of these samples.
-/

namespace D9

set_option autoImplicit false
noncomputable section
open scoped Classical

/-- A random variable with mean below t−δ and nonnegative values has a
set of mass at least δ below t when t ≤ 1. One value of any finite
colouring therefore accounts for at least δ divided by the colour count. -/
theorem dense_low_colour {Ω Γ : Type} [Fintype Ω] [Fintype Γ] [Nonempty Γ]
    (pattern : Ω → Γ) (r : Ω → ℝ) (hr : ∀ x, 0 ≤ r x) (t δ : ℝ)
    (ht : t ≤ 1)
    (hmean : (∑ x, r x) < (t - δ) * (Fintype.card Ω : ℝ)) :
    ∃ S : Finset Ω, δ / (Fintype.card Γ : ℝ) * (Fintype.card Ω : ℝ) ≤ (S.card : ℝ) ∧
      (∀ x ∈ S, r x < t) ∧ ∀ x ∈ S, ∀ y ∈ S, pattern x = pattern y := by
  let weight (x : Ω) : ℝ := if r x < t then 1 else 0
  have hw : ∀ x : Ω, t - r x ≤ weight x := by
    intro x
    unfold weight
    split
    · linarith only [ht, hr x]
    · linarith
  have hs : δ * (Fintype.card Ω : ℝ) < ∑ x, weight x := by
    apply lt_of_lt_of_le _ (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hw x))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith only [hmean]
  have hΓ : 0 < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : Fintype.card Γ • (δ / (Fintype.card Γ : ℝ) * (Fintype.card Ω : ℝ))
      < ∑ x, weight x := by
    rw [nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hΓ.ne']
    exact hs
  obtain ⟨y, hy⟩ := Fintype.exists_lt_sum_fiber_of_nsmul_lt_sum pattern hc
  let S := (Finset.univ.filter (fun x => pattern x = y)).filter (fun x => r x < t)
  refine ⟨S, ?_, ?_, ?_⟩
  · unfold weight at hy
    rw [Finset.sum_boole] at hy
    exact hy.le
  · exact fun _ hx => (Finset.mem_filter.mp hx).2
  · intro x hx z hz
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.trans
      (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.symm

theorem quad_nonneg {V : Type} [Fintype V] (F : V → V → V → V → Prop) :
    0 ≤ quad F := by
  apply div_nonneg
  · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split <;> norm_num
  · positivity

/-- Union bound for four independent uniform draws. -/
theorem quad_union {V : Type} [Fintype V] (F G H : V → V → V → V → Prop)
    (h : ∀ a b c d, F a b c d → G a b c d ∨ H a b c d) :
    quad F ≤ quad G + quad H := by
  unfold quad
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
  have hi := h a b c d
  split_ifs <;> norm_num
  tauto

variable {E : Type} [NormedAddCommGroup E]

/-- Every m-label family has at least m4 clean mass. -/
theorem quad_clean [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hm : 0 < m) (U : Fin m → Submodule ℝ E)
    (hdim : Module.finrank ℝ E ≤ 9) :
    m4 ≤ quad (Clean U) := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let w : Fin m → ℝ := fun _ => 1 / m
  have hw : ∀ i, 0 ≤ w i := by intro i; unfold w; positivity
  have hs : ∑ i, w i = 1 := by
    rw [show (∑ i, w i) = ∑ _ : Fin m, (1 : ℝ) / m from rfl, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ 1 hp.ne']
  have heq : cleanProbability U w = quad (Clean U) := by
    unfold cleanProbability quad
    simp only [Fintype.card_fin, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases h : Clean U a b c d
    · simp [w, h, one_div, mul_assoc]
      ring
    · simp [h]
  rw [← heq]
  exact clean_lower U hdim w hw hs

abbrev Pattern (m : ℕ) := Fin m → Fin m → Fin m → Fin m → Bool

/-- An equality pattern records ordered pairs of ordered pairs. -/
def colour {m n : ℕ} (X : Fin n → E) (x : Fin m → Fin n) : Pattern m :=
  fun i j k l => decide (dist (X (x i)) (X (x j)) = dist (X (x k)) (X (x l)))

/-- Extract a dense monochromatic set of samples below a threshold. -/
theorem bad_samples {m n : ℕ} (hn : 0 < n) (X : Fin n → E) (δ : ℝ) (hδ : 0 < δ)
    (hmean : (∑ x : Fin m → Fin n, rho (X ∘ x)) / (n:ℝ)^m < m4 - 2*δ) :
    ∃ S : Finset (Fin m → Fin n),
      δ / (Fintype.card (Pattern m) : ℝ) * (n:ℝ)^m ≤ (S.card : ℝ) ∧
      (∀ x ∈ S, rho (X ∘ x) < m4 - δ) ∧
      ∀ x ∈ S, ∀ y ∈ S, colour X x = colour X y := by
  have hsmall : m4 - δ ≤ 1 := by
    have hu := quartic_min 1 0 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hsum : (∑ x : Fin m → Fin n, rho (X ∘ x)) <
      (m4 - δ - δ) * (Fintype.card (Fin m → Fin n) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      show m4 - δ - δ = m4 - 2*δ by ring]
    exact (div_lt_iff₀ (by positivity)).mp hmean
  obtain ⟨S, hS, hbad, hc⟩ := dense_low_colour (colour X)
    (fun x => rho (X ∘ x)) (fun _ => quad_nonneg _) (m4 - δ) δ hsmall hsum
  rw [show (Fintype.card (Fin m → Fin n) : ℝ) = (n:ℝ)^m by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]] at hS
  exact ⟨S, hS, hbad, hc⟩

end
end D9
