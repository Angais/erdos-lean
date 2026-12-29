import ErdosNotes.P1087.LinesPlanes
import ErdosNotes.P1087.SamplingDefs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Four orthogonal circles and an axis in dimension nine

This file formalizes the dimension-nine specialization of the Lenz-type
construction in §2 of Daniel Seijo's 2026 note on the higher-dimensional
variant of Erdős problem 1087.
https://github.com/palmentropyc/erdos-1087/blob/main/PROOF.md

The first eight coordinates support four unit circles. The ninth is an
axis. Each point on the axis is equidistant from all the circle points.
Points on different circles are at distance √2. Thus four points with
six distinct distances must either lie on one circle or have at least
three positions on the axis. Counting ordered draws with replacement
gives the claimed bound with the parameter p4 from the weighted inequality.
-/

set_option autoImplicit false

namespace D9

noncomputable section

open Filter Topology

namespace Lenz

private abbrev E := EuclideanSpace ℝ (Fin 9)

/-- The first coordinate of the circle numbered i. -/
private def fstC (i : Fin 4) : Fin 9 := ⟨i.val, by omega⟩

/-- The second coordinate of the circle numbered i. -/
private def sndC (i : Fin 4) : Fin 9 := ⟨i.val + 4, by omega⟩

private theorem first_second (i j : Fin 4) : fstC i ≠ sndC j := by
  simp only [fstC, sndC, ne_eq, Fin.mk.injEq]
  omega

private theorem axis_first (i : Fin 4) : (8 : Fin 9) ≠ fstC i := by
  intro h
  have hh : 8 = i.val := congrArg Fin.val h
  omega

private theorem axis_second (i : Fin 4) : (8 : Fin 9) ≠ sndC i := by
  intro h
  have hh : 8 = i.val + 4 := congrArg Fin.val h
  omega

private def x (t : ℕ) : ℝ := ((t : ℝ) + 1)⁻¹

private def y (t : ℕ) : ℝ := √(1 - (x t)^2)

private theorem x_pos (t : ℕ) : 0 < x t := by unfold x; positivity

private theorem circle_eq (t : ℕ) : x t ^ 2 + y t ^ 2 = 1 := by
  have h : x t ≤ 1 := by
    unfold x
    exact inv_le_one_of_one_le₀ (by simp)
  have hy : 0 ≤ 1 - (x t)^2 := by nlinarith [x_pos t]
  rw [y, Real.sq_sqrt hy]
  ring

private def C (i : Fin 4) (t : ℕ) : E :=
  EuclideanSpace.single (fstC i) (x t) + EuclideanSpace.single (sndC i) (y t)

private def A (r : ℕ) : E := EuclideanSpace.single 8 ((r : ℝ) + 1)

private theorem x_eval (i : Fin 4) (t : ℕ) : C i t (fstC i) = x t := by
  simp [C, EuclideanSpace.single, first_second]

private theorem y_eval (i : Fin 4) (t : ℕ) : C i t (sndC i) = y t := by
  simp [C, EuclideanSpace.single, (first_second i i).symm]

private theorem axis_eval (i : Fin 4) (t : ℕ) : C i t 8 = 0 := by
  simp [C, EuclideanSpace.single, axis_first, axis_second]

private theorem inner_C (i : Fin 4) (t : ℕ) (v : E) :
    inner ℝ (C i t) v = x t * v (fstC i) + y t * v (sndC i) := by
  rw [C, inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp

private theorem circle_unit (i : Fin 4) (t : ℕ) : ‖C i t‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_C, x_eval, y_eval, ← sq, ← sq, circle_eq]

private theorem orthogonal {i j : Fin 4} (h : i ≠ j) (t u : ℕ) :
    inner ℝ (C i t) (C j u) = 0 := by
  have h₁ : fstC i ≠ fstC j := fun e => h (Fin.ext (congrArg (@Fin.val 9) e))
  have h₂ : sndC i ≠ sndC j := fun e =>
    h (Fin.ext (Nat.add_right_cancel (congrArg Fin.val e)))
  rw [inner_C]
  simp [C, EuclideanSpace.single, h₁, h₂,
    first_second, (first_second j i).symm]

private theorem circle_dist {i j : Fin 4} (h : i ≠ j) (t u : ℕ) :
    dist (C i t) (C j u) = √2 := by
  rw [← Real.sqrt_sq (dist_nonneg (x := C i t) (y := C j u)),
    dist_eq_norm, norm_sub_sq_real, circle_unit, circle_unit, orthogonal h]
  norm_num

private theorem axis_dist (r : ℕ) (i : Fin 4) (t : ℕ) :
    dist (A r) (C i t) = √(‖A r‖^2 + 1) := by
  have h : inner ℝ (A r) (C i t) = 0 := by
    rw [A, EuclideanSpace.inner_single_left, axis_eval, mul_zero]
  rw [← Real.sqrt_sq (dist_nonneg (x := A r) (y := C i t)),
    dist_eq_norm, norm_sub_sq_real, circle_unit, h, mul_zero, sub_zero]

private theorem dist_axis (i : Fin 4) (t r : ℕ) :
    dist (C i t) (A r) = √(‖A r‖^2 + 1) := by
  rw [dist_comm, axis_dist]

/-- The index set has l points on the axis and m points per circle. -/
private abbrev V (l m : ℕ) := Fin l ⊕ Fin 4 × Fin m

variable {l m : ℕ}

private def loc : V l m → E
  | .inl r => A r.val
  | .inr (i,t) => C i t.val

private theorem axis_ne (r : ℕ) (i : Fin 4) (t : ℕ) : A r ≠ C i t := by
  intro h
  have hh := congrArg (fun v : E => v 8) h
  simp only [axis_eval] at hh
  simp [A, EuclideanSpace.single] at hh
  linarith [Nat.cast_nonneg (α := ℝ) r]

private theorem loc_inj : Function.Injective (loc (l := l) (m := m)) := by
  rintro (r | ⟨i,t⟩) (s | ⟨j,u⟩) h
  · have hh := congrArg (fun v : E => v 8) h
    simp [loc, A, EuclideanSpace.single] at hh
    exact congrArg Sum.inl (Fin.ext hh)
  · exact False.elim (axis_ne _ _ _ h)
  · exact False.elim (axis_ne _ _ _ h.symm)
  · change C i t.val = C j u.val at h
    by_cases hij : i = j
    · subst j
      have hh := congrArg (fun v : E => v (fstC i)) h
      simp only [x_eval, x, inv_inj, add_left_inj, Nat.cast_inj] at hh
      rw [Fin.ext hh]
    · have hdist := circle_dist hij t.val u.val
      rw [h, dist_self] at hdist
      exact False.elim ((show (0 : ℝ) < √2 from by positivity).ne hdist)

private theorem same_circle {i j k v : Fin 4} {t u w z : ℕ}
    (h : rainbow (C i t) (C j u) (C k w) (C v z)) : i = j ∧ i = k ∧ i = v := by
  have hij : i = j := by
    by_contra h₁
    by_cases h₂ : i = k
    · subst k
      simp [rainbow, circle_dist h₁, circle_dist (Ne.symm h₁)] at h
    · simp [rainbow, circle_dist h₁, circle_dist h₂] at h
  subst j
  refine ⟨rfl, ?_, ?_⟩
  · by_contra h₁
    simp [rainbow, circle_dist h₁] at h
  · by_contra h₁
    simp [rainbow, circle_dist h₁] at h

/-- Axis and circle indicators. -/
private def ax : V l m → ℝ
  | .inl _ => 1
  | .inr _ => 0

private def cir : V l m → ℝ
  | .inl _ => 0
  | .inr _ => 1

private def onC (i : Fin 4) : V l m → ℝ
  | .inl _ => 0
  | .inr (j,_) => if j = i then 1 else 0

private theorem sum_ax : (∑ a : V l m, ax a) = (l : ℝ) := by
  simp [V, Fintype.sum_sum_type, ax]

private theorem sum_cir : (∑ a : V l m, cir a) = 4 * (m : ℝ) := by
  simp [V, Fintype.sum_sum_type, cir]

private theorem sum_onC (i : Fin 4) : (∑ a : V l m, onC i a) = (m : ℝ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [onC]

/-- The mutually exclusive index patterns which could have distinct distances. -/
private def pattern (a b c d : V l m) : ℝ :=
  ax a * ax b * ax c * ax d +
  cir a * ax b * ax c * ax d +
  ax a * cir b * ax c * ax d +
  ax a * ax b * cir c * ax d +
  ax a * ax b * ax c * cir d +
  ∑ i, onC i a * onC i b * onC i c * onC i d

private theorem pattern_nonneg (a b c d : V l m) : 0 ≤ pattern a b c d := by
  have ha (r : V l m) : 0 ≤ ax r := by cases r <;> simp [ax]
  have hc (r : V l m) : 0 ≤ cir r := by cases r <;> simp [cir]
  have hv (r : V l m) (i : Fin 4) : 0 ≤ onC i r := by
    cases r with
    | inl _ => simp [onC]
    | inr p => rcases p with ⟨j,t⟩; by_cases h : j = i <;> simp [onC, h]
  have h₁ := ha a
  have h₂ := ha b
  have h₃ := ha c
  have h₄ := ha d
  have k₁ := hc a
  have k₂ := hc b
  have k₃ := hc c
  have k₄ := hc d
  unfold pattern
  apply add_nonneg (by positivity)
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hv a i) (hv b i)) (hv c i)) (hv d i)

private theorem pattern_rainbow (a b c d : V l m)
    (h : rainbow (loc a) (loc b) (loc c) (loc d)) : pattern a b c d = 1 := by
  rcases a with a | ⟨i,t⟩ <;> rcases b with b | ⟨j,u⟩ <;>
    rcases c with c | ⟨k,w⟩ <;> rcases d with d | ⟨v,z⟩
  all_goals try solve
    | simp [pattern, ax, cir, onC]
    | simp [rainbow, loc, axis_dist, dist_axis] at h
  obtain ⟨rfl, rfl, rfl⟩ := same_circle h
  simp [pattern, ax, cir, onC, Finset.sum_ite_eq]

private theorem split_sum (f g h k : V l m → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a * g b * h c * k d)
    = (∑ a, f a) * (∑ b, g b) * (∑ c, h c) * (∑ d, k d) := by
  simp only [← Finset.sum_mul, ← Finset.mul_sum]

/-- The proportion of eligible index patterns with axis mass r and single-circle mass t. -/
def Q (r t : ℝ) : ℝ := r^4 + 16 * r^3 * t + 4 * t^4

private theorem sum_bound :
    (∑ a : V l m, ∑ b, ∑ c, ∑ d, pattern a b c d) = Q l m := by
  simp only [pattern, Fin.sum_univ_four, Finset.sum_add_distrib, split_sum,
    sum_ax, sum_cir, sum_onC]
  unfold Q
  ring

private theorem finite_bound :
    rho (loc (l := l) (m := m)) ≤ Q l m / (Fintype.card (V l m) : ℝ)^4 := by
  classical
  unfold rho quad
  rw [← sum_bound]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
  split
  · rename_i h
    exact (pattern_rainbow a b c d h).ge
  · exact pattern_nonneg a b c d

private theorem reindex {U W : Type} [Fintype U] [Fintype W]
    (e : U ≃ W) (X : W → E) : rho (X ∘ e) = rho X := by
  unfold rho quad
  rw [Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
    Fintype.sum_equiv e _ _ fun c => Fintype.sum_equiv e _ _ fun d => ?_
  rfl

/-- An equal allocation of m points per circle, with all remaining points on the axis. -/
theorem finite_lenz (n m : ℕ) (hn : 0 < n) (hm : 4 * m ≤ n) :
    ∃ X : Fin n → EuclideanSpace ℝ (Fin 9), Function.Injective X ∧
      rho X ≤ Q (1 - 4 * ((m : ℝ) / n)) ((m : ℝ) / n) := by
  have hc : Fintype.card (V (n - 4*m) m) = n := by
    simp [V, Fintype.card_sum, Fintype.card_prod, Nat.sub_add_cancel hm]
  let e : Fin n ≃ V (n - 4*m) m := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hc.symm)
  refine ⟨loc ∘ e, loc_inj.comp e.injective, ?_⟩
  rw [reindex]
  refine finite_bound.trans (le_of_eq ?_)
  rw [hc, Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold Q
  field_simp

private theorem opt : Q (1 - 4 * ((1-p4)/4)) ((1-p4)/4) = m4 := by
  have hs : (√192 : ℝ)^2 = 192 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) < 1 + √192 := by positivity
  have hh : (1-p4)^2 - 192*p4^2 = 0 := by
    unfold p4
    field_simp
    nlinarith only [hs]
  unfold Q m4
  linear_combination ((1 - p4)^2/64) * hh

end Lenz

open Lenz

/-- Four orthogonal circles and the line achieve m4 as an asymptotic upper bound. -/
theorem lenz (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ X : Fin n → EuclideanSpace ℝ (Fin 9),
      Function.Injective X ∧ rho X ≤ m4 + ε := by
  let c : ℝ := (1-p4)/4
  have hp : 0 < p4 := by unfold p4; positivity
  have hp1 : p4 ≤ 1 := by
    unfold p4
    rw [div_le_iff₀ (by positivity : 0 < (1:ℝ) + √192)]
    linarith [Real.sqrt_nonneg (192 : ℝ)]
  have hc : 0 ≤ c := by unfold c; linarith
  let t (n : ℕ) : ℝ := (⌊c * (n:ℝ)⌋₊ : ℝ) / n
  have hlim : Tendsto t atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr : Tendsto (fun n => 1 - 4*t n) atTop (𝓝 (1 - 4*c)) :=
     tendsto_const_nhds.sub (hlim.const_mul 4)
  have hQ : Tendsto (fun n => Q (1 - 4*t n) (t n)) atTop (𝓝 m4) := by
    rw [← Lenz.opt]
    exact ((hr.pow 4).add (((hr.pow 3).const_mul 16).mul hlim)).add ((hlim.pow 4).const_mul 4)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hQ.eventually_lt_const (show m4 < m4+ε by linarith))
  refine ⟨N+1, fun n hn => ?_⟩
  have hmn : 4 * ⌊c * (n:ℝ)⌋₊ ≤ n := by
    have hr : 4 * (⌊c * (n:ℝ)⌋₊ : ℝ) ≤ (n:ℝ) := by
      have hh := Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg n))
      dsimp [c] at hh
      nlinarith [mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) n)]
    exact_mod_cast hr
  obtain ⟨X,hX,hi⟩ := finite_lenz n _ (by omega) hmn
  exact ⟨X,hX,hi.trans (hN n (by omega)).le⟩

end
end D9
