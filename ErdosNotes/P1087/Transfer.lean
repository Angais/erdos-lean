import ErdosNotes.P1087.SamplingDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Defs

/-!
## Sampling four indices

The population average of a pattern supported on distinct entries bounds from
above its expected frequency in an independent sample. We evaluate the average
by interchanging an entry of the sample with a fresh uniform coordinate.
-/

namespace D9

open Finset
noncomputable section

/-- A tuple with six distinct pair distances has four distinct entries. -/
theorem rainbow_distinct {E : Type} [MetricSpace E] {a b c d : E}
    (h : rainbow a b c d) : distinct4 a b c d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> subst_vars <;>
    simp [rainbow, dist_comm] at h

private def swapCoord {n m : ℕ} (i : Fin m) :
    Equiv.Perm ((Fin m → Fin n) × Fin n) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by rintro ⟨x, a⟩; simp
  right_inv := by rintro ⟨x, a⟩; simp

/-- Swap coordinate `i` of `x` with a separate variable. -/
private theorem pull {n m : ℕ} (i : Fin m) (r : ℕ) (f : (Fin m → Fin n) → ℝ) :
    (∑ x, f x) * (n : ℝ) ^ (r+1) =
      ∑ a, (∑ x, f (Function.update x i a)) * (n : ℝ) ^ r := by
  have he := Equiv.sum_comp (swapCoord (n := n) i) (fun p => f p.1)
  simp only [Fintype.sum_prod_type, swapCoord, Equiv.coe_fn_mk,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  rw [← sum_mul, sum_comm, he, ← mul_sum]
  ring

private theorem pull_four {n m : ℕ} {i j k l : Fin m} (h : distinct4 i j k l)
    (g : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ x : Fin m → Fin n, g (x i) (x j) (x k) (x l)) * (n : ℝ)^4 =
    (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) * (n : ℝ)^m := by
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := h
  conv_lhs =>
    rw [pull i 3]
    arg 2; ext a
    rw [pull j 2]
    arg 2; ext b
    rw [pull k 1]
    arg 2; ext c
    rw [pull l 0]
  simp only [Function.update_self, Function.update_of_ne hij.symm,
    Function.update_of_ne hik.symm, Function.update_of_ne hil.symm,
    Function.update_of_ne hjk.symm, Function.update_of_ne hjl.symm,
    Function.update_of_ne hkl.symm, pow_zero, mul_one, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_sum]
  ring

private theorem sum_comm_four {α β : Type} [Fintype α] [Fintype β]
    (f : α → β → β → β → β → ℝ) :
    (∑ x, ∑ i, ∑ j, ∑ k, ∑ l, f x i j k l) =
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ x, f x i j k l) := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_comm

/-- Pulling a pattern back to independent samples does not increase its mean
frequency when the pattern vanishes on tuples with repeated coordinates. -/
theorem transfer {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (F : Fin n → Fin n → Fin n → Fin n → Prop)
    (hF : ∀ a b c d, F a b c d → distinct4 a b c d) :
    (∑ x : Fin m → Fin n, quad (fun i j k l => F (x i) (x j) (x k) (x l))) /
      (n:ℝ)^m ≤ quad F := by
  classical
  let g (a b c d : Fin n) := if F a b c d then (1:ℝ) else 0
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hquad : 0 ≤ quad F := by
    refine div_nonneg ?_ (pow_nonneg (Nat.cast_nonneg _) _)
    exact sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ =>
      sum_nonneg fun d _ => by split <;> simp
  have hpoint (i j k l : Fin m) :
      (∑ x : Fin m → Fin n, g (x i) (x j) (x k) (x l)) ≤ quad F * (n:ℝ)^m := by
    by_cases h : distinct4 i j k l
    · have hp := pull_four h g
      apply le_of_eq
      unfold quad
      rw [Fintype.card_fin, div_mul_eq_mul_div]
      exact (eq_div_iff (pow_pos hn' 4).ne').mpr hp
    · have hz (x : Fin m → Fin n) : ¬ F (x i) (x j) (x k) (x l) := by
        intro hx
        obtain ⟨a,b,c,d,e,f⟩ := hF _ _ _ _ hx
        exact h ⟨mt (congrArg x) a, mt (congrArg x) b, mt (congrArg x) c,
          mt (congrArg x) d, mt (congrArg x) e, mt (congrArg x) f⟩
      simp only [g, hz, ite_false, sum_const_zero]
      exact mul_nonneg hquad (pow_pos hn' _).le
  apply (div_le_iff₀ (pow_pos hn' _)).mpr
  change (∑ x : Fin m → Fin n,
    (∑ i, ∑ j, ∑ k, ∑ l, g (x i) (x j) (x k) (x l)) /
      (Fintype.card (Fin m):ℝ)^4) ≤ _
  rw [Fintype.card_fin]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm_four (fun (x : Fin m → Fin n) (i j k l : Fin m) => g (x i) (x j) (x k) (x l)), ← div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos hm' _)).mpr
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, ∑ _k : Fin m, ∑ _l : Fin m,
          quad F * (n:ℝ)^m :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
        sum_le_sum fun l _ => hpoint i j k l
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Union bound on the six possible index collisions. -/
theorem collision_bound (m : ℕ) (hm : 0 < m) :
    quad (fun i j k l : Fin m => ¬ distinct4 i j k l) ≤ 6/(m:ℝ) := by
  classical
  let f (i j : Fin m) := if i = j then (1:ℝ) else 0
  have he (i j : Fin m) : 0 ≤ f i j := by unfold f; split <;> simp
  have hpoint (i j k l : Fin m) :
      (@ite ℝ (¬ distinct4 i j k l) (Classical.propDecidable _) 1 0) ≤
      f i j + f i k + f i l + f j k + f j l + f k l := by
    have h1 := he i j
    have h2 := he i k
    have h3 := he i l
    have h4 := he j k
    have h5 := he j l
    have h6 := he k l
    split
    · rename_i h
      by_cases a : i = j
      · have : f i j = 1 := ite_eq_left a
        linarith
      by_cases b : i = k
      · have : f i k = 1 := ite_eq_left b
        linarith
      by_cases c : i = l
      · have : f i l = 1 := ite_eq_left c
        linarith
      by_cases d : j = k
      · have : f j k = 1 := ite_eq_left d
        linarith
      by_cases e : j = l
      · have : f j l = 1 := ite_eq_left e
        linarith
      have : f k l = 1 := ite_eq_left (by by_contra hn; exact h ⟨a,b,c,d,e,hn⟩)
      linarith
    · linarith
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  unfold quad
  rw [Fintype.card_fin]
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, (f i j + f i k + f i l + f j k + f j l + f k l) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
        sum_le_sum fun l _ => hpoint i j k l
    _ = 6 * (m:ℝ)^3 := by
      simp only [sum_add_distrib, f, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_sum, Fintype.sum_ite_eq]
      ring
    _ = 6 / (m:ℝ) * (m:ℝ)^4 := by
      rw [show (m:ℝ)^4 = m * (m:ℝ)^3 by ring, ← mul_assoc, div_mul_cancel₀ _ hp.ne']

end
end D9
