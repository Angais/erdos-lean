import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# A box with three choices in each coordinate

This is the density-extraction step for the nine-dimensional application of
the repeated-distance problem. It is valid in arbitrary product dimension.
The proof keeps the rows meeting at least half the average density and
selects three fresh columns by ordinary averaging. Thus each decrease in
dimension costs a factor no worse than passing from δ to (δ / 4) ^ 4.
-/

set_option autoImplicit false

namespace D9

open Finset

/-- Among rows of density at least 2r, one unused column retains at
least an r fraction, provided at most r n columns have been used. -/
private theorem pick_column {α : Type} {n : ℕ} (R : Finset α)
    (B : α → Finset (Fin n)) (K : Finset (Fin n)) (r : ℝ)
    (hR : 0 < (R.card : ℝ)) (hr : 0 < r) (hn : 0 < n)
    (hk : (K.card : ℝ) ≤ r * n)
    (hB : ∀ x ∈ R, 2 * r * n ≤ ((B x).card : ℝ)) :
    ∃ b : Fin n, b ∉ K ∧ ∃ R' : Finset α, R' ⊆ R ∧
      r * R.card ≤ (R'.card : ℝ) ∧ ∀ x ∈ R', b ∈ B x := by
  let T (b : Fin n) := R.filter (fun x => b ∈ B x \ K)
  have hc : ∀ x ∈ R, r * n ≤ ((B x \ K).card : ℝ) := by
    intro x hx
    have h : ((B x).card : ℝ) ≤ ((B x \ K).card : ℝ) + (K.card : ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := B x) (t := K))
    linarith [hB x hx]
  have hs : (∑ _b : Fin n, r * (R.card : ℝ)) ≤ ∑ b : Fin n, ((T b).card : ℝ) := by
    calc
      _ = ∑ _x ∈ R, r * (n : ℝ) := by
        simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
        ring
      _ ≤ ∑ x ∈ R, ((B x \ K).card : ℝ) := sum_le_sum hc
      _ = ∑ x ∈ R, ∑ b : Fin n, if b ∈ B x \ K then (1 : ℝ) else 0 := by
        simp only [sum_boole, filter_mem_eq_inter, univ_inter]
      _ = _ := by rw [sum_comm]; simp only [T, sum_boole]
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le hu hs
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_pos hr hR).trans_le hb))
  exact ⟨b, (mem_sdiff.mp (mem_filter.mp hx).2).2, T b, filter_subset _ _, hb,
    fun _ hy => (mem_sdiff.mp (mem_filter.mp hy).2).1⟩

/-- Count a set of tuples by its fibers over the tail. -/
private theorem sum_fibers {m n : ℕ} (S : Finset (Fin (m + 1) → Fin n)) :
    (∑ x : Fin m → Fin n, ((univ.filter (fun b : Fin n =>
        (Fin.cons b x : Fin (m + 1) → Fin n) ∈ S)).card : ℝ)) = S.card := by
  let e := Fin.consEquiv (n := m) (fun _ => Fin n)
  calc
    _ = ∑ x : Fin m → Fin n, ∑ b : Fin n, if e (b, x) ∈ S then (1 : ℝ) else 0 := by
      refine sum_congr rfl ?_
      intro x _
      exact (sum_boole (R := ℝ) (fun b => e (b,x) ∈ S) univ).symm
    _ = ∑ p, if e p ∈ S then (1 : ℝ) else 0 :=
      (Fintype.sum_prod_type_right (fun p : Fin n × (Fin m → Fin n) =>
        if e p ∈ S then (1 : ℝ) else 0)).symm
    _ = ∑ x, if x ∈ S then (1 : ℝ) else 0 :=
      Fintype.sum_equiv e (fun p => if e p ∈ S then (1 : ℝ) else 0)
        (fun x => if x ∈ S then (1 : ℝ) else 0) (fun _ => rfl)
    _ = _ := by simp only [sum_boole, filter_mem_eq_inter, univ_inter]

/-- At fixed positive density, a set of length-m words over a sufficiently
large alphabet contains a Cartesian product of triples. The three symbols
are distinct within each coordinate. -/
theorem dense_box (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset (Fin m → Fin n),
      δ * (n : ℝ) ^ m ≤ (S.card : ℝ) →
      ∃ A : Fin m → Fin 3 → Fin n, (∀ i, Function.Injective (A i)) ∧
        ∀ f : Fin m → Fin 3, (fun i => A i (f i)) ∈ S := by
  induction m generalizing δ with
  | zero =>
    refine ⟨1, ?_⟩
    intro n _ S h
    rw [pow_zero, mul_one] at h
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.cast_pos.mp (hδ.trans_le h))
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro f
    convert hx using 1
  | succ m ih =>
    let r := δ / 4
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨N, hN⟩ := ih (r ^ 4) (by positivity)
    obtain ⟨L, hL⟩ := exists_nat_gt (2 / r)
    refine ⟨max N (L + 1), ?_⟩
    intro n hn S hS
    have npos : 0 < n := by omega
    have np : 0 < (n : ℝ) := by exact_mod_cast npos
    have hbig : 2 ≤ r * (n : ℝ) := by
      rw [mul_comm, ← div_le_iff₀ hr]
      exact hL.le.trans (by exact_mod_cast (show L ≤ n by omega))
    let B (x : Fin m → Fin n) := univ.filter (fun b : Fin n =>
      (Fin.cons b x : Fin (m + 1) → Fin n) ∈ S)
    let R := univ.filter (fun x => 2 * r * n ≤ ((B x).card : ℝ))
    have hR : r * (n : ℝ)^m ≤ (R.card : ℝ) := by
      have hub : (S.card : ℝ) ≤ (R.card : ℝ) * n + (n : ℝ)^m * (2 * r * n) := by
        calc
          _ = ∑ x, ((B x).card : ℝ) := (sum_fibers S).symm
          _ ≤ ∑ x, ((if x ∈ R then (1 : ℝ) else 0) * n + 2 * r * n) := by
            refine sum_le_sum ?_
            intro x _
            split
            · have hx : (B x).card ≤ n := by simpa using card_le_univ (B x)
              have hx' : ((B x).card : ℝ) ≤ n := by exact_mod_cast hx
              linarith
            · rename_i hnot
              have hx : ((B x).card : ℝ) < 2 * r * n :=
                lt_of_not_ge (fun hh => hnot (mem_filter.mpr ⟨mem_univ _, hh⟩))
              linarith
          _ = _ := by
            rw [sum_add_distrib, ← sum_mul, sum_boole, filter_mem_eq_inter,
              univ_inter, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      apply le_of_mul_le_mul_right _ np
      have hp : 0 ≤ r * (n : ℝ)^m * n := by positivity
      have hd : δ = 4 * r := by unfold r; ring
      rw [hd, pow_succ] at hS
      linarith
    have hR0 : 0 < (R.card : ℝ) := (by positivity : 0 < r * (n : ℝ)^m).trans_le hR
    have heavy : ∀ x ∈ R, 2 * r * n ≤ ((B x).card : ℝ) := fun _ h => (mem_filter.mp h).2
    obtain ⟨a, _, U, hU, dU, ha⟩ :=
      pick_column R B ∅ r hR0 hr npos (by simp; positivity) heavy
    have hu : 0 < (U.card : ℝ) := (mul_pos hr hR0).trans_le dU
    obtain ⟨b, hb', V, hV, dV, hb⟩ :=
      pick_column U B {a} r hu hr npos (by simp; linarith) (fun x hx => heavy x (hU hx))
    have hv : 0 < (V.card : ℝ) := (mul_pos hr hu).trans_le dV
    obtain ⟨c, hc', W, hW, dW, hc⟩ :=
      pick_column V B {a,b} r hv hr npos
        (le_trans (by exact_mod_cast (card_le_two (a := a) (b := b))) hbig)
        (fun x hx => heavy x (hU (hV hx)))
    have hw : r ^ 4 * (n : ℝ)^m ≤ (W.card : ℝ) := by
      rw [show r ^ 4 * (n : ℝ)^m = r * (r * (r * (r * (n : ℝ)^m))) by ring]
      exact le_trans (mul_le_mul_of_nonneg_left
        (le_trans (mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left hR hr.le) dU) hr.le) dV) hr.le) dW
    obtain ⟨A, hA, hf⟩ := hN n (by omega) W hw
    let T : Fin 3 → Fin n := ![a,b,c]
    simp only [mem_insert, mem_singleton, not_or] at hb' hc'
    have hT : Function.Injective T := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [T, hb', Ne.symm hb', hc'.1,
        Ne.symm hc'.1, hc'.2, Ne.symm hc'.2]
    refine ⟨Fin.cons T A, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hT
      | succ i => simpa only [Fin.cons_succ] using hA i
    · intro f
      let x : Fin m → Fin n := fun i => A i (f i.succ)
      have hx : x ∈ W := hf (fun i => f i.succ)
      have ht : ∀ j, T j ∈ B x := by
        intro j
        fin_cases j
        · exact ha x (hV (hW hx))
        · exact hb x (hW hx)
        · exact hc x hx
      have hmem : (Fin.cons (T (f 0)) x : Fin (m+1) → Fin n) ∈ S :=
        (mem_filter.mp (ht (f 0))).2
      convert hmem using 1
      ext i
      cases i using Fin.cases <;> simp [x]

end D9
