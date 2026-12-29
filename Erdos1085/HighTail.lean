import Mathlib

/-!
# Averaging over the incidence thresholds

Write N = L − 2. On the integers 0 ≤ k < N use weights obtained by
differencing the tail (N − k) / (N + k). At threshold s = ⌊(L+k+2)/2⌋
a position of degree a incurs cost at most L − a on average. A row
with u active singletons is exceptional with weight at most 2u/(L−1).
All calculations use exact rational numbers.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High

private def tail (N k : ℕ) : ℚ := ((N : ℚ) - k) / (N + k)
private def weight (N k : ℕ) : ℚ := tail N k - tail N (k+1)

private lemma tail_zero {N : ℕ} (hN : 0 < N) : tail N 0 = 1 := by
  simp [tail, hN.ne']

private lemma weight_nonneg {N : ℕ} (hN : 0 < N) (k : ℕ) : 0 ≤ weight N k := by
  apply sub_nonneg.mpr
  unfold tail
  have hn : (0 : ℚ) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

private lemma weight_total {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N, weight N k = 1 := by
  unfold weight
  rw [Finset.sum_range_sub', tail_zero hN]
  simp [tail]

private lemma weight_suffix {N d : ℕ} (hN : 0 < N) (hd : d ≤ N) :
    (∑ k ∈ Finset.range N, if d ≤ k then weight N k else 0) = tail N d := by
  have hp : (Finset.range N).filter (fun k => k < d) = Finset.range d := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have he : (∑ k ∈ Finset.range N, if k < d then weight N k else 0) = 1 - tail N d := by
    rw [← Finset.sum_filter, hp]
    unfold weight
    rw [Finset.sum_range_sub', tail_zero hN]
  have hs : (∑ k ∈ Finset.range N, if d ≤ k then weight N k else 0) +
      (∑ k ∈ Finset.range N, if k < d then weight N k else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← weight_total hN]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : d ≤ k
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  linarith only [hs, he]

/-- At the first threshold admitting a position, the remaining tail is
exactly (L−a)/(a−2), unless the position was admitted at the start. -/
private lemma position_average {L a : ℕ} (hL : 3 ≤ L) (ha : a ≤ L) :
    (∑ k ∈ Finset.range (L-2), weight (L-2) k *
      ((if a ≤ (L+k+2)/2 then a-2 else 0 : ℕ) : ℚ)) ≤ ((L-a : ℕ) : ℚ) := by
  let N := L-2
  let d := 2*a-(L+2)
  have hN : 0 < N := by unfold N; omega
  have hd : d ≤ N := by unfold d N; omega
  calc
    _ = ∑ k ∈ Finset.range N, (if d ≤ k then weight N k else 0) * ((a-2 : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have he : a ≤ (L+k+2)/2 ↔ d ≤ k := by unfold d; omega
      simp only [he]
      by_cases h : d ≤ k <;> simp [h, N]
    _ = tail N d * ((a-2 : ℕ) : ℚ) := by
      rw [← Finset.sum_mul, weight_suffix hN hd]
    _ ≤ _ := by
      by_cases h : d = 0
      · rw [h, tail_zero hN, one_mul]
        have hle : a-2 ≤ L-a := by unfold d at h; omega
        exact_mod_cast hle
      · have hs : N+d = 2*(a-2) := by unfold d N at *; omega
        have ht : N-d = 2*(L-a) := by unfold d N at *; omega
        have hpos : 0 < a-2 := by omega
        unfold tail
        rw [← Nat.cast_sub hd, ← Nat.cast_add, ht, hs, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_ofNat, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact le_of_eq (by ring)

/-- A discarded row has k < u. The weight of this prefix is bounded by
2u/(L−1), including u = 0 and u beyond the final threshold. -/
private lemma discard_average {L : ℕ} (hL : 3 ≤ L) (u : ℕ) :
    (∑ k ∈ Finset.range (L-2), weight (L-2) k *
      ((if 2*((L+k+2)/2) < L+u+1 then 1 else 0 : ℕ) : ℚ)) ≤
        2 / ((L-1 : ℕ) : ℚ) * u := by
  let N := L-2
  have hN : 0 < N := by unfold N; omega
  calc
    _ ≤ ∑ k ∈ Finset.range N, if k < u then weight N k else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hw := weight_nonneg hN k
      change weight N k * _ ≤ _
      split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero, mul_zero, mul_one] <;>
        first | exact hw | exact le_rfl | omega
    _ ≤ ∑ k ∈ Finset.range u, weight N k := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => weight_nonneg hN k)
      exact fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    _ = 1 - tail N u := by
      unfold weight
      rw [Finset.sum_range_sub', tail_zero hN]
    _ ≤ _ := by
      by_cases hz : u = 0
      · simp [hz, tail_zero hN]
      · have hu : 1 ≤ (u : ℚ) := by exact_mod_cast (show 1 ≤ u by omega)
        have hn : 0 < (N : ℚ) := by exact_mod_cast hN
        rw [show L-1 = N+1 by unfold N; omega, Nat.cast_add, Nat.cast_one]
        unfold tail
        field_simp
        nlinarith only [hu]

/-- Combine the estimates for each incidence threshold in a single inequality. -/
theorem high_tail {ι κ : Type*} (B : Finset ι) (T : Finset κ)
    (A : ι → ℕ) (u : κ → ℕ) {L p q r : ℕ}
    (hL : 3 ≤ L) (hA : ∀ i ∈ B, A i ≤ L)
    (hu : ∑ v ∈ T, u v ≤ (L-1)*p)
    (hs : ∀ s : ℕ, L+1 ≤ 2*s → s < L →
      p+q ≤ 2*r + (∑ i ∈ B, if A i ≤ s then A i - 2 else 0) +
        #{v ∈ T | 2*s < L+u v + 1}) :
    p+q ≤ 2*r + (∑ i ∈ B, (L-A i)) + 2*p := by
  let N := L-2
  have hN : 0 < N := by unfold N; omega
  let X (k : ℕ) (i : ι) : ℕ := if A i ≤ (L+k+2)/2 then A i - 2 else 0
  let Y (k : ℕ) (v : κ) : ℕ := if 2*((L+k+2)/2) < L+u v+1 then 1 else 0
  have hb : (∑ k ∈ Finset.range N, weight N k * ∑ i ∈ B, (X k i : ℚ)) ≤
      ((∑ i ∈ B, (L-A i) : ℕ) : ℚ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Nat.cast_sum]
    exact Finset.sum_le_sum fun i hi => position_average hL (hA i hi)
  have ht : (∑ k ∈ Finset.range N, weight N k * ∑ v ∈ T, (Y k v : ℚ)) ≤
      ((2*p : ℕ) : ℚ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ v ∈ T, 2 / ((L-1 : ℕ) : ℚ) * (u v : ℚ) :=
        Finset.sum_le_sum fun v _ => discard_average hL (u v)
      _ ≤ 2 / ((L-1 : ℕ) : ℚ) * (((L-1)*p : ℕ) : ℚ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by positivity)
      _ = _ := by
        have hpos : 0 < L-1 := by omega
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
  have hw : (∑ k ∈ Finset.range N, weight N k * ((p+q : ℕ) : ℚ)) ≤
      ∑ k ∈ Finset.range N, weight N k * (((2*r : ℕ) : ℚ) +
        (∑ i ∈ B, (X k i : ℚ)) + ∑ v ∈ T, (Y k v : ℚ)) := by
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hN k)
    have hk' : k < L-2 := Finset.mem_range.mp hk
    have hh := hs ((L+k+2)/2) (by omega) (by omega)
    rw [Finset.card_filter] at hh
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.mpr hh
  simp_rw [mul_add] at hw
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, weight_total hN,
    one_mul, ← Finset.sum_mul, weight_total hN, one_mul] at hw
  have hh := hw.trans (add_le_add (add_le_add le_rfl hb) ht)
  rw [← Nat.cast_add, ← Nat.cast_add] at hh
  exact Nat.cast_le.mp hh

end Erdos1085.High
