import ErdosNotes.P864Coverage
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Disjoint families with one common repeated sum

Choose `k = p − 1` and `n = ⌊√(k / (4096² d))⌋`. A simultaneous fold
saves at least `16 n k` on the endpoint. Its total deletion cost controls
both the covered portion of the interval and the number of large sets.
-/

set_option autoImplicit false

namespace Erdos864.Folding

open Filter Finset

private lemma scale_bounds {q k u : ℕ} (hq : 1 ≤ q) (hu : 32 ≤ u) (hk : u ^ 2 * q ≤ k) :
    let n := (k / q).sqrt
    u ≤ n ∧ n ^ 2 * q ≤ k ∧ 8 * k ≤ (3 * n) ^ 2 * q := by
  let n := (k / q).sqrt
  have hn : u ≤ n := Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le hq).2 hk)
  have hlo : n ^ 2 * q ≤ k := (Nat.le_div_iff_mul_le hq).1 (Nat.le_sqrt'.1 le_rfl)
  have hhi : k < (n + 1) ^ 2 * q :=
    (Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_succ_sqrt' _)
  have hratio : 8 * (n + 1) ^ 2 ≤ (3 * n) ^ 2 := by
    have hh := hu.trans hn
    nlinarith only [hh, Nat.mul_le_mul_right n hh]
  refine ⟨hn, hlo, ?_⟩
  calc
    8 * k ≤ 8 * ((n + 1) ^ 2 * q) := Nat.mul_le_mul_left _ hhi.le
    _ = 8 * (n + 1) ^ 2 * q := by ring
    _ ≤ (3 * n) ^ 2 * q := Nat.mul_le_mul_right _ hratio

private lemma deletion_budget {k n d : ℕ} (hlo : n ^ 2 * (4096 ^ 2 * d) ≤ k) :
    d * (128 * n) ^ 4 ≤ 16 * n * k * n := by
  calc
    d * (128 * n) ^ 4 = 16 * n * (n ^ 2 * (4096 ^ 2 * d)) * n := by ring
    _ ≤ 16 * n * k * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)

/-- Markov's inequality for the deletion costs. -/
private lemma large_count {n d p : ℕ} {c : ℕ → ℕ} (hn : 0 < n) (hd : 4 * d ≤ n)
    (hc : d * (∑ i ∈ range p, c i) ≤ (4 * d + n) * p) :
    p * d ≤ ((range p).filter fun i => c i ≤ n).card * d + 2 * p := by
  let J := (range p).filter fun i => c i ≤ n
  have h : p * n ≤ J.card * n + ∑ i ∈ range p, c i := by
    calc
      p * n = ∑ _i ∈ range p, n := by simp
      _ ≤ ∑ i ∈ range p, ((if c i ≤ n then n else 0) + c i) := by
        apply sum_le_sum
        intro i _
        split <;> omega
      _ = J.card * n + ∑ i ∈ range p, c i := by
        rw [sum_add_distrib, ← sum_filter]
        simp [J]
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  calc
    p * d * n = d * (p * n) := by ring
    _ ≤ d * (J.card * n + ∑ i ∈ range p, c i) := Nat.mul_le_mul_left _ h
    _ ≤ d * (J.card * n) + (2 * n) * p := by
      rw [mul_add]
      exact Nat.add_le_add_left (hc.trans (Nat.mul_le_mul_right _ (by omega))) _
    _ = (J.card * d + 2 * p) * n := by ring

/-- Summing the cardinalities counts each covered integer once. -/
private lemma total_size {p k n d : ℕ} {A : ℕ → Finset ℕ} {c : ℕ → ℕ}
    (hd : 3 ≤ d) (hn : 4 * d ≤ n)
    (hc : d * (∑ i ∈ range p, c i) ≤ (4 * d + n) * p)
    (hdisj : (range p : Set ℕ).PairwiseDisjoint A)
    (heq : ∀ i ∈ range p, (A i).card + 2 * c i = 2 * k) :
    2 * p * k ≤ ((range p).biUnion A).card + 2 * n * p := by
  have hcost : ∑ i ∈ range p, c i ≤ n * p := by
    apply Nat.le_of_mul_le_mul_left (c := d) _ (by omega)
    rw [← mul_assoc]
    apply hc.trans
    refine Nat.mul_le_mul_right _ ?_
    have := Nat.mul_le_mul_right n hd
    omega
  have hsum : (∑ i ∈ range p, ((A i).card + 2 * c i)) = ∑ _i ∈ range p, 2 * k :=
    sum_congr rfl heq
  rw [sum_add_distrib, ← mul_sum, ← card_biUnion hdisj] at hsum
  rw [sum_const_nat (m := 2 * k) (fun _ _ => rfl), card_range] at hsum
  rw [show 2 * p * k = p * (2 * k) by ring, ← hsum, mul_assoc 2 n p]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _

/-- The savings from the fold more than pay for the deleted marks. -/
private lemma gains {s k n N : ℝ}
    (hs : 0 < s) (hn : 32 ≤ n) (hbig : 32 * n ≤ k)
    (hratio : 8 * k ≤ (3 * s * n) ^ 2)
    (hN : N + 16 * n * k ≤ 3 * ((k + 1) * k)) :
    √N ≤ 7 * k / 4 ∧
    2 / √3 * √N + 2 / s * √(√N) ≤ 2 * (k - n) ∧
    2 / 3 * N + 2 / s * (√N * √(√N)) + 2 * n * (k + 1) ≤ 2 * (k + 1) * k := by
  have hn0 : 0 ≤ n := by linarith only [hn]
  have hk0 : 0 ≤ k := by linarith only [hn0, hbig]
  have h3 : 0 < √3 := by positivity
  have hcost : N ≤ 3 * k ^ 2 - 15 * n * k := by
    nlinarith only [hN, mul_nonneg (show 0 ≤ n - 3 by linarith only [hn]) hk0]
  have hsqrt : √N ≤ (k - 5 / 2 * n) * √3 := by
    refine (Real.sqrt_le_left (mul_nonneg ?_ h3.le)).2 ?_
    · linarith only [hn0, hbig]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith only [hcost, sq_nonneg n]
  have hmain : 2 / √3 * √N ≤ 2 * k - 5 * n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h3]
    nlinarith only [hsqrt]
  have hroot : √N ≤ 7 * k / 4 := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [hcost, sq_nonneg k, mul_nonneg hn0 hk0]
  have hfourth : √(√N) ≤ 3 * s * n / 2 := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [hroot, hratio, hk0]
  have hgain : 2 / s * √(√N) ≤ 3 * n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    nlinarith only [hfourth]
  refine ⟨hroot, by linarith only [hmain, hgain], ?_⟩
  have hprod := mul_le_mul hgain hroot (Real.sqrt_nonneg N) (by positivity)
  have hk1 : 1 ≤ k := by linarith only [hn, hbig]
  nlinarith only [hprod, hN, mul_le_mul_of_nonneg_left hk1 hn0, mul_nonneg hn0 hk0]

private lemma family_size {N p d z : ℕ} (hd : 3 ≤ d) (hN : N ≤ 3 * p ^ 2)
    (hz : p * d ≤ z * d + 2 * p) :
    (1 - 2 / (d : ℝ)) * √((N : ℝ) / 3) ≤ (z : ℝ) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < d := by linarith only [hd']
  have hfactor : (0 : ℝ) ≤ 1 - 2 / d :=
    sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith only [hd']))
  have hroot : √((N : ℝ) / 3) ≤ p := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    have : (N : ℝ) ≤ 3 * (p : ℝ) ^ 2 := by exact_mod_cast hN
    linarith only [this]
  refine (mul_le_mul_of_nonneg_left hroot hfactor).trans ?_
  have hz' : (p : ℝ) * d ≤ (z : ℝ) * d + 2 * p := by exact_mod_cast hz
  rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_iff_le_add, ← sub_le_iff_le_add',
      le_div_iff₀ hpos]
  nlinarith only [hz']

private lemma cost_cap {k n c : ℕ} (hbig : 8192 * n ≤ k) (hc : c ^ 2 ≤ 128 * n * k) :
    8 * c ≤ k := by
  by_contra! h
  have hh : k ^ 2 < (8 * c) ^ 2 := Nat.pow_lt_pow_left h (by decide)
  nlinarith only [hh, hc, Nat.mul_le_mul_right k hbig]

/-- Even the largest deletion cost is of order at most N^(3/8). -/
private lemma uniform_loss {d n k c N : ℕ} (hd : 3 ≤ d)
    (hlo : n ^ 2 * (4096 ^ 2 * d) ≤ k) (hN : 2 * k ^ 2 ≤ N)
    (hc : c ^ 2 ≤ 128 * n * k) :
    8 * (c : ℝ) ≤ √(√(N : ℝ) * √(√(N : ℝ))) := by
  have hscale : (6144 * n) ^ 2 ≤ k := by
    calc
      _ = n ^ 2 * 6144 ^ 2 := by ring
      _ ≤ n ^ 2 * (4096 ^ 2 * d) :=
        Nat.mul_le_mul_left _ ((show 6144 ^ 2 ≤ 4096 ^ 2 * 3 by decide).trans
          (Nat.mul_le_mul_left _ hd))
      _ ≤ k := hlo
  have hroot : 4 * (k : ℝ) / 3 ≤ √(N : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    have hh : 2 * (k : ℝ) ^ 2 ≤ N := by exact_mod_cast hN
    nlinarith only [hh, sq_nonneg (k : ℝ)]
  have hfourth : 6144 * (n : ℝ) ≤ √(√(N : ℝ)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    have hh : (6144 * (n : ℝ)) ^ 2 ≤ k := by exact_mod_cast hscale
    linarith only [hroot, hh, Nat.cast_nonneg (α := ℝ) k]
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  have hc' : (c : ℝ) ^ 2 ≤ 128 * (n : ℝ) * k := by exact_mod_cast hc
  refine le_trans ?_ (mul_le_mul hroot hfourth (by positivity) (by positivity))
  nlinarith only [hc']

/-- At arbitrarily large endpoints, a family of disjoint sets covers more
than two thirds of the interval. All members have the same unique repeated
sum. A proportion tending to one as `d` grows has a fourth-root gain. -/
theorem frequently_gain {d : ℕ} (hd : 3 ≤ d) :
    ∃ᶠ N : ℕ in atTop, ∃ (p : ℕ) (A : ℕ → Finset ℕ) (J : Finset ℕ), p.Prime ∧
      √((N : ℝ) / 3) + √(√(N : ℝ)) / (4096 * √(d : ℝ)) ≤ p ∧
      (range p : Set ℕ).PairwiseDisjoint A ∧
      (∀ i ∈ range p, A i ⊆ Icc 1 N ∧ √(N : ℝ) ≤ (A i).card ∧
        2 / √3 * √(N : ℝ) - √(√(N : ℝ) * √(√(N : ℝ))) / 4 ≤ (A i).card ∧
        HasAtMostOneRepeatedSum (A i) ∧
        2 * (sumRepresentations (A i) (N + 1)).card = (A i).card ∧
        ∀ x, 1 < (sumRepresentations (A i) x).card ↔ x = N + 1) ∧
      2 / 3 * (N : ℝ) + √(N : ℝ) * √(√(N : ℝ)) / (2048 * √(d : ℝ)) ≤
        ((range p).biUnion A).card ∧
      J ⊆ range p ∧ p * d ≤ J.card * d + 2 * p ∧
      (1 - 2 / (d : ℝ)) * √((N : ℝ) / 3) ≤ J.card ∧
      ∀ i ∈ J,
        2 / √3 * √(N : ℝ) + √(√(N : ℝ)) / (2048 * √(d : ℝ)) ≤ (A i).card := by
  let q := 4096 ^ 2 * d
  let u := max 32 (4 * d)
  let s := 4096 * √(d : ℝ)
  have hd1 : 1 ≤ d := by omega
  have hq : 8192 ≤ q :=
    (show 8192 ≤ 4096 ^ 2 by decide).trans (Nat.le_mul_of_pos_right _ hd1)
  have hs : 0 < s := by unfold s; positivity
  have he : s ^ 2 = (q : ℝ) := by
    unfold s q
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hdiv (x : ℝ) : x / (2048 * √(d : ℝ)) = 2 / s * x := by unfold s; ring
  rw [frequently_atTop]
  intro X
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (max X (u ^ 2 * q) + 1)
  let k := p - 1
  let n := (k / q).sqrt
  let t := 16 * n * k
  have heq : p = k + 1 := by omega
  obtain ⟨hnu, hlo, hratio⟩ := scale_bounds (q := q) (u := u) (k := k)
    (by omega) (by omega) (by omega)
  have hn : 32 ≤ n := (le_max_left _ _).trans hnu
  have hnd : 4 * d ≤ n := (le_max_right _ _).trans hnu
  have hk : 4096 * n ^ 2 ≤ k := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show 4096 ≤ q by omega)).trans hlo
  have hbig : 8192 * n ≤ k := by
    have hh : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_comm]
    exact (Nat.mul_le_mul hh hq).trans hlo
  have hm : 2 * t < p * k := by
    rw [show 2 * t = (32 * n) * k by unfold t; ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  obtain ⟨D, A, c, hloD, hhiD, hdisj, hc, hA⟩ :=
    prime_coverage hp' (n := n) (by omega) hd1 hk hm (deletion_budget hlo)
  change 3 * (p * k) - 2 * t ≤ D at hloD
  change D < 3 * (p * k) - t at hhiD
  let N := D + 1
  let J := (range p).filter fun i => c i ≤ n
  have hmk : k ≤ p * k := Nat.le_mul_of_pos_left _ (by omega)
  have hN : N + 16 * n * k ≤ 3 * ((k + 1) * k) := by
    change N + t ≤ _
    rw [← heq]
    omega
  have hNlow : 2 * k ^ 2 ≤ N := by
    have hmp : k ^ 2 ≤ p * k := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hN' : N ≤ 3 * p ^ 2 := by
    have hmp : p * k ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hratio' : 8 * (k : ℝ) ≤ (3 * s * n) ^ 2 := by
    calc
      _ ≤ (3 * (n : ℝ)) ^ 2 * q := by exact_mod_cast hratio
      _ = (3 * s * n) ^ 2 := by rw [← he]; ring
  have h32 : 32 * n ≤ k := by omega
  obtain ⟨hroot, hlarge, hgain⟩ := gains (N := N) hs (by exact_mod_cast hn)
    (by exact_mod_cast h32) hratio' (by exact_mod_cast hN)
  have hz : p * d ≤ J.card * d + 2 * p := large_count (by omega) hnd hc
  have heq' : (p : ℝ) = k + 1 := by exact_mod_cast heq
  refine ⟨N, by omega, p, A, J, hp', ?_, hdisj, ?_, ?_, filter_subset _ _, hz,
    family_size hd hN' hz, ?_⟩
  · rw [Real.sqrt_div (by positivity)]
    change √(N : ℝ) / √3 + √(√(N : ℝ)) / s ≤ p
    have hn0 : (0 : ℝ) ≤ n := by positivity
    simp only [div_eq_mul_inv] at hlarge ⊢
    linarith only [hlarge, hn0, heq']
  · intro i hi
    obtain ⟨hsub, hcard, hcap, hsum, hrepr, hex⟩ := hA i hi
    have h8 : 8 * c i ≤ k := cost_cap hbig hcap
    have hh : 7 * k ≤ 4 * (A i).card := by omega
    refine ⟨hsub, hroot.trans ?_, ?_, hsum, hrepr, fun x => ⟨hex x, ?_⟩⟩
    · have hh' : 7 * (k : ℝ) ≤ 4 * (A i).card := by exact_mod_cast hh
      linarith only [hh']
    · have hsmall := uniform_loss hd hlo hNlow hcap
      have hh' : ((A i).card : ℝ) + 2 * (c i : ℝ) = 2 * k := by exact_mod_cast hcard
      have hnonneg : 0 ≤ 2 / s * √(√(N : ℝ)) := by positivity
      linarith only [hsmall, hh', hlarge, hnonneg, Nat.cast_nonneg (α := ℝ) n]
    · rintro rfl
      change 1 < (sumRepresentations (A i) (D + 2)).card
      omega
  · have htot := total_size (k := k) hd hnd hc hdisj (fun i hi => (hA i hi).2.1)
    have htot' : 2 * (p : ℝ) * k ≤ (((range p).biUnion A).card : ℝ) + 2 * n * p :=
      by exact_mod_cast htot
    rw [heq'] at htot'
    rw [hdiv]
    linarith only [hgain, htot']
  · intro i hi
    obtain ⟨hi', hci⟩ := mem_filter.mp hi
    have hsize := (hA i hi').2.1
    have hh : 2 * k ≤ (A i).card + 2 * n := by omega
    have hh' : 2 * (k : ℝ) ≤ ((A i).card : ℝ) + 2 * n := by exact_mod_cast hh
    rw [hdiv]
    linarith only [hlarge, hh']

#print axioms frequently_gain

end Erdos864.Folding
