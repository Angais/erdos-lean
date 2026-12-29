import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination

/-!
# Height restrictions for short expansions in Erdős problem 295

Each prime in a specified band forces a loss relative to a consecutive interval.
A denominator divisible by several of the primes can account for several losses,
but their combined contribution is bounded using the product of those primes.
For cutoff 100 a separate finite search identifies the largest sum below one
on at most 171 denominators. Together these results exclude all expansions
of length at most 172 at that cutoff, without any restriction on height.

See `notes/295/height.md` for the argument and related work.
-/

namespace Erdos295

open Finset

/-- Exact clearing of a finite sum of unit fractions. -/
private theorem clear_sum {S : Finset ℕ} {D : ℕ} (hpos : ∀ d ∈ S, 0 < d)
    (hdiv : ∀ d ∈ S, d ∣ D) :
    (∑ d ∈ S, (1 / d : ℝ)) * D = (↑(∑ d ∈ S, D / d) : ℝ) := by
  rw [sum_mul, Nat.cast_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd0 := (hpos d hd).ne'
  have he : (D : ℝ) = (↑(D / d) : ℝ) * d := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hdiv d hd)]
  rw [one_div, he, mul_comm, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd0), mul_one]

/-- If any multiple of a selected prime occurs, a multiple past the first `a`
multiples occurs too. Here `D` is a common multiple of `1,...,a`. -/
theorem late_multiple {S : Finset ℕ} (hpos : ∀ d ∈ S, 0 < d)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) {p y : ℕ} (hp : Nat.Prime p)
    (hy : y ∈ S) (hpy : p ∣ y)
    {a D : ℕ} (hD : 0 < D) (hm : ∀ i ∈ Icc 1 a, i ∣ D)
    (hsmall : ∑ i ∈ Icc 1 a, D / i < p) :
    ∃ d ∈ S, p ∣ d ∧ p * (a + 1) ≤ d := by
  by_contra hnone
  let A := S.filter (p ∣ ·)
  let T := S \ A
  let Q := ∏ d ∈ T, d
  let V := ∑ d ∈ T, Q / d
  let Z := ∑ d ∈ A, p * D / d
  have hp0 : 0 < p := hp.pos
  have hA : A ⊆ S := filter_subset _ _
  have hT : T ⊆ S := sdiff_subset
  have cover : A ⊆ (Icc 1 a).image (p * ·) := by
    intro d hd
    obtain ⟨hdS, k, hk⟩ := mem_filter.mp hd
    have hk0 : 0 < k := by
      by_contra! h
      have hz := Nat.eq_zero_of_le_zero h
      have hd0 := hpos d hdS
      rw [hk, hz, mul_zero] at hd0
      exact lt_irrefl _ hd0
    have hk1 : k ≤ a := by
      by_contra! h
      exact hnone ⟨d,hdS,⟨k,hk⟩,by rw [hk]; exact Nat.mul_le_mul_left p h⟩
    exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk0,hk1⟩,hk.symm⟩
  have hZpos : 0 < Z := by
    have hya : y ∈ A := mem_filter.mpr ⟨hy,hpy⟩
    have hsingle : p * D / y ≤ Z :=
      single_le_sum (f := fun d => p*D/d) (fun d _ => Nat.zero_le _) hya
    have hydvd : y ∣ p * D := by
      obtain ⟨k,hk,rfl⟩ := mem_image.mp (cover hya)
      exact Nat.mul_dvd_mul_left p (hm k hk)
    exact lt_of_lt_of_le (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hp0 hD) hydvd)
      (hpos y hy)) hsingle
  have hZlt : Z < p := by
    calc
      Z ≤ ∑ d ∈ (Icc 1 a).image (p * ·), p * D / d :=
        sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => Nat.zero_le _)
      _ = ∑ i ∈ Icc 1 a, D / i := by
        rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
        exact sum_congr rfl fun _ _ => Nat.mul_div_mul_left _ _ hp0
      _ < p := hsmall
  have hZ : (∑ d ∈ A, (1 / d : ℝ)) * (↑(p * D) : ℝ) = (Z : ℝ) := by
    apply clear_sum (fun d hd => hpos d (hA hd))
    intro d hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (cover hd)
    exact Nat.mul_dvd_mul_left p (hm k hk)
  have hV : (∑ d ∈ T, (1 / d : ℝ)) * Q = (V : ℝ) :=
    clear_sum (fun d hd => hpos d (hT hd)) (fun _ hd => dvd_prod_of_mem id hd)
  have htotal : (∑ d ∈ T, (1 / d : ℝ)) + (∑ d ∈ A, (1 / d : ℝ)) = 1 :=
    (sum_sdiff hA).trans hs
  have he : Q * Z + p * (D * V) = p * (D * Q) := by
    apply Nat.cast_injective (R := ℝ)
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [← hV, ← hZ, Nat.cast_mul]
    linear_combination ↑p * ↑D * ↑Q * htotal
  have hdvd : p ∣ Q * Z := by
    rw [Nat.dvd_add_iff_left (Nat.dvd_mul_right p (D * V)), he]
    exact Nat.dvd_mul_right _ _
  rcases hp.dvd_mul.mp hdvd with hd | hd
  · obtain ⟨d,hdT,hdiv⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    obtain ⟨hdS,hdA⟩ := mem_sdiff.mp hdT
    exact hdA (mem_filter.mpr ⟨hdS,hdiv⟩)
  · exact hZlt.not_ge (Nat.le_of_dvd hZpos hd)

/-- The first multiple of a prime at or above the cutoff. -/
def slot (N p : ℕ) : ℕ := ((N+p-1) / p) * p

/-- The minimum cost of omitting the designated multiple, including a late multiple,
or contributing to a loss shared by several primes. -/
def charge (N B W a C p : ℕ) : ℕ :=
  min (min (B * W / slot N p - W) (W - (B * W / (p * (a + 1)) + 1))) C

private noncomputable def score (B W d : ℕ) : ℝ := (↑(B*W) : ℝ) / d - W

private theorem floor_le (z : ℕ) {d : ℕ} (hd : 0 < d) :
    (↑(z/d) : ℝ) ≤ (z : ℝ) / d := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.div_mul_le_self z d)

private theorem ceil_ge (z : ℕ) {d : ℕ} (hd : 0 < d) :
    (z : ℝ) / d ≤ (↑(z/d+1) : ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  rw [mul_comm, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.lt_mul_div_succ z hd).le

private theorem score_nonneg {B W d : ℕ} (hd : 0 < d) (hdB : d ≤ B) :
    0 ≤ score B W d := by
  apply sub_nonneg.mpr
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
  rw [← Nat.cast_mul, mul_comm W]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right W hdB)

private theorem score_nonpos {B W d : ℕ} (hdB : B < d) :
    score B W d ≤ 0 := by
  apply sub_nonpos.mpr
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hdB))).mpr
  rw [← Nat.cast_mul, mul_comm W]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right W hdB.le)

private theorem charge_omitted {B W p : ℕ} (hp : 0 < p) (hpB : p ≤ B) :
    (↑(B * W / p - W) : ℝ) ≤ |score B W p| := by
  have h : W ≤ B * W / p := by
    rw [Nat.le_div_iff_mul_le hp, mul_comm W]
    exact Nat.mul_le_mul_right W hpB
  rw [Nat.cast_sub h]
  exact (sub_le_sub (floor_le _ hp) le_rfl).trans (le_abs_self _)

private theorem charge_included {B W x d : ℕ} (hW : 0 < W)
    (hB : B < x) (hhost : x ≤ d) :
    (↑(W - (B * W / x + 1)) : ℝ) ≤ |score B W d| := by
  have hpos := Nat.zero_lt_of_lt hB
  have h : B * W / x + 1 ≤ W := by
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    rw [mul_comm W]
    exact Nat.mul_lt_mul_of_pos_right hB hW
  rw [Nat.cast_sub h, abs_of_nonpos (score_nonpos (hB.trans_le hhost)), score, neg_sub]
  apply sub_le_sub_left
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hpos)
    (Nat.cast_le.mpr hhost)).trans (ceil_ge _ hpos)

private theorem loss_eq {S : Finset ℕ} {N B W : ℕ} (hN : 0 < N)
    (hl : ∀ d ∈ S, N ≤ d) :
    (∑ d ∈ (Icc N B \ S) ∪ (S \ Icc N B), |score B W d|) =
    (∑ d ∈ Icc N B, score B W d) - (∑ d ∈ S, score B W d) := by
  have hdis : Disjoint (Icc N B \ S) (S \ Icc N B) :=
    Disjoint.mono_right sdiff_subset sdiff_disjoint
  rw [sum_union hdis, ← sum_sdiff_sub_sum_sdiff, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro d hd
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_sdiff.mp hd).1
    exact abs_of_nonneg (score_nonneg (hN.trans_le hlo) hhi)
  · apply sum_congr rfl
    intro d hd
    obtain ⟨hdS, hdA⟩ := mem_sdiff.mp hd
    have hbd : B < d := lt_of_not_ge (fun h => hdA (mem_Icc.mpr ⟨hl d hdS,h⟩))
    exact abs_of_nonpos (score_nonpos hbd)

/-- When several primes map to the same denominator, their product divides it.
This bounds the size of the fiber and gives a lower bound for its loss. -/
private theorem shared_loss {F : Finset ℕ} {d H B W M r C : ℕ} {cost : ℕ → ℕ}
    (hd : 0 < d) (hdH : d ≤ H) (hW : 0 < W) (hM : 0 < M)
    (hB : B < M*M) (hH : H < M^(r+1)) (hC : r*C ≤ W - (B*W/(M*M)+1))
    (hf : ∀ p ∈ F, Nat.Prime p ∧ M ≤ p ∧ p ∣ d ∧ cost p ≤ C ∧
      (cost p : ℝ) ≤ |score B W d|) :
    (∑ p ∈ F, (cost p : ℝ)) ≤ |score B W d| := by
  by_cases hempty : F.card = 0
  · rw [card_eq_zero.mp hempty, sum_empty]
    exact abs_nonneg _
  by_cases hone : F.card = 1
  · obtain ⟨p,rfl⟩ := card_eq_one.mp hone
    rw [sum_singleton]
    exact (hf p (mem_singleton_self _)).2.2.2.2
  have hprod : (∏ p ∈ F, p) ∣ d :=
    prod_primes_dvd d (fun p hp => (hf p hp).1.prime) (fun p hp => (hf p hp).2.2.1)
  have hpow : M^F.card ≤ d := by
    calc
      M^F.card = ∏ _p ∈ F, M := (prod_const M).symm
      _ ≤ ∏ p ∈ F, p :=
        prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => (hf p hp).2.1)
      _ ≤ d := Nat.le_of_dvd hd hprod
  have hcount : F.card ≤ r := by
    by_contra! h
    exact hH.not_ge ((Nat.pow_le_pow_right hM h).trans (hpow.trans hdH))
  have hl : M*M ≤ d := by
    rw [← sq]
    exact (Nat.pow_le_pow_right hM (show 2 ≤ F.card by omega)).trans hpow
  have hc : (∑ p ∈ F, cost p) ≤ r*C := by
    calc
      _ ≤ ∑ _p ∈ F, C := sum_le_sum (fun p hp => (hf p hp).2.2.2.1)
      _ = F.card * C := by rw [sum_const, smul_eq_mul]
      _ ≤ r*C := Nat.mul_le_mul_right C hcount
  rw [← Nat.cast_sum]
  exact (Nat.cast_le.mpr (hc.trans hC)).trans (charge_included hW hB hl)

private theorem charges_le {S P : Finset ℕ} {N H B W M r C a D : ℕ} (hN : 0 < N)
    (hH : B ≤ H) (hW : 0 < W) (hD : 0 < D)
    (hM : 0 < M) (hB : B < M*M) (hMH : H < M^(r+1))
    (hC : r*C ≤ W - (B*W/(M*M)+1))
    (hm : ∀ i ∈ Icc 1 a, i ∣ D)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ M ≤ p ∧ N ≤ slot N p ∧ slot N p ≤ B ∧ B < p*(a+1) ∧
      (∑ i ∈ Icc 1 a, D/i) < p)
    (hl : ∀ d ∈ S, N ≤ d) (hu : ∀ d ∈ S, d ≤ H)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) :
    (↑(∑ p ∈ P, charge N B W a C p) : ℝ) ≤
    (∑ d ∈ Icc N B, score B W d) - (∑ d ∈ S, score B W d) := by
  let E := (Icc N B \ S) ∪ (S \ Icc N B)
  have he : ∀ d ∈ E, 0 < d ∧ d ≤ H := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨hlow,hhigh⟩ := mem_Icc.mp (mem_sdiff.mp h).1
      exact ⟨hN.trans_le hlow,hhigh.trans hH⟩
    · have hds := (mem_sdiff.mp h).1
      exact ⟨hN.trans_le (hl d hds),hu d hds⟩
  have hex : ∀ p : ℕ, ∃ d : ℕ, p ∈ P →
      d ∈ E ∧ p ∣ d ∧ (charge N B W a C p : ℝ) ≤ |score B W d| := by
    intro p
    by_cases h : p ∈ P
    · obtain ⟨hp,_,hNp,hpB,hBp,hsmall⟩ := hP p h
      have hslot : p ∣ slot N p := Nat.dvd_mul_left p _
      by_cases hps : slot N p ∈ S
      · obtain ⟨d,hd,hdiv,hhost⟩ :=
          late_multiple (fun x hx => hN.trans_le (hl x hx)) hs hp hps hslot hD hm hsmall
        have hdi : d ∉ Icc N B := fun hmem =>
          (hBp.trans_le hhost).not_ge (mem_Icc.mp hmem).2
        refine ⟨d, fun _ => ⟨mem_union_right _ (mem_sdiff.mpr ⟨hd,hdi⟩), hdiv, ?_⟩⟩
        exact (Nat.cast_le.mpr ((min_le_left _ _).trans (min_le_right _ _))).trans
          (charge_included hW hBp hhost)
      · refine ⟨slot N p, fun _ => ⟨mem_union_left _
          (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hNp,hpB⟩,hps⟩), hslot, ?_⟩⟩
        exact (Nat.cast_le.mpr ((min_le_left _ _).trans (min_le_left _ _))).trans
          (charge_omitted (hN.trans_le hNp) hpB)
    · exact ⟨0,fun h' => (h h').elim⟩
  let f := fun p => Classical.choose (hex p)
  have hf : ∀ p ∈ P, f p ∈ E ∧ p ∣ f p ∧ (charge N B W a C p : ℝ) ≤ |score B W (f p)| :=
    fun p => Classical.choose_spec (hex p)
  have hfE : ∀ p ∈ P, f p ∈ E := fun p hp => (hf p hp).1
  rw [Nat.cast_sum, ← loss_eq hN hl, ← sum_fiberwise_of_maps_to hfE]
  refine sum_le_sum fun d hd =>
    shared_loss (he d hd).1 (he d hd).2 hW hM hB hMH hC ?_
  intro p hp
  obtain ⟨hpm,hpd⟩ := mem_filter.mp hp
  rw [← hpd]
  exact ⟨(hP p hpm).1,(hP p hpm).2.1,(hf p hpm).2.1,min_le_right _ _,(hf p hpm).2.2⟩

/-- An integer certificate for the lower bound with height cap `H`.
`B` is the endpoint of the comparison interval, and `P` is a set of
distinct primes at least `M`. No denominator can host more than `r`
of these primes because `H < M^(r+1)`. -/
theorem capped_lower (N H B W M r C a D m : ℕ) (P : Finset ℕ)
    (cert : 0 < N ∧ B ≤ H ∧ 0 < W ∧ 0 < D ∧ 0 < M ∧ B < M*M ∧ H < M^(r+1) ∧
      r*C ≤ W - (B*W/(M*M)+1) ∧ (∀ i ∈ Icc 1 a, i ∣ D) ∧
      (∀ p ∈ P, (2 ≤ p ∧ ∀ x ∈ Icc 2 p.sqrt, ¬ x ∣ p) ∧
        M ≤ p ∧ N ≤ slot N p ∧ slot N p ≤ B ∧ B < p*(a+1) ∧
        (∑ i ∈ Icc 1 a, D/i) < p) ∧
      (∑ d ∈ Icc N B, (B*W/d+1)) + m*W <
        B*W + (B+1-N)*W + ∑ p ∈ P, charge N B W a C p)
    (S : Finset ℕ) (hl : ∀ d ∈ S, N ≤ d) (hu : ∀ d ∈ S, d ≤ H)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : m < S.card := by
  obtain ⟨hN,hH,hW,hD,hM,hB,hMH,hC,hm,hP,hval⟩ := cert
  have hprime : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    obtain ⟨h2,htest⟩ := (hP p hp).1
    exact Nat.prime_def_le_sqrt.mpr ⟨h2,fun x hx hy => htest x (mem_Icc.mpr ⟨hx,hy⟩)⟩
  have h := charges_le hN hH hW hD hM hB hMH hC hm
    (fun p hp => ⟨hprime p hp, (hP p hp).2⟩) hl hu hs
  have hS : (∑ d ∈ S, score B W d) = (↑(B*W) : ℝ) - S.card * (W : ℝ) := by
    unfold score
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    congr 1
    simp_rw [div_eq_mul_inv]
    rw [← mul_sum, show (∑ d ∈ S, (↑d : ℝ)⁻¹) = 1 by simpa only [one_div] using hs, mul_one]
  have hI : (∑ d ∈ Icc N B, score B W d) ≤
      (↑(∑ d ∈ Icc N B, (B*W/d+1)) : ℝ) - (↑(B+1-N) : ℝ) * W := by
    unfold score
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.cast_sum]
    exact sub_le_sub (sum_le_sum (fun d hd => ceil_ge (B*W) (hN.trans_le (mem_Icc.mp hd).1))) le_rfl
  by_contra! hle
  have hmW : (↑S.card : ℝ) * W ≤ (↑m : ℝ) * W :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)
  have hc := (Nat.cast_lt (α := ℝ)).mpr hval
  simp only [Nat.cast_add, Nat.cast_mul] at hc hI hS
  linarith only [hc,hI,hS,h,hmW]

#print axioms capped_lower

/-- A lower bound for capped finite sets forces a large denominator
in every shorter strictly increasing expansion. -/
theorem forced_height {N H t m : ℕ}
    (hbound : ∀ S : Finset ℕ, (∀ d ∈ S, N ≤ d) → (∀ d ∈ S, d ≤ H) →
      (∑ d ∈ S, (1 / d : ℝ)) = 1 → t ≤ S.card)
    (n : Fin m → ℕ) (hl : ∀ i, N ≤ n i) (hmono : StrictMono n)
    (hs : ∑ i, (1 / n i : ℝ) = 1) (hm : m < t) : ∃ i, H < n i := by
  by_contra! h
  let S := univ.image n
  have hc : S.card = m := by
    unfold S
    rw [card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin]
  have hlo : ∀ d ∈ S, N ≤ d := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact hl i
  have hhi : ∀ d ∈ S, d ≤ H := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact h i
  have hsum : (∑ d ∈ S, (1 / d : ℝ)) = 1 := by
    unfold S
    rw [sum_image hmono.injective.injOn]
    exact hs
  exact hm.not_ge ((hbound S hlo hhi hsum).trans hc.le)

#print axioms forced_height

private def band_100_10000 : Finset ℕ :=
  {101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283}

theorem bounded_100_10000 (S : Finset ℕ)
    (hl : ∀ d ∈ S, 100 ≤ d) (hu : ∀ d ∈ S, d ≤ 10000)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : 185 ≤ S.card :=
  capped_lower 100 10000 290 10000000 101 1 9715714 4 12 184 band_100_10000
    (by decide +kernel) S hl hu hs

#print axioms bounded_100_10000

private def band_100_1000000 : Finset ℕ :=
  {101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283}

theorem bounded_100_1000000 (S : Finset ℕ)
    (hl : ∀ d ∈ S, 100 ≤ d) (hu : ∀ d ∈ S, d ≤ 1000000)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : 183 ≤ S.card :=
  capped_lower 100 1000000 288 10000000 101 2 4858837 4 12 182 band_100_1000000
    (by decide +kernel) S hl hu hs

#print axioms bounded_100_1000000

private def band_100_60000000 : Finset ℕ :=
  {89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
   281, 283}

theorem bounded_100_60000000 (S : Finset ℕ)
    (hl : ∀ d ∈ S, 100 ≤ d) (hu : ∀ d ∈ S, d ≤ 60000000)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : 181 ≤ S.card :=
  capped_lower 100 60000000 286 10000000 89 3 3212978 4 12 180 band_100_60000000
    (by decide +kernel) S hl hu hs

#print axioms bounded_100_60000000

private def band_300_90000 : Finset ℕ :=
  {307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
   523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641,
   643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757,
   761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863}

theorem bounded_300_90000 (S : Finset ℕ)
    (hl : ∀ d ∈ S, 300 ≤ d) (hu : ∀ d ∈ S, d ≤ 90000)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : 552 ≤ S.card :=
  capped_lower 300 90000 874 10000000 301 1 9903533 6 60 551 band_300_90000
    (by decide +kernel) S hl hu hs

#print axioms bounded_300_90000

private def band_300_27000000 : Finset ℕ :=
  {307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
   523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641,
   643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757,
   761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863}

theorem bounded_300_27000000 (S : Finset ℕ)
    (hl : ∀ d ∈ S, 300 ≤ d) (hu : ∀ d ∈ S, d ≤ 27000000)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : 545 ≤ S.card :=
  capped_lower 300 27000000 866 10000000 301 2 4952208 6 60 544 band_300_27000000
    (by decide +kernel) S hl hu hs

#print axioms bounded_300_27000000

private def band_300_5000000000 : Finset ℕ :=
  {269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
   379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
   487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
   607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
   727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839}

theorem bounded_300_5000000000 (S : Finset ℕ)
    (hl : ∀ d ∈ S, 300 ≤ d) (hu : ∀ d ∈ S, d ≤ 5000000000)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : 539 ≤ S.card :=
  capped_lower 300 5000000000 849 10000000 266 3 3293336 6 60 538 band_300_5000000000
    (by decide +kernel) S hl hu hs

#print axioms bounded_300_5000000000

private def band_1000_1000000 : Finset ℕ :=
  {1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
   1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
   1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303,
   1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
   1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
   1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627,
   1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
   1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
   1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
   2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111,
   2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
   2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
   2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447,
   2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
   2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
   2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
   2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887}

theorem bounded_1000_1000000 (S : Finset ℕ)
    (hl : ∀ d ∈ S, 1000 ≤ d) (hu : ∀ d ∈ S, d ≤ 1000000)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : 1823 ≤ S.card :=
  capped_lower 1000 1000000 2890 10000000 1001 1 9971157 6 60 1822 band_1000_1000000
    (by decide +kernel) S hl hu hs

#print axioms bounded_1000_1000000

private def band_1000_1000000000 : Finset ℕ :=
  {1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
   1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
   1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303,
   1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
   1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
   1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627,
   1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
   1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
   1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
   2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111,
   2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
   2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
   2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447,
   2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
   2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
   2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
   2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861}

theorem bounded_1000_1000000000 (S : Finset ℕ)
    (hl : ∀ d ∈ S, 1000 ≤ d) (hu : ∀ d ∈ S, d ≤ 1000000000)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : 1802 ≤ S.card :=
  capped_lower 1000 1000000000 2863 10000000 1001 2 4985713 6 60 1801 band_1000_1000000000
    (by decide +kernel) S hl hu hs

#print axioms bounded_1000_1000000000

set_option maxRecDepth 4096 in
private def band_1000_100000000000000 : Finset ℕ :=
  {631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
   751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
   877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
   1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
   1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303,
   1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
   1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
   1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627,
   1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
   1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
   1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
   2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111,
   2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
   2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
   2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447,
   2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
   2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
   2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797}

theorem bounded_1000_100000000000000 (S : Finset ℕ)
    (hl : ∀ d ∈ S, 1000 ≤ d) (hu : ∀ d ∈ S, d ≤ 100000000000000)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : 1780 ≤ S.card :=
  capped_lower 1000 100000000000000 2798 10000000 631 4 2482431 6 60 1779 band_1000_100000000000000
    (by decide +kernel) S hl hu hs

#print axioms bounded_1000_100000000000000

theorem forced_height_100 {m : ℕ} (n : Fin m → ℕ)
    (hl : ∀ i, 100 ≤ n i) (hmono : StrictMono n)
    (hs : ∑ i, (1 / n i : ℝ) = 1) (hm : m ≤ 180) : ∃ i, 60000000 < n i :=
  forced_height bounded_100_60000000 n hl hmono hs (Nat.lt_succ_of_le hm)

#print axioms forced_height_100

theorem forced_height_300 {m : ℕ} (n : Fin m → ℕ)
    (hl : ∀ i, 300 ≤ n i) (hmono : StrictMono n)
    (hs : ∑ i, (1 / n i : ℝ) = 1) (hm : m ≤ 538) : ∃ i, 5000000000 < n i :=
  forced_height bounded_300_5000000000 n hl hmono hs (Nat.lt_succ_of_le hm)

#print axioms forced_height_300

theorem forced_height_1000 {m : ℕ} (n : Fin m → ℕ)
    (hl : ∀ i, 1000 ≤ n i) (hmono : StrictMono n)
    (hs : ∑ i, (1 / n i : ℝ) = 1) (hm : m ≤ 1779) : ∃ i, 100000000000000 < n i :=
  forced_height bounded_1000_100000000000000 n hl hmono hs (Nat.lt_succ_of_le hm)

#print axioms forced_height_1000

/-- Round up a scaled reciprocal, retaining equality on exact divisions. -/
private def rounded (W x : ℕ) : ℕ := if W/x*x = W then W/x else W/x+1

private theorem rounded_ge (W : ℕ) {x : ℕ} (hx : 0 < x) :
    (W : ℝ) / x ≤ (rounded W x : ℝ) := by
  unfold rounded
  split
  next h =>
    apply (div_le_iff₀ (Nat.cast_pos.mpr hx)).mpr
    rw [← Nat.cast_mul, h]
  next => exact ceil_ge W hx

/-- Outward-rounded scaled sum for an unbroken block of m denominators. -/
private def block (W : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, m+1 => rounded W x + block W (x+1) m

private theorem block_bound {W x m : ℕ} {S : Finset ℕ}
    (hx : 0 < x) (hlo : ∀ d ∈ S, x ≤ d) (hc : S.card ≤ m) :
    (∑ d ∈ S, (W : ℝ) / d) ≤ (block W x m : ℝ) := by
  induction m generalizing S x with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hc), sum_empty, block, Nat.cast_zero]
  | succ m ih =>
    by_cases h : S.Nonempty
    · let y := S.min' h
      have hy : y ∈ S := S.min'_mem h
      have hxy := hlo y hy
      have ht : ∀ d ∈ S.erase y, x + 1 ≤ d := by
        intro d hd
        obtain ⟨hne,hdS⟩ := mem_erase.mp hd
        exact hxy.trans_lt (lt_of_le_of_ne (S.min'_le d hdS) (Ne.symm hne))
      have htcard : (S.erase y).card ≤ m := by
        rw [card_erase_of_mem hy]
        omega
      rw [← add_sum_erase _ _ hy, block, Nat.cast_add]
      exact add_le_add
        ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hx)
          (Nat.cast_le.mpr hxy)).trans (rounded_ge _ hx))
        (ih (Nat.succ_pos _) ht htcard)
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact Nat.cast_nonneg _

/-- All completions fall outside the open interval `(δ,W)`. -/
private def outside (W δ x m L U : ℕ) : Bool :=
  decide (W ≤ L) || decide (U + block W x m ≤ δ)

/-- Branch on whether the current denominator belongs to the set.
Running out of depth only succeeds if the interval test already succeeds. -/
private def gap (W δ : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, m, L, U => outside W δ x m L U
  | _+1, x, 0, L, U => outside W δ x 0 L U
  | f+1, x, m+1, L, U =>
    outside W δ x (m+1) L U ||
      (gap W δ f (x+1) m (L+W/x) (U+(rounded W x)) &&
       gap W δ f (x+1) (m+1) L U)

private theorem outside_spec {W δ x m L U : ℕ} {S : Finset ℕ}
    (check : outside W δ x m L U = true)
    (hx : 0 < x) (hlo : ∀ d ∈ S, x ≤ d) (hc : S.card ≤ m)
    (hleft : (L : ℝ) + (∑ d ∈ S, (W : ℝ) / d) < W)
    (hright : (δ : ℝ) < (U : ℝ) + (∑ d ∈ S, (W : ℝ) / d)) : False := by
  simp only [outside, Bool.or_eq_true, decide_eq_true_eq] at check
  rcases check with h | h
  · have hnon : 0 ≤ ∑ d ∈ S, (W : ℝ) / d := sum_nonneg fun _ _ =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact hleft.not_ge ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right hnon))
  · have hb := block_bound (W := W) hx hlo hc
    have hu := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_add] at hu
    exact hright.not_ge ((add_le_add_right hb _).trans hu)

private theorem gap_spec {W δ f x m L U : ℕ} {S : Finset ℕ}
    (check : gap W δ f x m L U = true)
    (hx : 0 < x) (hlo : ∀ d ∈ S, x ≤ d) (hc : S.card ≤ m)
    (hleft : (L : ℝ) + (∑ d ∈ S, (W : ℝ) / d) < W)
    (hright : (δ : ℝ) < (U : ℝ) + (∑ d ∈ S, (W : ℝ) / d)) : False := by
  induction f generalizing x m L U S with
  | zero => exact outside_spec check hx hlo hc hleft hright
  | succ f ih =>
    cases m with
    | zero => exact outside_spec check hx hlo hc hleft hright
    | succ m =>
      simp only [gap, Bool.or_eq_true, Bool.and_eq_true] at check
      rcases check with he | ⟨hyes,hno⟩
      · exact outside_spec he hx hlo hc hleft hright
      by_cases h : x ∈ S
      · have ht : ∀ d ∈ S.erase x, x + 1 ≤ d := by
          intro d hd
          obtain ⟨hne,hdS⟩ := mem_erase.mp hd
          exact lt_of_le_of_ne (hlo d hdS) (Ne.symm hne)
        have htcard : (S.erase x).card ≤ m := by
          rw [card_erase_of_mem h]
          omega
        rw [← add_sum_erase _ _ h] at hleft hright
        apply ih hyes (Nat.succ_pos _) ht htcard
        · rw [Nat.cast_add, add_assoc]
          exact lt_of_le_of_lt (by gcongr; exact floor_le _ hx) hleft
        · rw [Nat.cast_add, add_assoc _ _ (∑ d ∈ S.erase x, (W : ℝ) / d)]
          exact lt_of_lt_of_le hright (by gcongr; exact rounded_ge _ hx)
      · have ht : ∀ d ∈ S, x + 1 ≤ d := by
          intro d hd
          exact lt_of_le_of_ne (hlo d hd) (fun he => h (he.symm ▸ hd))
        exact ih hno (Nat.succ_pos _) ht hc hleft hright

private def W100 : ℕ :=
  6395126098821874092100918879690085820931575235350519492919256178982134691058264897404024765592370871907386399350135464928000

private def Q100 : ℕ :=
  6395122305205168420422755300466466566143490920674940775152268204810764836537054353372339901316917922686512214828248068430541

/-- A set attaining the largest sum below one with at most 171 terms. -/
def near100 : Finset ℕ := ((Icc 100 272).erase 264).erase 271

private theorem near_cert :
    0 < W100 ∧ Q100 * 1700000 + W100 < W100 * 1700000 ∧ near100.card = 171 ∧
    (∀ d ∈ near100, 100 ≤ d ∧ d ∣ W100) ∧ (∑ d ∈ near100, W100/d) = Q100 := by
  decide +kernel

private theorem near_scaled :
    (∑ d ∈ near100, (1 / d : ℝ)) * W100 = (Q100 : ℝ) := by
  obtain ⟨_,_,_,hd,hq⟩ := near_cert
  rw [clear_sum (fun d hd' => (show 0 < 100 by decide).trans_le (hd d hd').1)
    (fun d hd' => (hd d hd').2),hq]

private theorem near_gap_aux (v : ℝ) (hv : v * W100 = (Q100 : ℝ)) : v + 1/1700000 < 1 := by
  apply (mul_lt_mul_iff_left₀ (Nat.cast_pos.mpr near_cert.1 : (0 : ℝ) < W100)).mp
  rw [add_mul, hv, one_mul]
  have h := (Nat.cast_lt (α := ℝ)).mpr near_cert.2.1
  push_cast at h
  linarith only [h]

set_option maxRecDepth 8192 in
private theorem near_gap : (∑ d ∈ near100, (1 / d : ℝ)) + 1/1700000 < 1 :=
  near_gap_aux _ near_scaled

set_option maxRecDepth 8192 in
theorem maximum_below_one_100 :
    IsGreatest {v : ℝ | v < 1 ∧ ∃ S : Finset ℕ, (∀ d ∈ S, 100 ≤ d) ∧ S.card ≤ 171 ∧
      (∑ d ∈ S, (1 / d : ℝ)) = v} (∑ d ∈ near100, (1 / d : ℝ)) := by
  obtain ⟨hw,_,hc,hd,_⟩ := near_cert
  have hh : (∑ d ∈ near100, (1 / d : ℝ)) < 1 :=
    (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1/1700000 by norm_num)).trans_lt near_gap
  refine ⟨⟨hh,near100,fun d h => (hd d h).1,hc.le,rfl⟩, ?_⟩
  rintro v ⟨hv,S,hlo,hcard,rfl⟩
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hw : (0 : ℝ) < W100)).mp
  rw [near_scaled]
  by_contra! h
  have check : gap W100 Q100 182 100 171 0 0 = true := by decide +kernel
  have he : (∑ d ∈ S, (W100 : ℝ) / d) = (∑ d ∈ S, (1 / d : ℝ)) * W100 := by
    rw [mul_comm, mul_sum]
    simp_rw [← div_eq_mul_one_div]
  apply gap_spec check (by decide) hlo hcard
  · rw [Nat.cast_zero,zero_add,he]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hv (Nat.cast_pos.mpr hw)
  · rw [Nat.cast_zero,zero_add,he]
    exact h

set_option maxRecDepth 8192 in
theorem unrestricted_100 (S : Finset ℕ) (hl : ∀ d ∈ S, 100 ≤ d)
    (hs : ∑ d ∈ S, (1 / d : ℝ) = 1) : 173 ≤ S.card := by
  by_contra! hm
  have hex : ∃ d ∈ S, 60000000 < d := by
    by_contra! hu
    exact hm.not_ge ((show 173 ≤ 181 by decide).trans (bounded_100_60000000 S hl hu hs))
  obtain ⟨d,hd,hbig⟩ := hex
  have hcard : (S.erase d).card ≤ 171 := by rw [card_erase_of_mem hd]; omega
  rw [← add_sum_erase _ _ hd] at hs
  have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hbig)
  have hp := one_div_pos.mpr hpos
  have hlt : (∑ i ∈ S.erase d, (1 / i : ℝ)) < 1 := by linarith only [hp,hs]
  have hmax := maximum_below_one_100.2
    ⟨hlt,S.erase d,fun i hi => hl i (mem_of_mem_erase hi),hcard,rfl⟩
  have hf : (1 / d : ℝ) ≤ 1 / 1700000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 1700000 ≤ d by omega)
  rw [add_comm] at hs
  exact near_gap.not_ge (hs.ge.trans (add_le_add hmax hf))

theorem length_100 {m : ℕ} (n : Fin m → ℕ) (hl : ∀ i, 100 ≤ n i)
    (hmono : StrictMono n) (hs : ∑ i, (1 / n i : ℝ) = 1) : 173 ≤ m := by
  have h := unrestricted_100 (univ.image n) (by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact hl i) (by rw [sum_image hmono.injective.injOn]; exact hs)
  rwa [card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin] at h

#print axioms maximum_below_one_100
#print axioms unrestricted_100
#print axioms length_100

end Erdos295
