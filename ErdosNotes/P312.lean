import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp universal envelope for Erdős problem 312

The main results are epsilon_exact, sharp_coefficient and explicitProfile.
The exact interval [1,59/30] concerns positive denominators, with repetitions
allowed. The general formula gives a finite characterization on every bounded
interval of K. The asymptotic question for unbounded K remains open.

The core enumeration checks denominators up to 14 after compression.
For larger denominators, the desired bound is preserved by adding one term.
All finite arithmetic is checked by reduction in the Lean kernel.
-/

namespace Erdos312
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- Reciprocal mass, respecting repetitions. -/
noncomputable def mass (A : Multiset ℕ) : ℝ := (A.map (fun d : ℕ => (1:ℝ) / d)).sum

/-- The lower envelope is sharp for masses immediately above each K in (1, 59/30]. -/
noncomputable def target (x : ℝ) : ℝ :=
  max (min (5/6) x) (max (min (13/15) (x-1/3)) (max (min (9/10) (x-1/2)) (min (14/15) (x-2/3))))

private theorem mass_cons (A : Multiset ℕ) (n : ℕ) :
    mass (n ::ₘ A) = (1:ℝ)/n + mass A := by
  simp [mass]

private def Enough (A : Multiset ℕ) : Prop :=
  ∃ S ≤ A, mass S ≤ 1 ∧ target (mass A) ≤ mass S

/- The bits of a natural number represent attainable rounded numerators.
   Only indices 0 through 420 are retained. The weights round upwards. -/
private def push (bits weight : ℕ) : ℕ := (bits ||| (bits <<< weight)) % (2^421)
private def need (t e : ℕ) : ℕ :=
  max (min (350+e) t) (max (min (364+e) (t-140))
    (max (min (378+e) (t-210)) (min (392+e) (t-280))))
private def block (d : ℕ) : ℕ :=
  if d % 2 = 0 then 2 else if d % 3 = 0 then 3 else d
private def weight (d : ℕ) : ℕ := (420+d-1)/d
private def error (d : ℕ) : ℕ := if 420%d = 0 then 0 else 1
/-- Process denominators d in increasing order. c is how many copies of d
may still be used. t is total rounded weight, e is an error bound, and b
encodes attainable rounded weights. Fuel exhaustion returns false. -/
private def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, d, c, t, e, b =>
    if d > 14 then decide (2 ^ need t e ≤ b)
    else decide (2 ^ (392+e) ≤ b) ||
      (check k (d+1) (block (d+1)-1) t e b &&
       (decide (c=0) || check k d (c-1) (t + weight d) (e + error d) (push b (weight d))))

private theorem checked : check 70 2 1 0 0 1 = true := by decide +kernel

/- Each set bit i certifies a subsum with rounded weight i.  We round up,
so that a bound on the complementary weight yields a bound on its exact
mass without spending the error budget e a second time. -/
private def Valid (A : Multiset ℕ) (t e b : ℕ) : Prop :=
  ∀ i : ℕ, b.testBit i = true → i ≤ 420 ∧ ∃ S ≤ A, 420 * mass S ≤ i ∧
    (i:ℝ) ≤ 420 * mass S + e ∧ 420 * mass A + i ≤ 420 * mass S + t

private theorem valid_empty : Valid 0 0 0 1 := by
  intro i hi
  have h : (2^0 : ℕ).testBit i = true := by simpa using hi
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  subst i
  exact ⟨by decide, 0, le_rfl, by simp [mass], by simp [mass], by simp⟩

private theorem scale (n : ℕ) (h : 2 ≤ n) (h' : n ≤ 14) :
    (420:ℝ) * (1/n) ≤ weight n ∧ (weight n:ℝ) ≤ 420 * (1/n) + error n := by
  interval_cases n <;> norm_num [weight, error]

private theorem valid_push {A : Multiset ℕ} {t e b d : ℕ} (h : Valid A t e b)
    (hd : 2 ≤ d) (hd' : d ≤ 14) :
    Valid (d ::ₘ A) (t + weight d) (e + error d) (push b (weight d)) := by
  intro i hi
  simp only [push, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hlo, hhi⟩ := scale d hd hd'
  obtain ⟨hi, ha | ⟨hle, ha⟩⟩ := hi
  · obtain ⟨_, S, hS, hsum, hi', hr⟩ := h _ ha
    refine ⟨by omega, S, hS.trans (Multiset.le_cons_self _ _), hsum, ?_, ?_⟩
    · rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) (error d)]
    · rw [mass_cons, Nat.cast_add]; linarith
  · obtain ⟨_, S, hS, hsum, hi', hr⟩ := h _ ha
    rw [Nat.cast_sub hle] at hsum hi' hr
    refine ⟨by omega, d ::ₘ S, Multiset.cons_le_cons d hS, ?_, ?_, ?_⟩
    · rw [mass_cons]; linarith
    · rw [mass_cons, Nat.cast_add]; linarith
    · rw [mass_cons, mass_cons, Nat.cast_add]; linarith

private theorem valid_best {A : Multiset ℕ} {t e b k : ℕ} (h : Valid A t e b)
    (hb : 2^k ≤ b) :
    ∃ S ≤ A, mass S ≤ 1 ∧ (k:ℝ) ≤ 420 * mass S + e ∧
      420 * mass A + k ≤ 420 * mass S + t := by
  have hn : b ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^k) hb).ne'
  obtain ⟨hi, S, hS, hsum, he, hr⟩ := h _ (Nat.testBit_log2 hn)
  have hlo : (k : ℝ) ≤ b.log2 := Nat.cast_le.mpr ((Nat.le_log2 hn).mpr hb)
  have hup : (b.log2 : ℝ) ≤ 420 := by exact_mod_cast hi
  exact ⟨S, hS, by linarith, by linarith, by linarith⟩

private theorem target_cap (x : ℝ) : target x ≤ 14/15 := by
  simp only [target, max_le_iff, min_le_iff]
  norm_num

private theorem valid_high {A R : Multiset ℕ} {t e b : ℕ} (h : Valid A t e b)
    (hb : 2^(392+e) ≤ b) : Enough (A + R) := by
  obtain ⟨S, hS, h1, hlo, _⟩ := valid_best h hb
  push_cast at hlo
  exact ⟨S, hS.trans (Multiset.le_add_right _ _), h1,
    (target_cap _).trans (by linarith)⟩

private theorem valid_finish {A : Multiset ℕ} {t e b : ℕ} (h : Valid A t e b)
    (hb : 2^need t e ≤ b) : Enough A := by
  let k := need t e
  have hk : need t e ≤ k := le_rfl
  obtain ⟨S, hS, h1, hlo, hr⟩ := valid_best (k := k) h hb
  have enough (a c : ℕ) (ha : min (a+e) (t-c) ≤ k) :
      min ((a:ℝ)/420) (mass A - (c:ℝ)/420) ≤ mass S := by
    rcases min_le_iff.mp ha with ha | ha
    · apply min_le_of_left_le
      have hh : (a:ℝ)+e ≤ k := by exact_mod_cast ha
      linarith
    · apply min_le_of_right_le
      have hh : (t:ℝ) ≤ k + (c:ℝ) := by
        exact_mod_cast (show t ≤ k+c by omega)
      linarith
  simp only [need, max_le_iff] at hk
  obtain ⟨h0,h1',h2,h3⟩ := hk
  refine ⟨S,hS,h1,?_⟩
  have a0 := enough 350 0 (by simpa using h0)
  have a1 := enough _ _ h1'
  have a2 := enough _ _ h2
  have a3 := enough _ _ h3
  norm_num [target, max_le_iff] at a0 a1 a2 a3 ⊢
  exact ⟨a0,a1,a2,a3⟩

private theorem check_sound {fuel d c t e b : ℕ} {A R : Multiset ℕ} (hd : 2 ≤ d)
    (valid : Valid A t e b) (hR : ∀ n ∈ R, d ≤ n ∧ n ≤ 14)
    (hc : ∀ n, 2 ≤ n → R.count n ≤ block n-1) (hdc : R.count d ≤ c)
    (ok : check fuel d c t e b = true) : Enough (A + R) := by
  induction fuel generalizing d c t e b A R with
  | zero => simp [check] at ok
  | succ k ih =>
    rw [check] at ok
    split at ok
    · have hr : R = 0 := Multiset.eq_zero_of_forall_notMem fun n hn => by
        have := hR n hn; omega
      rw [hr, add_zero]
      exact valid_finish valid (by simpa using ok)
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
      rcases ok with high | ⟨skip, use⟩
      · exact valid_high valid high
      by_cases has : d ∈ R
      · have rest : ∀ n ∈ R.erase d, d ≤ n ∧ n ≤ 14 :=
          fun n hn => hR n (Multiset.mem_of_le (Multiset.erase_le _ _) hn)
        have hdc' : (R.erase d).count d ≤ c-1 := by rw [Multiset.count_erase_self]; omega
        have hc' : ∀ n, 2 ≤ n → (R.erase d).count n ≤ block n-1 :=
          fun n hn => (Multiset.count_le_of_le n (Multiset.erase_le _ _)).trans (hc n hn)
        have hp := Multiset.count_pos.mpr has
        have h := ih hd (valid_push valid hd (by omega)) rest hc' hdc'
          (use.resolve_left (by omega))
        rwa [Multiset.cons_add, ← Multiset.add_cons, Multiset.cons_erase has] at h
      · refine ih (by omega : 2 ≤ d+1) valid ?_ hc (hc _ (by omega)) skip
        intro n hn
        have := hR n hn
        have hne : n ≠ d := by intro he; exact has (he ▸ hn)
        omega

private theorem mass_add (A R : Multiset ℕ) : mass (A + R) = mass A + mass R := by
  simp [mass, Multiset.map_add, Multiset.sum_add]

/-- A witness using the compressed term lifts by taking the entire block. -/
private theorem unpack {q : ℕ} {P R : Multiset ℕ} (hp : mass P = (1:ℝ)/q)
    (h : Enough (q ::ₘ R)) : Enough (P + R) := by
  obtain ⟨S, hS, h1, ht⟩ := h
  rw [mass_cons, ← hp, ← mass_add] at ht
  by_cases has : q ∈ S
  · obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem has
    have hu := (Multiset.cons_le_cons_iff q).mp hS
    refine ⟨P + U, Multiset.add_le_add_left hu, ?_, ?_⟩
    · rwa [mass_add P U, hp, ← mass_cons]
    · rwa [mass_add P U, hp, ← mass_cons]
  · have hs := (Multiset.le_cons_of_notMem has).mp hS
    exact ⟨S, hs.trans (Multiset.le_add_left _ _), h1, ht⟩

private theorem compressible (n : ℕ) (h : 2 ≤ n) (h' : n ≤ 14) :
    2 ≤ block n ∧ 1 ≤ n / block n ∧ n / block n ≤ 14 ∧
    mass (Multiset.replicate (block n) n) = (1:ℝ) / (n / block n : ℕ) := by
  simp [mass, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  interval_cases n <;> norm_num [block]

private theorem core (A : Multiset ℕ) (hA : ∀ n ∈ A, 1 ≤ n ∧ n ≤ 14) :
    Enough A := by
  suffices h : ∀ l : ℕ, ∀ B : Multiset ℕ, B.card ≤ l →
      (∀ n ∈ B, 1 ≤ n ∧ n ≤ 14) → Enough B from h _ A le_rfl hA
  intro l
  induction l with
  | zero =>
    intro B h _
    have hb : B = 0 := Multiset.card_eq_zero.mp (by omega)
    subst B
    exact ⟨0, le_rfl, by simp [mass], by norm_num [target, mass]⟩
  | succ l ih =>
    intro B h hB
    by_cases has : 1 ∈ B
    · obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem has
      refine ⟨1 ::ₘ 0, Multiset.cons_le_cons _ (Multiset.zero_le _), ?_, ?_⟩
      · simp [mass]
      · exact (target_cap _).trans (by norm_num [mass])
    by_cases hc : ∀ n, 2 ≤ n → B.count n ≤ block n-1
    · have hr : ∀ n ∈ B, 2 ≤ n ∧ n ≤ 14 := by
        intro n hn
        have := hB n hn
        have hne : n ≠ 1 := by intro he; exact has (he ▸ hn)
        omega
      simpa using check_sound (by decide : 2 ≤ 2) valid_empty hr hc
        (show B.count 2 ≤ 1 from hc 2 le_rfl) checked
    push Not at hc
    obtain ⟨n, hn, hh⟩ := hc
    have hp : n ∈ B := Multiset.count_pos.mp (by omega)
    obtain ⟨hblock, hq1, hq2, hmass⟩ := compressible n hn (hB n hp).2
    have hrep : Multiset.replicate (block n) n ≤ B := Multiset.le_count_iff_replicate_le.mp
      (by omega)
    obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp hrep
    refine unpack hmass (ih _ ?_ ?_)
    · rw [Multiset.card_add, Multiset.card_replicate] at h
      rw [Multiset.card_cons]; omega
    · intro m hm
      rcases Multiset.mem_cons.mp hm with hm | hm
      · exact hm ▸ ⟨hq1, hq2⟩
      · exact hB m (Multiset.mem_add.mpr (Or.inr hm))

private theorem target_add (x y : ℝ) (hy : 0 ≤ y) :
    target (x+y) ≤ target x + y := by
  have move (a b : ℝ) : min a (b+y) ≤ min a b + y := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact min_le_right _ _
  have h : min (5/6) x ≤ target x ∧ min (13/15) (x-1/3) ≤ target x ∧
      min (9/10) (x-1/2) ≤ target x ∧ min (14/15) (x-2/3) ≤ target x := by
    simpa only [target, max_le_iff] using le_refl (target x)
  change max (min (5/6) (x+y)) (max (min (13/15) ((x+y)-1/3))
    (max (min (9/10) ((x+y)-1/2)) (min (14/15) ((x+y)-2/3)))) ≤ target x + y
  rw [add_sub_right_comm, add_sub_right_comm, add_sub_right_comm]
  exact max_le (le_trans (move _ _) (by linarith [h.1]))
    (max_le (le_trans (move _ _) (by linarith [h.2.1]))
      (max_le (le_trans (move _ _) (by linarith [h.2.2.1]))
        (le_trans (move _ _) (by linarith [h.2.2.2]))))

private theorem target_mono : Monotone target := by
  intro x y h
  unfold target
  exact max_le_max (min_le_min le_rfl h)
    (max_le_max (min_le_min le_rfl (by linarith))
      (max_le_max (min_le_min le_rfl (by linarith))
        (min_le_min le_rfl (by linarith))))

private theorem target_lip (x y : ℝ) (h : x ≤ y) : target y - target x ≤ y-x := by
  have hh := target_add x (y-x) (by linarith)
  rw [show x+(y-x)=y by linarith] at hh
  linarith

private theorem enough_cons {A : Multiset ℕ} (h : Enough A)
    {n : ℕ} (hn : 15 ≤ n) : Enough (n ::ₘ A) := by
  obtain ⟨S,hS,h1,ht⟩ := h
  by_cases high : (14:ℝ)/15 ≤ mass S
  · exact ⟨S, hS.trans (Multiset.le_cons_self _ _), h1, (target_cap _).trans high⟩
  have hlo : (15:ℝ) ≤ n := by exact_mod_cast hn
  have hhi : (1:ℝ)/n ≤ 1/15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlo
  refine ⟨n ::ₘ S, Multiset.cons_le_cons n hS, ?_, ?_⟩
  · rw [mass_cons]
    linarith
  · rw [mass_cons, mass_cons, add_comm ((1:ℝ)/n) (mass A)]
    exact (target_add _ _ (by positivity)).trans (by linarith)

private theorem add_tail {A R : Multiset ℕ} (hA : Enough A) (hR : ∀ n ∈ R, 15 ≤ n) :
    Enough (A+R) := by
  induction R using Multiset.induction with
  | empty => simpa
  | cons n R ih =>
    rw [Multiset.add_cons]
    exact enough_cons (ih (fun m hm => hR _ (Multiset.mem_cons_of_mem hm)))
      (hR n (Multiset.mem_cons_self _ _))

/-- The bound applies to every positive multiset, with no size or multiplicity cap. -/
theorem universal (A : Multiset ℕ) (hA : ∀ n ∈ A, 1 ≤ n) :
    ∃ S ≤ A, mass S ≤ 1 ∧ target (mass A) ≤ mass S := by
  change Enough A
  let p : ℕ → Prop := fun n => n ≤ 14
  let _ : DecidablePred p := fun n => Nat.decLe n 14
  rw [← Multiset.filter_add_not p A]
  refine add_tail (core _ ?_) ?_
  · intro n hn
    obtain ⟨ha,hp⟩ := Multiset.mem_filter.mp hn
    exact ⟨hA n ha,hp⟩
  · intro n hn
    have := (Multiset.mem_filter.mp hn).2
    exact Nat.lt_of_not_ge this

theorem upper (A : Multiset ℕ) (hA : ∀ n ∈ A, 1 ≤ n) (K : ℝ) (hK : K < mass A) :
    ∃ S ≤ A, mass S ≤ 1 ∧ target K ≤ mass S := by
  obtain ⟨S,hS,h1,ht⟩ := universal A hA
  exact ⟨S, hS, h1, (target_mono hK.le).trans ht⟩

/-! Sharp examples of arbitrarily large cardinality. -/

/-- A rational in any prescribed positive interval, with arbitrarily large numerator. -/
private theorem sharpRational (a b : ℝ) (n : ℕ) (hab : a < b) (hb : 0 < b) :
    ∃ k m : ℕ, n ≤ k ∧ 0 < m ∧ a < (k : ℝ) / m ∧ (k : ℝ) / m < b := by
  let c := max a 0
  have hc : 0 ≤ c := le_max_right _ _
  have hcb : 0 < b - c := sub_pos.mpr (max_lt hab hb)
  obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) + 1) / (b - c))
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hscale := (div_lt_iff₀ hcb).mp hm
  have hlow := Nat.floor_le (mul_nonneg hc hmpos.le)
  have hhigh := Nat.lt_floor_add_one (c * (m : ℝ))
  have hac := mul_le_mul_of_nonneg_right (show a ≤ c from le_max_left _ _) hmpos.le
  refine ⟨⌊c * (m : ℝ)⌋₊ + n + 1, m, by omega, by exact_mod_cast hmpos, ?_, ?_⟩
  · apply (lt_div_iff₀ hmpos).mpr
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · apply (div_lt_iff₀ hmpos).mpr
    push_cast
    linarith

private theorem sharpSplit {S A B : Multiset ℕ} (h : S ≤ A + B) :
    ∃ T ≤ A, ∃ U ≤ B, S = T + U :=
  ⟨S - B, Multiset.sub_le_iff_le_add.mpr h, S ∩ B, Multiset.inter_le_right,
   (Multiset.sub_add_inter S B).symm⟩

private theorem sharpMassRep (n m : ℕ) : mass (Multiset.replicate n m) = (n : ℝ) / m := by
  simp [mass, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, div_eq_mul_inv]

/-- The core has one half, two thirds and e fifths. -/
private def sharpCore (e : ℕ) : Multiset ℕ :=
  (Multiset.replicate 1 2 + Multiset.replicate 2 3) + Multiset.replicate e 5

private theorem sharpCorePos (e d : ℕ) (hd : d ∈ sharpCore e) : 0 < d := by
  simp only [sharpCore, Multiset.mem_add, Multiset.mem_replicate] at hd
  omega

private theorem sharpCoreMass (e : ℕ) : mass (sharpCore e) = 7/6 + (e : ℝ)/5 := by
  simp only [sharpCore, mass_add, sharpMassRep]
  norm_num

/-- All feasible core subsums are bounded by inspecting their numerators over 30. -/
private theorem sharpCoreBound (e : ℕ) (he : e ≤ 4) (S : Multiset ℕ)
    (hS : S ≤ sharpCore e) (h1 : mass S ≤ 1) :
    mass S ≤ (25 + (min e 3 : ℕ) : ℝ) / 30 := by
  obtain ⟨T, hT, U, hU, rfl⟩ := sharpSplit hS
  obtain ⟨V, hV, W, hW, rfl⟩ := sharpSplit hT
  obtain ⟨i, hi, rfl⟩ := Multiset.le_replicate_iff.mp hV
  obtain ⟨j, hj, rfl⟩ := Multiset.le_replicate_iff.mp hW
  obtain ⟨k, hk, rfl⟩ := Multiset.le_replicate_iff.mp hU
  simp only [mass_add, sharpMassRep] at h1 ⊢
  norm_num at h1 ⊢
  have hreal : (15 : ℝ)*i + 10*j + 6*k ≤ 30 := by linarith
  have hnat : 15*i + 10*j + 6*k ≤ 30 := by exact_mod_cast hreal
  have hnat' : 15*i + 10*j + 6*k ≤ 25 + min e 3 := by
    interval_cases i <;> interval_cases j <;> omega
  have hreal' : (15 : ℝ)*i + 10*j + 6*k ≤ 25 + min (e : ℝ) 3 := by exact_mod_cast hnat'
  linarith

/-- Extend a finite obstruction by adding a tail of equal small unit fractions. -/
private theorem sharpExtend (C : Multiset ℕ) (c K t : ℝ) (n : ℕ)
    (hC : ∀ d ∈ C, 0 < d)
    (hbest : ∀ S : Multiset ℕ, S ≤ C → mass S ≤ 1 → mass S ≤ c)
    (hc : c < t) (hgap : K - mass C < t - c) :
    ∃ A : Multiset ℕ, (∀ d ∈ A, 0 < d) ∧ n ≤ A.card ∧ K < mass A ∧
      ∀ S : Multiset ℕ, S ≤ A → mass S ≤ 1 → mass S < t := by
  obtain ⟨k, m, hk, hm, hlo, hhi⟩ :=
    sharpRational (K - mass C) (t - c) n hgap (sub_pos.mpr hc)
  refine ⟨C + Multiset.replicate k m, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases Multiset.mem_add.mp hd with hd | hd
    · exact hC d hd
    · rwa [(Multiset.mem_replicate.mp hd).2]
  · rw [Multiset.card_add, Multiset.card_replicate]
    omega
  · rw [mass_add, sharpMassRep]
    linarith
  · intro S hS h1
    obtain ⟨T, hT, U, hU, rfl⟩ := sharpSplit hS
    obtain ⟨j, hj, rfl⟩ := Multiset.le_replicate_iff.mp hU
    rw [mass_add, sharpMassRep] at h1 ⊢
    have hu : 0 ≤ (j : ℝ) / m := by positivity
    have hbound : (j : ℝ) / m ≤ (k : ℝ) / m :=
      div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    have hcore := hbest T hT (by linarith)
    linarith

private theorem sharpAt (e : ℕ) (K t : ℝ) (n : ℕ) (he : e ≤ 4)
    (hc : (25 + (min e 3 : ℕ) : ℝ) / 30 < t)
    (hgap : K - (7/6 + (e : ℝ)/5) < t - (25 + (min e 3 : ℕ) : ℝ) / 30) :
    ∃ A : Multiset ℕ, (∀ d ∈ A, 0 < d) ∧ n ≤ A.card ∧ K < mass A ∧
      ∀ S : Multiset ℕ, S ≤ A → mass S ≤ 1 → mass S < t := by
  apply sharpExtend (sharpCore e) _ K t n (sharpCorePos e) (sharpCoreBound e he) hc
  rwa [sharpCoreMass]

/-- Every strictly higher proposed threshold fails on arbitrarily large multisets. -/
theorem sharpness (K t : ℝ) (n : ℕ) (hK : 1 ≤ K) (hK' : K ≤ 59/30) (ht : target K < t) :
    ∃ A : Multiset ℕ, (∀ d ∈ A, 0 < d) ∧ n ≤ A.card ∧ K < mass A ∧
      ∀ S : Multiset ℕ, S ≤ A → mass S ≤ 1 → mass S < t := by
  simp only [target, max_lt_iff] at ht
  rcases ht with ⟨h0, h1, h2, h3⟩
  by_cases h : K ≤ 6/5
  · rw [min_eq_left (by linarith)] at h0
    rw [min_eq_right (by linarith)] at h1
    apply sharpAt 0 K t n (by decide) <;> norm_num <;> linarith
  by_cases h' : K ≤ 7/5
  · rw [min_eq_left (by linarith)] at h1
    rw [min_eq_right (by linarith)] at h2
    apply sharpAt 1 K t n (by decide) <;> norm_num <;> linarith
  by_cases h'' : K ≤ 8/5
  · rw [min_eq_left (by linarith)] at h2
    rw [min_eq_right (by linarith)] at h3
    apply sharpAt 2 K t n (by decide) <;> norm_num <;> linarith
  · rw [min_eq_left (by linarith)] at h3
    apply sharpAt 4 K t n (by decide) <;> norm_num <;> linarith

/-- There are at most D possible small denominators. A large multiset containing
only small denominators has d copies of some d, hence a subsum equal to one. -/
private theorem strictDichotomy (D : ℕ) (A : Multiset ℕ)
    (hA : ∀ d ∈ A, 0 < d) (hn : D * D < A.card) :
    (∃ d ∈ A, D ≤ d) ∨ ∃ S : Multiset ℕ, S ≤ A ∧ mass S = 1 := by
  by_cases hx : ∃ d ∈ A, D ≤ d
  · exact Or.inl hx
  right
  have hrange : ∀ d ∈ A, d ∈ Finset.range D := by
    intro d hd
    exact Finset.mem_range.mpr (lt_of_not_ge (fun h => hx ⟨d, hd, h⟩))
  obtain ⟨d, hd, hcount⟩ : ∃ d ∈ Finset.range D, D < A.count d := by
    by_contra! hcount
    have hsum : ∑ d ∈ Finset.range D, A.count d ≤ ∑ _d ∈ Finset.range D, D :=
      Finset.sum_le_sum hcount
    rw [Multiset.sum_count_eq_card hrange] at hsum
    exact (not_le_of_gt hn) (by simpa using hsum)
  have hdpos : 0 < d := hA d (Multiset.count_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcount))
  refine ⟨Multiset.replicate d d, Multiset.le_count_iff_replicate_le.mp ?_, ?_⟩
  · exact (Finset.mem_range.mp hd).le.trans hcount.le
  · have hd0 : (d : ℝ) ≠ 0 := by positivity
    simp [mass, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, hd0]

/-- If a weak bound holds at the actual mass, its threshold is attained strictly
for sufficiently large multisets whose mass strictly exceeds the parameter K. -/
theorem strictUpgrade (f : ℝ → ℝ) (D : ℕ) (hD : 0 < D)
    (hcap : ∀ x, f x ≤ 1 - (1:ℝ) / D) (hmono : Monotone f)
    (hlip : ∀ x y, x ≤ y → f y - f x ≤ y - x)
    (hweak : ∀ A : Multiset ℕ, (∀ d ∈ A, 0 < d) →
      ∃ S : Multiset ℕ, S ≤ A ∧ f (mass A) ≤ mass S ∧ mass S ≤ 1)
    (K : ℝ) (A : Multiset ℕ) (hA : ∀ d ∈ A, 0 < d)
    (hn : D * D < A.card) (hK : K < mass A) :
    ∃ S : Multiset ℕ, S ≤ A ∧ f K < mass S ∧ mass S ≤ 1 := by
  have hfk := hcap K
  rcases strictDichotomy D A hA hn with ⟨d, hd, hDd⟩ | ⟨S, hS, he⟩
  · have hdpos := hA d hd
    have hq : (0 : ℝ) < 1 / d := by positivity
    have hqD : (1 : ℝ) / d ≤ 1 / D :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hDd)
    have hremove : A.erase d ≤ A := Multiset.erase_le d A
    have hmass : (1 : ℝ) / d + mass (A.erase d) = mass A := by
      rw [← mass_cons, Multiset.cons_erase hd]
    obtain ⟨S, hS, hlo, hhi⟩ :=
      hweak (A.erase d) (fun e he => hA e (Multiset.mem_of_le hremove he))
    by_cases hdone : f K < mass S
    · exact ⟨S, hS.trans hremove, hdone, hhi⟩
    refine ⟨d ::ₘ S, (Multiset.cons_le_cons d hS).trans_eq (Multiset.cons_erase hd), ?_, ?_⟩
    · rw [mass_cons]
      rcases le_total (mass (A.erase d)) K with h | h
      · linarith [hlip _ _ h]
      · linarith [hmono h]
    · rw [mass_cons]
      linarith
  · have hq : (0 : ℝ) < 1 / D := by positivity
    exact ⟨S, hS, by linarith, he.le⟩

/-- The threshold t works in the open interval (t,1] for every sufficiently
large positive multiset of mass greater than K. -/
def strictThreshold (K t : ℝ) : Prop :=
  ∃ n : ℕ, ∀ A : Multiset ℕ, (∀ d ∈ A, 0 < d) → n ≤ A.card → K < mass A →
    ∃ S : Multiset ℕ, S ≤ A ∧ t < mass S ∧ mass S ≤ 1

/-- Admissibility uses the strict left endpoint from Erdős problem 312. -/
def admissible (K ε : ℝ) : Prop := strictThreshold K (1-ε)

/-- An explicit size cutoff for the strict inequality. -/
theorem strict_upper (K : ℝ) (A : Multiset ℕ) (hA : ∀ d ∈ A, 0 < d)
    (hn : 226 ≤ A.card) (hK : K < mass A) :
    ∃ S : Multiset ℕ, S ≤ A ∧ target K < mass S ∧ mass S ≤ 1 := by
  refine strictUpgrade target 15 (by decide) ?_ target_mono target_lip ?_ K A hA hn hK
  · intro x
    exact (target_cap _).trans (by norm_num)
  · intro B hB
    obtain ⟨S,hS,h1,ht⟩ := universal B hB
    exact ⟨S,hS,ht,h1⟩

/-- Exact characterization of every admissible error over the stated range.
In particular, the endpoint really is admitted. -/
theorem epsilon_exact (K ε : ℝ) (hK : 1 ≤ K) (hK' : K ≤ 59/30) :
    admissible K ε ↔ 1 - target K ≤ ε := by
  constructor
  · rintro ⟨n, hn⟩
    by_contra! h
    obtain ⟨A,hA,hcard,hbig,hbad⟩ := sharpness K (1-ε) n hK hK' (by linarith)
    obtain ⟨S,hS,hl,hu⟩ := hn A hA hcard hbig
    exact (hbad S hS hu).not_ge hl.le
  · intro h
    refine ⟨226, ?_⟩
    intro A hA hcard hbig
    obtain ⟨S,hS,hl,hu⟩ := strict_upper K A hA hcard hbig
    exact ⟨S,hS,by linarith,hu⟩

#print axioms epsilon_exact

/-! Sharp exponential coefficient on the exact interval. -/

noncomputable def coefficient : ℝ := (30/59) * Real.log 15

theorem coefficient_pos : 0 < coefficient :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

private theorem endpoint (n : ℕ) (b : ℝ) (hb : 0 < b) (h : (15:ℝ)^n ≤ b^59) :
    1/b ≤ Real.exp (-(coefficient*(n/30))) := by
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hh
  norm_num at hh
  rw [one_div, ← Real.log_le_iff_le_exp (by positivity), Real.log_inv]
  unfold coefficient
  linarith

private theorem between (x a v : ℝ) (hv : v ≤ 1) (hs : coefficient*(1-v) ≤ 1)
    (h : 1-v ≤ Real.exp (-(coefficient*a))) :
    1 - max v (v + (x-a)) ≤ Real.exp (-(coefficient*x)) := by
  rcases le_total x a with hxa | hxa
  · have hm := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hxa coefficient_pos.le))
    exact le_trans (sub_le_sub_left (le_max_left _ _) _) (h.trans hm)
  · let z := -(coefficient*(x-a))
    have hz : -(coefficient*x) = -(coefficient*a) + z := by dsimp [z]; ring
    rw [hz, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos z).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (by linarith))
    have hi := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hxa)
    rw [max_eq_right (by linarith)]
    dsimp [z]
    linarith

private theorem coefficient_bound (K : ℝ) (hl : 1 ≤ K) (hr : K ≤ 59/30) :
    1-target K ≤ Real.exp (-(coefficient*K)) := by
  have h0 := endpoint 35 6 (by norm_num) (by norm_num)
  have h1 := endpoint 41 (15/2) (by norm_num) (by norm_num)
  have h2 := endpoint 47 10 (by norm_num) (by norm_num)
  have h3 := endpoint 59 15 (by norm_num) (by norm_num)
  norm_num at h0 h1 h2 h3
  have hc : coefficient ≤ 6 := by
    have hh := Real.log_le_log (by positivity : 0 < (15:ℝ)^35)
      (by norm_num : (15:ℝ)^35 ≤ 6^59)
    rw [Real.log_pow, Real.log_pow] at hh
    norm_num at hh
    unfold coefficient
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  have hs : (5:ℝ)/6 ≤ target K ∧ min (13/15) (K-1/3) ≤ target K ∧
      min (9/10) (K-1/2) ≤ target K ∧ min (14/15) (K-2/3) ≤ target K := by
    have he : min (5/6) K = 5/6 := min_eq_left (by linarith)
    simpa only [target, he, max_le_iff] using le_refl (target K)
  obtain ⟨ha,hb,hc',hd⟩ := hs
  by_cases hk : K ≤ 6/5
  · rw [min_eq_right (by linarith)] at hb
    refine le_trans ?_ (between K (7/6) (5/6) (by norm_num) (by linarith) (by linarith))
    exact sub_le_sub_left (max_le ha (by linarith)) _
  rw [min_eq_left (by linarith)] at hb
  by_cases hk' : K ≤ 7/5
  · rw [min_eq_right (by linarith)] at hc'
    refine le_trans ?_ (between K (41/30) (13/15) (by norm_num) (by linarith) (by linarith))
    exact sub_le_sub_left (max_le hb (by linarith)) _
  rw [min_eq_left (by linarith)] at hc'
  by_cases hk'' : K ≤ 8/5
  · rw [min_eq_right (by linarith)] at hd
    refine le_trans ?_ (between K (47/30) (9/10) (by norm_num) (by linarith) (by linarith))
    exact sub_le_sub_left (max_le hc' (by linarith)) _
  rw [min_eq_left (by linarith)] at hd
  refine le_trans ?_ (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hr coefficient_pos.le)))
  linarith

/-- The largest coefficient on this whole interval is (30/59)log 15. -/
theorem sharp_coefficient (c : ℝ) :
    (∀ K : ℝ, 1 < K → K ≤ 59/30 → admissible K (Real.exp (-(c*K)))) ↔
      c ≤ coefficient := by
  constructor
  · intro h
    have hh := (epsilon_exact _ _ (by norm_num : (1:ℝ) ≤ 59/30) le_rfl).mp
      (h _ (by norm_num) le_rfl)
    norm_num [target] at hh
    have hh' : (15:ℝ)⁻¹ ≤ Real.exp (-(c * (59/30))) := by linarith
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_inv] at hh'
    unfold coefficient
    linarith
  · intro hc K hl hr
    exact (epsilon_exact K _ hl.le hr).mpr <| (coefficient_bound K hl.le hr).trans
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (by linarith))))

#print axioms sharp_coefficient

/-! A finite criterion for all real thresholds and an explicit general formula. -/

/-- This finite universe has d-1 copies of each denominator 1 ≤ d < D. -/
def coreUniverse : ℕ → Multiset ℕ
  | 0 => 0
  | D+1 => coreUniverse D + Multiset.replicate (D-1) D

theorem coreCount (D d : ℕ) :
    (coreUniverse D).count d = if d < D then d - 1 else 0 := by
  induction D with
  | zero => simp [coreUniverse]
  | succ D ih =>
    rw [coreUniverse, Multiset.count_add, ih, Multiset.count_replicate]
    split_ifs <;> omega

private theorem corePositive (D : ℕ) (C : Multiset ℕ) (hC : C ≤ coreUniverse D) :
    ∀ d ∈ C, 0 < d := by
  intro d hd
  have hc := Multiset.count_pos.mpr (Multiset.mem_of_le hC hd)
  rw [coreCount] at hc
  split_ifs at hc <;> omega

/-- The maximum feasible reciprocal subsum exists, including for the empty core. -/
private theorem coreMaxExists (C : Multiset ℕ) :
    ∃ S : Multiset ℕ, S ≤ C ∧ mass S ≤ 1 ∧
      ∀ T : Multiset ℕ, T ≤ C → mass T ≤ 1 → mass T ≤ mass S := by
  classical
  let F := C.powerset.toFinset.filter (fun S => mass S ≤ 1)
  have hmem (S : Multiset ℕ) : S ∈ F ↔ S ≤ C ∧ mass S ≤ 1 := by
    simp [F, Multiset.mem_powerset]
  have h0 : F.Nonempty := ⟨0, (hmem 0).mpr ⟨Multiset.zero_le _, by simp [mass]⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image F mass h0
  exact ⟨S, ((hmem S).mp hS).1, ((hmem S).mp hS).2,
    fun T hT h1 => hmax T ((hmem T).mpr ⟨hT, h1⟩)⟩

/-- Only the finitely many submultisets of the universe need be checked. -/
def coreTest (D : ℕ) (K t : ℝ) : Prop :=
  ∀ C : Multiset ℕ, C ≤ coreUniverse D →
    ∃ S : Multiset ℕ, S ≤ C ∧ min t (mass C + t - K) ≤ mass S ∧ mass S ≤ 1

theorem thresholdImpliesCoreTest (D : ℕ) (K t : ℝ) (h : strictThreshold K t) :
    coreTest D K t := by
  obtain ⟨n, hn⟩ := h
  intro C hC
  obtain ⟨S, hS, hs1, hmax⟩ := coreMaxExists C
  refine ⟨S, hS, ?_, hs1⟩
  by_contra! hbad
  obtain ⟨hlo, hhi⟩ := lt_min_iff.mp hbad
  obtain ⟨A, hA, hcard, hK, hsmall⟩ :=
    sharpExtend C (mass S) K t n (corePositive D C hC) hmax hlo (by linarith)
  obtain ⟨T, hT, ht, ht1⟩ := hn A hA hcard hK
  exact (not_lt_of_ge ht.le) (hsmall T hT ht1)

/-- Removing one term of size at most 1-t reduces the desired weak bound by at
most the amount removed. Repeated denominators can also give an exact sum. -/
private theorem coreWeakBound (D : ℕ) (K t : ℝ) (hD : 0 < D)
    (ht : t ≤ 1 - (1:ℝ)/D) (h : coreTest D K t) (A : Multiset ℕ)
    (hA : ∀ d ∈ A, 0 < d) :
    ∃ S : Multiset ℕ, S ≤ A ∧ min t (mass A + t - K) ≤ mass S ∧ mass S ≤ 1 := by
  induction A using Multiset.strongInductionOn with
  | _ A ih =>
    by_cases hlarge : ∃ d ∈ A, D ≤ d
    · obtain ⟨d, hd, hDd⟩ := hlarge
      have hq : (1:ℝ) / d ≤ 1 / D :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hDd)
      have herase : A.erase d < A := lt_of_le_of_ne (Multiset.erase_le d A)
        (fun he => (Multiset.card_erase_lt_of_mem hd).ne (congrArg Multiset.card he))
      have hmass : (1 : ℝ) / d + mass (A.erase d) = mass A := by
        rw [← mass_cons, Multiset.cons_erase hd]
      obtain ⟨S, hS, hlo, hhi⟩ :=
        ih (A.erase d) herase (fun e he => hA e (Multiset.mem_of_le herase.le he))
      rcases le_total t (mass S) with hdone | hneed
      · exact ⟨S, hS.trans herase.le, (min_le_left _ _).trans hdone, hhi⟩
      rcases min_le_iff.mp hlo with hdone | hmore
      · exact ⟨S, hS.trans herase.le, (min_le_left _ _).trans hdone, hhi⟩
      refine ⟨d ::ₘ S, (Multiset.cons_le_cons d hS).trans_eq (Multiset.cons_erase hd), ?_, ?_⟩
      · rw [mass_cons]
        exact (min_le_right _ _).trans (by linarith)
      · rw [mass_cons]
        linarith
    by_cases hmany : ∃ d ∈ A, d ≤ A.count d
    · obtain ⟨d, hd, hc⟩ := hmany
      have hdp := hA d hd
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hu : mass (Multiset.replicate d d) = 1 := by rw [sharpMassRep, div_self hd0]
      refine ⟨Multiset.replicate d d, Multiset.le_count_iff_replicate_le.mp hc, ?_, hu.le⟩
      exact (min_le_left _ _).trans (by linarith [show (0:ℝ) < 1 / D by positivity])
    apply h A
    refine Multiset.le_iff_count.mpr fun d => ?_
    rw [coreCount]
    by_cases hd : d ∈ A
    · rw [ite_eq_left (lt_of_not_ge (fun h => hlarge ⟨d, hd, h⟩))]
      have hlt : A.count d < d := lt_of_not_ge (fun h => hmany ⟨d, hd, h⟩)
      omega
    · simp [Multiset.count_eq_zero_of_notMem hd]

theorem finiteCriterion (D : ℕ) (K t : ℝ) (hD : 0 < D) (ht : t ≤ 1 - (1:ℝ)/D) :
    strictThreshold K t ↔ coreTest D K t := by
  refine ⟨thresholdImpliesCoreTest D K t, ?_⟩
  intro h
  let f := fun x : ℝ => min t (x + t - K)
  have hcap : ∀ x, f x ≤ 1 - (1:ℝ) / D := fun x => (min_le_left _ _).trans ht
  have hmono : Monotone f := fun x y hxy =>
    min_le_min le_rfl (by linarith)
  have hlip : ∀ x y, x ≤ y → f y - f x ≤ y - x := by
    intro x y hxy
    dsimp [f]
    rw [min_def, min_def]
    split_ifs <;> linarith
  refine ⟨D*D+1, fun A hA hn hK => ?_⟩
  have hfk : f K = t := by simp [f]
  rw [← hfk]
  exact strictUpgrade f D hD hcap hmono hlip (coreWeakBound D K t hD ht h)
    K A hA hn hK

#print axioms finiteCriterion

/-! A single finite envelope gives the sharp answer on every bounded interval. -/

/-- Largest feasible subsum of a fixed core. -/
noncomputable def bestMass (C : Multiset ℕ) : ℝ := mass (coreMaxExists C).choose

private theorem coreNonempty (D : ℕ) :
    (coreUniverse D).powerset.toFinset.Nonempty :=
  ⟨0, Multiset.mem_toFinset.mpr (Multiset.zero_mem_powerset _)⟩

/-- Finite minimum of functions that are constant up to the mass of the
corresponding core and have slope one thereafter. -/
noncomputable def coreEnvelope (D : ℕ) (K : ℝ) : ℝ :=
  (coreUniverse D).powerset.toFinset.inf' (coreNonempty D)
    (fun C => max (bestMass C) (bestMass C + K - mass C))

theorem coreTestIffEnvelope (D : ℕ) (K t : ℝ) :
    coreTest D K t ↔ t ≤ coreEnvelope D K := by
  unfold coreEnvelope
  rw [Finset.le_inf'_iff]
  simp only [Multiset.mem_toFinset, Multiset.mem_powerset]
  constructor
  · intro h C hC
    obtain ⟨S, hS, hlo, hhi⟩ := h C hC
    have hbest : mass S ≤ bestMass C := (coreMaxExists C).choose_spec.2.2 S hS hhi
    rw [le_max_iff]
    rcases min_le_iff.mp hlo with h | h
    · exact Or.inl (h.trans hbest)
    · exact Or.inr (by linarith)
  · intro h C hC
    have hs := (coreMaxExists C).choose_spec
    refine ⟨(coreMaxExists C).choose, hs.1, ?_, hs.2.1⟩
    change min t (mass C + t - K) ≤ bestMass C
    rw [min_le_iff]
    rcases le_max_iff.mp (h C hC) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

private theorem coreUniverseMono : Monotone coreUniverse := by
  intro m n hmn
  refine Multiset.le_iff_count.mpr fun d => ?_
  rw [coreCount, coreCount]
  split_ifs <;> omega

/-- Add D copies of 1/(D+1) to a core with common denominator D. No new
subsum is 1. In fact (k+j)D+k ≤ D(D+1) forces k+j ≤ D, hence strict inequality. -/
private theorem coreGridStep (D k j : ℕ) (hD : 0 < D) (hk : k < D) (hj : j ≤ D)
    (h1 : (k : ℝ) / D + (j : ℝ) / (D+1 : ℕ) ≤ 1) :
    ∃ r : ℕ, r < D*(D+1) ∧
      (k : ℝ) / D + (j : ℝ) / (D+1 : ℕ) = (r : ℝ) / (D*(D+1) : ℕ) := by
  have hd : (0 : ℝ) < D := by positivity
  have hnum : (k+j)*D+k ≤ D*(D+1) := by
    have hh : ((k:ℝ)+j)*D+k ≤ (D:ℝ)*(D+1) := by
      push_cast at h1
      field_simp at h1
      linarith
    exact_mod_cast hh
  have hkj : k+j ≤ D := by
    by_contra! h
    have hle := Nat.mul_le_mul_right D (show D+1 ≤ k+j by omega)
    rw [Nat.mul_comm D (D+1)] at hnum
    omega
  refine ⟨(k+j)*D+k, ?_, ?_⟩
  · have hle := Nat.mul_le_mul_right D hkj
    rw [Nat.mul_add D D 1, Nat.mul_one]
    omega
  · push_cast
    field_simp
    ring

/-- Explicit common denominators in the Sylvester construction. -/
def gridDenom : ℕ → ℕ
  | 0 => 1
  | n+1 => gridDenom n * (gridDenom n + 1)

theorem gridDenomPos (n : ℕ) : 0 < gridDenom n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [gridDenom]
    positivity

/-- Each increment D/(D+1) is 1 − 1/D + 1/(D(D+1)), so the masses telescope. -/
private theorem coreGrid (n : ℕ) :
    ∃ C : Multiset ℕ, C ≤ coreUniverse (gridDenom n + 1) ∧
      mass C = (n:ℝ)-1+1/(gridDenom n) ∧
      ∀ S : Multiset ℕ, S ≤ C → mass S ≤ 1 →
        ∃ k : ℕ, k < gridDenom n ∧ mass S = (k:ℝ) / gridDenom n := by
  induction n with
  | zero =>
    refine ⟨0, Multiset.zero_le _, by norm_num [mass, gridDenom], ?_⟩
    intro S hS _
    have hz : S = 0 := le_antisymm hS (Multiset.zero_le _)
    exact ⟨0, by decide, by simp [hz, mass]⟩
  | succ n ih =>
    let D := gridDenom n
    have hD : 0 < D := gridDenomPos n
    obtain ⟨C, hC, hmass, hgrid⟩ := ih
    rw [gridDenom]
    refine ⟨C + Multiset.replicate D (D+1), ?_, ?_, ?_⟩
    · have hbig : D+1+1 ≤ D*(D+1)+1 := by nlinarith
      apply le_trans _ (coreUniverseMono hbig)
      rw [coreUniverse, Nat.add_sub_cancel]
      exact Multiset.add_le_add_right hC
    · rw [mass_add, sharpMassRep, hmass]
      change (n:ℝ)-1+1/D + (D:ℝ)/(D+1 : ℕ) = ((n+1 : ℕ):ℝ)-1+1/(D*(D+1) : ℕ)
      push_cast
      have hd : (0:ℝ) < D := by positivity
      field_simp
      ring
    · intro S hS h1
      obtain ⟨T, hT, U, hU, rfl⟩ := sharpSplit hS
      obtain ⟨j, hj, rfl⟩ := Multiset.le_replicate_iff.mp hU
      rw [mass_add, sharpMassRep] at h1 ⊢
      have hq : (0:ℝ) ≤ (j:ℝ) / (D+1 : ℕ) := by positivity
      obtain ⟨k, hk, he⟩ := hgrid T hT (by linarith)
      rw [he] at h1 ⊢
      exact coreGridStep D k j hD hk hj h1

/-- A single finite envelope is exact for every K up to the displayed value. -/
theorem explicitProfile (n : ℕ) (K t : ℝ)
    (hK : K ≤ (n:ℝ) - 1 + 1 / gridDenom n) :
    strictThreshold K t ↔ t ≤ coreEnvelope (gridDenom n + 1) K := by
  let D := gridDenom n
  have hD : 0 < D := gridDenomPos n
  obtain ⟨C, hC, hmass, hgrid⟩ := coreGrid n
  have hmassK : K ≤ mass C := hmass.symm ▸ hK
  rw [← coreTestIffEnvelope]
  refine ⟨thresholdImpliesCoreTest _ _ _, ?_⟩
  intro h
  obtain ⟨S, hS, hlo, hhi⟩ := h C hC
  obtain ⟨k, hk, he⟩ := hgrid S hS hhi
  rw [min_eq_left (by linarith only [hmassK]), he] at hlo
  change t ≤ (k:ℝ)/D at hlo
  have hcap : t ≤ 1 - (1:ℝ) / (D+1 : ℕ) := by
    have hq : (1:ℝ) / (D+1 : ℕ) ≤ 1 / D :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ D)
    have hnum : (k:ℝ) + 1 ≤ D := by exact_mod_cast hk
    have hbound : (k:ℝ) / D + 1 / D ≤ 1 := by
      rw [← add_div, div_le_iff₀ (by positivity : (0:ℝ) < D), one_mul]
      exact hnum
    linarith
  exact (finiteCriterion _ _ _ (Nat.succ_pos D) hcap).mpr h

/-- The full optimal-threshold function on any bounded K interval is a finite
minimum of explicitly specified functions, each having slopes zero and one. -/
theorem compactProfile (B : ℝ) :
    ∃ D : ℕ, 0 < D ∧ ∀ K : ℝ, K ≤ B → ∀ t : ℝ,
      strictThreshold K t ↔ t ≤ coreEnvelope D K := by
  let n := ⌈B+1⌉₊
  have hn : B+1 ≤ (n:ℝ) := Nat.le_ceil _
  have hq : (0:ℝ) ≤ 1 / gridDenom n := by positivity
  exact ⟨gridDenom n + 1, Nat.succ_pos _, fun K hK t =>
    explicitProfile n K t (by linarith)⟩

/-- Exact answer at any K, expressed as a finite minimum. -/
noncomputable def optimalThreshold (K : ℝ) : ℝ :=
  coreEnvelope (gridDenom ⌈K+1⌉₊ + 1) K

theorem optimalThreshold_spec (K t : ℝ) :
    strictThreshold K t ↔ t ≤ optimalThreshold K := by
  apply explicitProfile
  have hn : K+1 ≤ (⌈K+1⌉₊:ℝ) := Nat.le_ceil _
  have hq : (0:ℝ) ≤ 1 / gridDenom ⌈K+1⌉₊ := by positivity
  linarith

#print axioms explicitProfile
#print axioms compactProfile
#print axioms optimalThreshold_spec

/-- For every K the original minimum exists and is specified by a finite formula. -/
theorem epsilon_general (K ε : ℝ) :
    admissible K ε ↔ 1 - optimalThreshold K ≤ ε := by
  rw [admissible, optimalThreshold_spec]
  constructor <;> intro h <;> linarith

#print axioms epsilon_general

end Erdos312
