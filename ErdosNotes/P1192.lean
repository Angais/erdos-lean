import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Three Fourier radii and ordered representations by triples

Theorem `ThreeRadii.unbounded_excess` proves that for any asymptotic basis of
order three, the square sum of the ordered representation function on [0,L)
exceeds 60.02 L by arbitrarily much. Theorem `ThreeRadii.mean_square_triples`
gives the corresponding integer inequality at arbitrarily large cutoffs.
The results with suffix `_sparse` allow an exceptional set having
at most N / 5000000 + K elements in each prefix [0,N).

This is a partial result on Erdős problem 1192. See notes/1192/README.md
for the comparison with C. M. Hong and the remaining existence question.
-/

open Finset Filter ComplexConjugate
open scoped BigOperators Classical
noncomputable section
namespace ThreeRadii

/-! Finite Fourier averages. We evaluate polynomials only at roots of unity of order
larger than the degrees in all products. -/

def root (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

def av (m : ℕ) (f : ℂ → ℝ) : ℝ := (∑ k ∈ range m, f (root m ^ k)) / m

variable {m : ℕ} {f g : ℂ → ℝ}

lemma av_add : av m (fun z => f z + g z) = av m f + av m g := by
  simp only [av, sum_add_distrib, add_div]

lemma av_sub : av m (fun z => f z - g z) = av m f - av m g := by
  simp only [av, sum_sub_distrib, sub_div]

lemma av_scale (c : ℝ) : av m (fun z => c * f z) = c * av m f := by
  simp only [av, ← Finset.mul_sum, mul_div_assoc]

lemma av_const (c : ℝ) (hm : 0 < m) : av m (fun _ => c) = c := by
  simp [av, ne_of_gt hm, mul_div_cancel_left₀]

lemma av_sum {α : Type*} (s : Finset α) (F : ℂ → α → ℝ) :
    av m (fun z => ∑ i ∈ s, F z i) = ∑ i ∈ s, av m (fun z => F z i) := by
  simp only [av, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_comm]

lemma av_mono (hm : 0 < m) (h : ∀ z, ‖z‖ = 1 → f z ≤ g z) : av m f ≤ av m g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : ‖root m‖ = 1 :=
    (Complex.isPrimitiveRoot_exp m hm.ne').norm'_eq_one hm.ne'
  exact sum_le_sum fun k _ => h _ (by rw [norm_pow, he, one_pow])

lemma osc {i j : ℕ} (hi : i < m) (hj : j < m) :
    av m (fun z => (z^i * conj (z^j)).re) = if i = j then 1 else 0 := by
  have hm : 0 < m := Nat.zero_lt_of_lt hi
  have hr : IsPrimitiveRoot (root m) m := Complex.isPrimitiveRoot_exp _ hm.ne'
  have hu : root m ^ j * conj (root m ^ j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
        hr.norm'_eq_one hm.ne', one_pow, one_pow, Complex.ofReal_one]
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl, ← av_const 1 hm]
    unfold av
    congr 1
    apply sum_congr rfl
    intro k _
    dsimp only
    rw [← pow_mul, Nat.mul_comm, pow_mul, map_pow, ← mul_pow, hu, one_pow,
        Complex.one_re]
  rw [ite_eq_right h]
  let w := root m ^ i * conj (root m ^ j)
  have hn : w ≠ 1 := by
    intro hh
    apply h
    apply hr.pow_inj hi hj
    calc
      _ = root m ^ i * (root m ^ j * conj (root m ^ j)) := by rw [hu, mul_one]
      _ = w * root m ^ j := by unfold w; ring
      _ = _ := by rw [hh, one_mul]
  have hw : w ^ m = 1 := by
    unfold w
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i,
        Nat.mul_comm j, pow_mul, pow_mul, hr.pow_eq_one, one_pow, one_pow, map_one, mul_one]
  have hz : ∑ k ∈ range m, w ^ k = 0 := by rw [geom_sum_eq hn, hw, sub_self, zero_div]
  unfold av
  rw [← Complex.re_sum, show ∑ k ∈ range m, (root m ^ k) ^ i * conj ((root m ^ k) ^ j)
      = ∑ k ∈ range m, w ^ k from ?_, hz, Complex.zero_re, zero_div]
  apply sum_congr rfl
  intro k _
  unfold w
  rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm k i, Nat.mul_comm k j]

def poly {α : Type*} (s : Finset α) (d : α → ℕ) (u : α → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, (u i : ℂ) * z ^ d i

variable {α β : Type*} {s : Finset α} {t : Finset β} {d : α → ℕ} {e : β → ℕ}

lemma poly_mul (u : α → ℝ) (v : β → ℝ) (z : ℂ) :
    poly s d u z * poly t e v z =
    poly (s ×ˢ t) (fun p => d p.1 + e p.2) (fun p => u p.1 * v p.2) z := by
  unfold poly
  rw [sum_product, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Complex.ofReal_mul, pow_add]
  ring

lemma av_inner (hs : ∀ i ∈ s, d i < m) (ht : ∀ j ∈ t, e j < m)
    (u : α → ℝ) (v : β → ℝ) :
    av m (fun z => (poly s d u z * conj (poly t e v z)).re) =
      ∑ i ∈ s, ∑ j ∈ t, if d i = e j then u i * v j else 0 := by
  unfold poly
  simp only [map_sum, sum_mul]
  simp only [mul_sum, Complex.re_sum]
  rw [av_sum]
  apply sum_congr rfl
  intro i hi
  rw [av_sum]
  apply sum_congr rfl
  intro j hj
  have ht' : ∀ z : ℂ,
      ((u i : ℂ) * z ^ d i * conj ((v j : ℂ) * z ^ e j)).re =
      u i * v j * (z ^ d i * conj (z ^ e j)).re := by
    intro z
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
  simp only [ht', av_scale, osc (hs i hi) (ht j hj)]
  split <;> simp

lemma av_poly (hs : ∀ i ∈ s, d i < m) (u : α → ℝ) :
    av m (fun z => ‖poly s d u z‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, if d i = d j then u i * u j else 0 := by
  simpa only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    using av_inner hs hs u u

lemma av_range (_hm : 0 < m) {l : ℕ} (hl : l ≤ m) (u : ℕ → ℝ) :
    av m (fun z => ‖poly (range l) id u z‖ ^ 2) = ∑ i ∈ range l, (u i)^2 := by
  rw [av_poly (d := id) (fun _ hi => lt_of_lt_of_le (mem_range.mp hi) hl)]
  apply sum_congr rfl
  intro i hi
  simp [hi, sq]

lemma projection (hm : 0 < m) (P Q : ℂ → ℂ) (c : ℝ) :
    2 * c * av m (fun z => (P z * conj (Q z)).re) -
      c^2 * av m (fun z => ‖Q z‖^2) ≤ av m (fun z => ‖P z‖^2) := by
  rw [← av_scale, ← av_scale, ← av_sub]
  apply av_mono hm
  intro z _
  have hx := sq_nonneg ((P z).re - c * (Q z).re)
  have hy := sq_nonneg ((P z).im - c * (Q z).im)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  linarith only [hx, hy]

end ThreeRadii

namespace ThreeRadii

/-! Counting triples, with a separate estimate for triples having a repeated entry. -/

def triples (S : Finset ℕ) := S ×ˢ (S ×ˢ S)

def degree (p : ℕ × ℕ × ℕ) := p.1 + (p.2.1 + p.2.2)

def count {α : Type*} (s : Finset α) (d : α → ℕ) (n : ℕ) : ℕ :=
  (s.filter (fun x => d x = n)).card

def coeff (S : Finset ℕ) : ℕ → ℕ := count (triples S) degree

def cut (A : Set ℕ) (L : ℕ) : Finset ℕ :=
  (range L).filter (· ∈ A)

def reps (A : Set ℕ) (n : ℕ) := coeff (cut A (n+1)) n

def support (S : Finset ℕ) (L : ℕ) := ∀ n ∈ S, n < L

def basis (A : Set ℕ) := ∃ K : ℕ, ∀ n, K ≤ n → ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = n

/-- The exceptional set has at most one element in five million on average,
up to an additive constant in the count on each prefix. -/
def sparse (E : Set ℕ) (K : ℕ) :=
  ∀ N : ℕ, 5000000 * ((range N).filter (· ∈ E)).card ≤ N + 5000000*K

/-- All but a sparse exceptional set have a representation. -/
def sparseBasis (A : Set ℕ) :=
  ∃ K : ℕ, ∃ E : Set ℕ, sparse E K ∧
    ∀ n, n ∉ E → ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = n

def basisOn (S : Finset ℕ) (K L : ℕ) :=
  ∃ E : Set ℕ, sparse E K ∧
    ∀ n, n ∉ E → n < L → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = n

lemma basis.sparseBasis {A : Set ℕ} (h : basis A) : sparseBasis A := by
  obtain ⟨K,hK⟩ := h
  have hs (E : Set ℕ) (he : ∀ n ∈ E, n < K) : sparse E K := by
    intro N
    refine Nat.le_trans (Nat.mul_le_mul_left 5000000 ?_) (Nat.le_add_left _ _)
    refine Nat.le_trans (card_le_card (t := range K) ?_) (card_range K).le
    intro n hn
    exact mem_range.mpr (he n (mem_filter.mp hn).2)
  refine ⟨K, {n | n < K}, hs _ (fun n hn => hn), ?_⟩
  intro n hn
  exact hK n (Nat.le_of_not_gt hn)

def mass (S : Finset ℕ) (q : ℝ) : ℝ := ∑ a ∈ S, q^a

variable {α : Type*} {S : Finset ℕ} {K L : ℕ} {q p : ℝ}

lemma deg_lt (hs : support S L) (x : ℕ × ℕ × ℕ) (hx : x ∈ triples S) :
    degree x < 3*L := by
  simp only [triples, mem_product] at hx
  have ha := hs _ hx.1
  have hb := hs _ hx.2.1
  have hc := hs _ hx.2.2
  unfold degree
  omega

lemma coeff_le_reps (A : Set ℕ) (L n : ℕ) :
    coeff (cut A L) n ≤ reps A n := by
  unfold reps coeff count
  apply card_le_card
  intro x hx
  obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨?_, he⟩
  obtain ⟨ha, hbc⟩ := Finset.mem_product.mp hx'
  obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
  unfold degree at he
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), (Finset.mem_filter.mp ha).2⟩
  · exact Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), (Finset.mem_filter.mp hb).2⟩
  · exact Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), (Finset.mem_filter.mp hc).2⟩

lemma mass_nonneg (S : Finset ℕ) (hq : 0 ≤ q) : 0 ≤ mass S q :=
  sum_nonneg fun _ _ => pow_nonneg hq _

lemma mass_mono (S : Finset ℕ) (hp : 0 ≤ p) (h : p ≤ q) : mass S p ≤ mass S q :=
  sum_le_sum fun _ _ => pow_le_pow_left₀ hp h _

lemma count_as_sum (s : Finset α) (d : α → ℕ) (n : ℕ) :
    (count s d n : ℝ) = ∑ x ∈ s, if d x = n then (1:ℝ) else 0 := by
  simp only [count, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]

lemma by_degree (s : Finset α) (d : α → ℕ)
    (hd : ∀ x ∈ s, d x < L) (u : ℕ → ℝ) :
    ∑ n ∈ range L, (count s d n : ℝ) * u n = ∑ x ∈ s, u (d x) := by
  simp only [count_as_sum, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp [hd x hx]

lemma by_degree_le (s : Finset α) (d : α → ℕ) (L : ℕ) (u : ℕ → ℝ)
    (hu : ∀ n, 0 ≤ u n) :
    ∑ n ∈ range L, (count s d n : ℝ) * u n ≤ ∑ x ∈ s, u (d x) := by
  simp only [count_as_sum, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact hu _

lemma cube_mass (S : Finset ℕ) (q : ℝ) :
    ∑ x ∈ triples S, q ^ degree x = mass S q ^ 3 := by
  rw [show mass S q ^ 3 = mass S q * (mass S q * mass S q) by ring]
  simp only [mass, triples, degree, sum_product, pow_add, sum_mul]
  simp only [mul_sum]

lemma repeated_mass (S : Finset ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∑ x ∈ S ×ˢ S, q ^ (x.1 + x.1 + x.2) ≤ mass S q ^ 2 := by
  calc
    _ ≤ ∑ x ∈ S ×ˢ S, q ^ (x.1 + x.2) :=
      sum_le_sum fun _ _ => pow_le_pow_of_le_one hq hq' (by omega)
    _ = _ := by
      simp only [sq, mass, sum_product, pow_add, sum_mul]
      simp only [mul_sum]

lemma counts_cover {n : ℕ} (hb : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = n) :
    6 ≤ coeff S n + 6 * count (S ×ˢ S) (fun x => x.1+x.1+x.2) n := by
  obtain ⟨a, ha, b, hb', c, hc, he⟩ := hb
  have rep (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (h : x+x+y=n) :
      0 < count (S ×ˢ S) (fun p => p.1+p.1+p.2) n :=
    card_pos.mpr ⟨(x,y), by simp [hx, hy, h]⟩
  by_cases hab : a=b
  · have := rep a c ha hc (by omega)
    omega
  by_cases hac : a=c
  · have := rep a b ha hb' (by omega)
    omega
  by_cases hbc : b=c
  · have := rep b a hb' ha (by omega)
    omega
  let T : Finset (ℕ × ℕ × ℕ) := {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}
  have ht : T.card = 6 := by
    simp [T, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  have hs : T ⊆ (triples S).filter (fun x => degree x = n) := by
    intro x hx
    simp only [T, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply mem_filter.mpr <;> constructor
    all_goals simp only [triples, mem_product, degree]
    all_goals first | exact ⟨by assumption, by assumption, by assumption⟩ | omega
  have : 6 ≤ coeff S n := ht ▸ card_le_card hs
  omega

lemma weighted_bound (a : ℕ → ℝ) (b H : ℝ)
    (h : ∀ n : ℕ, ∑ k ∈ range n, a k ≤ b * (n:ℝ) + H)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (L : ℕ) :
    ∑ k ∈ range L, a k * p^k ≤ b * ∑ k ∈ range L, p^k + H := by
  have hh (n : ℕ) : (∑ k ∈ range n, a k * p^k) -
      p^n * ∑ k ∈ range n, a k ≤
      b * ((∑ k ∈ range n, p^k) - p^n * (n:ℝ)) + H * (1 - p^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hw := mul_le_mul_of_nonneg_left (h (n+1)) (mul_nonneg (pow_nonneg hp n) (sub_nonneg.mpr hp'))
      simp only [sum_range_succ, Nat.cast_add, Nat.cast_one, pow_succ] at hw ⊢
      linarith only [ih, hw]
  linarith only [hh L, mul_le_mul_of_nonneg_left (h L) (pow_nonneg hp L)]

lemma sparse.weighted {E : Set ℕ} (hE : sparse E K) (hp : 0 ≤ p) (hp' : p ≤ 1) (L : ℕ) :
    ∑ n ∈ range L, (if n ∈ E then (1:ℝ) else 0) * p^n ≤
      (1/5000000) * ∑ n ∈ range L, p^n + K := by
  refine weighted_bound (fun n => if n ∈ E then (1:ℝ) else 0) _ _ ?_ hp hp' L
  intro N
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h : 5000000 * (((range N).filter (· ∈ E)).card : ℝ) ≤
      (N:ℝ) + 5000000*(K:ℝ) := by exact_mod_cast hE N
  linarith only [h]

lemma cover_mass (hb : basisOn S K L) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (6 - 6/5000000) * ∑ n ∈ range L, p^n ≤
       mass S p ^ 3 + 6 * mass S p ^ 2 + 6 * (K:ℝ) := by
  obtain ⟨E,hE,hcov⟩ := hb
  let d : ℕ × ℕ → ℕ := fun x => x.1+x.1+x.2
  have hw (n : ℕ) (hn : n ∈ range L) :
      6 * p^n ≤ (coeff S n:ℝ) * p^n +
             6 * ((count (S ×ˢ S) d n:ℝ) * p^n) +
             6 * ((if n ∈ E then (1:ℝ) else 0) * p^n) := by
    by_cases h : n ∈ E
    · rw [ite_eq_left h, one_mul]
      linarith only [show 0 ≤ (coeff S n:ℝ) * p^n by positivity,
        show 0 ≤ (count (S ×ˢ S) d n:ℝ) * p^n by positivity]
    · rw [ite_eq_right h]
      have h0 : (6:ℝ) ≤ coeff S n + 6 * (count (S ×ˢ S) d n : ℝ) := by
        exact_mod_cast counts_cover (hcov n h (mem_range.mp hn))
      linarith only [mul_le_mul_of_nonneg_right h0 (pow_nonneg hp n)]
  have he := hE.weighted hp hp' L
  have hc : ∑ n ∈ range L, (coeff S n : ℝ) * p^n ≤ mass S p^3 :=
    (by_degree_le (triples S) degree L (fun n => p^n)
      (fun n => pow_nonneg hp n)).trans_eq (cube_mass S p)
  have hr : ∑ n ∈ range L, (count (S ×ˢ S) d n : ℝ) * p^n ≤ mass S p^2 :=
    (by_degree_le _ d L (fun n => p^n) (fun n => pow_nonneg hp n)).trans
      (repeated_mass S hp hp')
  have hh := sum_le_sum hw
  simp only [sum_add_distrib, ← mul_sum] at hh
  linarith only [hh, hc, hr, he]

lemma mass_lower (hb : basisOn S K L) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : p^L ≤ 1/100000000) {u : ℝ} (hu : 0 < u)
    (hu' : u * ((K:ℝ)+1) ≤ 1/100000000) (hpu : 1 - p ≤ 6*u^3) :
    9999999/10000000 ≤ u * mass S p := by
  have h1 := cover_mass hb hp hp'
  have hg := geom_sum_mul p L
  have hs : 0 ≤ ∑ n ∈ range L, p^n := sum_nonneg fun _ _ => pow_nonneg hp _
  have hx : (1-1/5000000) * (1 - p^L) ≤ u^3 * (mass S p ^ 3 + 6 * mass S p ^ 2 + 6 * (K:ℝ)) := by
    linarith only [hg, mul_le_mul_of_nonneg_right hpu hs,
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hu.le 3)]
  have hm := mass_nonneg S hp
  have huk : 0 ≤ u*(K:ℝ) := by positivity
  have hu1 : u ≤ 1 := by linarith only [hu', huk]
  by_contra! h
  have h2 : (u * mass S p)^2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [h])
  have h3 := pow_le_pow_left₀ (show 0 ≤ u*mass S p by positivity) h.le 3
  have hk : u^3*(K:ℝ) ≤ u*K := by
    gcongr
    exact pow_le_of_le_one hu.le hu1 (by decide)
  linarith only [ht, hx, hu', huk, hu, h3, mul_le_mul_of_nonneg_left h2 hu.le, hk]

end ThreeRadii

namespace ThreeRadii

/-! The three-radii inequality.  Truncated cubic moments at three scales
must pay for an incompatibility of the mixed fourth moments. -/

def gap (x : ℝ) : ℝ := x^3 - 4*x^2 + 4*x

def mix (x y z : ℝ) : ℝ := x*y + y*z - x*z - 2*y

def loss (x y z : ℝ) : ℝ :=
  gap x + gap y + gap z - (1/5)*mix x y z + (1/100)*y

lemma gap_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gap x := by
  unfold gap
  linarith only [mul_nonneg hx (sq_nonneg (x-2))]

lemma loss_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ loss x y z := by
  let r := max (max x y) z
  have hxr : x ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hyr : y ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hzr : z ≤ r := le_max_right _ _
  have hm : mix x y z ≤ y * (r - 2) := by
    unfold mix
    by_cases h : x + z ≤ r
    · linarith only [mul_le_mul_of_nonneg_left h hy, mul_nonneg hx hz]
    · linarith only [mul_nonneg (sub_nonneg.mpr hxr) (sub_nonneg.mpr hzr),
        mul_le_mul_of_nonneg_right hyr (show 0 ≤ x+z-r by linarith only [h])]
  have hg : gap r ≤ gap x + gap y + gap z := by
    unfold r
    simp only [max_def]
    split_ifs <;> linarith only [gap_nonneg hx, gap_nonneg hy, gap_nonneg hz]
  unfold loss
  unfold gap at hg ⊢
  linarith only [hg, hm, mul_le_mul_of_nonneg_right hyr (sq_nonneg (r-2)),
    mul_nonneg hy (sq_nonneg (r-2-1/10))]

def M : ℕ := 10000000000000000000000

lemma cubic_err {x : ℝ} (hx : 0 ≤ x) :
    999999/1000000 * x^3 - 125000000000000 ≤ x^3 - 5*x^2 := by
  rcases le_total x 5000000 with h|h
  · linarith only [pow_le_pow_left₀ hx h 2, pow_nonneg hx 3]
  · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

lemma restricted_gap {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    999999/1000000 * (w * x^3) - 125000000000000 * w ≤ gap x := by
  have ht : 999999/1000000 * x^3 - 125000000000000 ≤ gap x := by
    unfold gap
    linarith only [cubic_err hx, hx, sq_nonneg x]
  linarith only [mul_le_mul_of_nonneg_left ht hw, mul_le_mul_of_nonneg_right hw' (gap_nonneg hx)]

lemma restricted_loss {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    999999/1000000 * (w * x^3 + w * y^3 + w * z^3) -
      375000000000000 * w ≤ loss x y z := by
  have ht : 999999/1000000 * (x^3+y^3+z^3) - 375000000000000 ≤ loss x y z := by
    unfold loss gap mix
    linarith only [cubic_err hx, cubic_err hy, cubic_err hz, hx, hy, hz,
      sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg x, sq_nonneg y,
      sq_nonneg z, mul_nonneg hx hz]
  linarith only [mul_le_mul_of_nonneg_left ht hw,
    mul_le_mul_of_nonneg_right hw' (loss_nonneg hx hy hz)]

end ThreeRadii

namespace ThreeRadii

lemma one_radius {X B C : ℝ} (hl : 999999/1000000 ≤ X)
    (hu : C ≤ 1000334/100000) (hg : 599997/100000 ≤ C - 4*B + 4*X)
    (hb : 2*X^2 - (1/1000000)*X ≤ B) :
    X ≤ 10003/10000 ∧ B - 2*X^2 + (1/1000000)*X ≤ 86/100000 := by
  constructor <;> linarith only [hl, hu, hg, hb, sq_nonneg (X-1)]

lemma incompatible {X Y Z A B C D E F U V W : ℝ}
    (hx : 999999/1000000 ≤ X) (hy : 999999/1000000 ≤ Y) (hz : 999999/1000000 ≤ Z)
    (hd : D ≤ 1000334/100000) (he : E ≤ 1000334/100000) (hf : F ≤ 1000334/100000)
    (ha : 2*X^2 - (1/1000000)*X ≤ A) (hb : 2*Y^2 - (1/1000000)*Y ≤ B)
    (hc : 2*Z^2 - (1/1000000)*Z ≤ C)
    (hu : 1889/1000 ≤ U) (hv : 1889/1000 ≤ V) (hw : W ≤ 1672/1000)
    (h : 179999/10000 ≤ (D - 4*A + 4*X) + (E - 4*B + 4*Y) + (F - 4*C + 4*Z)
      - (1/5)*(U + V - W - 2*Y) + (1/100)*Y) : False := by
  linarith only [hx, hy, hz, hd, he, hf, ha, hb, hc, hu, hv, hw, h,
    sq_nonneg (X-1), sq_nonneg (Y-1), sq_nonneg (Z-1)]

end ThreeRadii

namespace ThreeRadii

/-! Abel summation and the sixth moment. -/

variable {m L : ℕ} {S : Finset ℕ} {q p u H : ℝ}

def amplitude (S : Finset ℕ) (q : ℝ) (z : ℂ) : ℂ :=
  poly S id (fun a => q^a) z

def Y (S : Finset ℕ) (u q : ℝ) (z : ℂ) := u * ‖amplitude S q z‖^2

def X (S : Finset ℕ) (u q : ℝ) := u * mass S (q^2)

def B (m : ℕ) (S : Finset ℕ) (u q v p : ℝ) :=
  av m (fun z => Y S u q z * Y S v p z)

def C (m : ℕ) (S : Finset ℕ) (u q : ℝ) :=
  av m (fun z => (Y S u q z)^3)

def energyBound (S : Finset ℕ) (H : ℝ) :=
  ∀ n : ℕ, ∑ k ∈ range n, (coeff S k : ℝ)^2 ≤ (60020/1000) * (n:ℝ) + H

lemma av_Y (hs : support S L) (hl : L ≤ m) (u q : ℝ) :
    av m (Y S u q) = X S u q := by
  unfold Y amplitude X mass
  rw [av_scale, av_poly (d := id) (fun a ha => (hs a ha).trans_le hl)]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [hi, ← mul_pow, sq]

lemma cube_amplitude (S : Finset ℕ) (q : ℝ) (z : ℂ) :
    amplitude S q z ^ 3 = poly (triples S) degree (fun x => q ^ degree x) z := by
  rw [show amplitude S q z ^ 3 = amplitude S q z * (amplitude S q z * amplitude S q z) by ring]
  unfold amplitude
  rw [poly_mul, poly_mul]
  simp only [id_eq, triples, degree, pow_add]
  rfl

lemma av_coeff_square {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ x ∈ s, d x < m) (q : ℝ) :
    av m (fun z => ‖poly s d (fun x => q ^ d x) z‖^2) =
    ∑ n ∈ range m, (count s d n : ℝ)^2 * (q^2)^n := by
  have h : ∑ n ∈ range m, (count s d n : ℝ)^2 * (q^2)^n =
      ∑ n ∈ range m, (count s d n : ℝ) * ((count s d n : ℝ) * (q^2)^n) := by
    apply sum_congr rfl
    intro n _
    ring
  rw [av_poly hd, h, by_degree s d hd (fun n => (count s d n : ℝ) * (q^2)^n)]
  apply sum_congr rfl
  intro i _
  rw [count_as_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases hh : d i = d j
  · rw [hh, ite_eq_left rfl, ite_eq_left rfl, one_mul, ← mul_pow, sq]
  · rw [ite_eq_right hh, ite_eq_right (Ne.symm hh), zero_mul]

lemma av_C (hs : support S L) (hl : 3*L ≤ m) (u q : ℝ) :
    C m S u q = u^3 * ∑ n ∈ range m, (coeff S n:ℝ)^2 * (q^2)^n := by
  have he (z : ℂ) : Y S u q z ^ 3 = u^3 * ‖poly (triples S) degree
      (fun x => q ^ degree x) z‖^2 := by
    rw [← cube_amplitude, norm_pow]
    unfold Y
    ring
  unfold C
  simp only [he]
  rw [av_scale, av_coeff_square _ _ (fun x hx => (deg_lt hs x hx).trans_le hl)]
  rfl

lemma C_bound (hs : support S L) (hl : 3*L ≤ m) (hH : energyBound S H)
    (hu : 0 < u) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hqu : 5999999/1000000 * u^3 ≤ 1 - q^2)
    (hw : u^3 * H ≤ 1/1000000) :
    C m S u q ≤ 1000334/100000 := by
  rw [av_C hs hl]
  have hq2 := sq_nonneg q
  have hh := weighted_bound _ _ _ hH hq2 (pow_le_one₀ hq hq') m
  have hg := geom_sum_mul (q^2) m
  have hsum : 0 ≤ ∑ i ∈ range m, (q^2)^i := sum_nonneg fun _ _ => by positivity
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg hu.le 3), hw,
    mul_le_mul_of_nonneg_right hqu hsum, hg, pow_nonneg hq2 m]

end ThreeRadii

namespace ThreeRadii

/-! Mixed moments and their off-diagonal parts. -/

variable {m L : ℕ} {S : Finset ℕ} {q p u v : ℝ}

def weight (q p : ℝ) (x : ℕ × ℕ) := q ^ x.1 * p ^ x.2

def off (S : Finset ℕ) (q p : ℝ) :=
  ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
    if x.1 + x.2 = y.1 + y.2 ∧ x ≠ y ∧ x.swap ≠ y
    then weight q p x * weight q p y else 0

lemma off_nonneg (S : Finset ℕ) (hq : 0 ≤ q) (hp : 0 ≤ p) : 0 ≤ off S q p := by
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  unfold weight
  split <;> positivity

lemma off_mono (S : Finset ℕ) (hq : 0 ≤ q) (hp : 0 ≤ p) (h : p ≤ q) :
    off S q p ≤ off S q q := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  unfold weight
  split
  · gcongr
  · exact le_rfl

lemma partition_weight (q p : ℝ) (x y : ℕ × ℕ) :
    (if x.1 + x.2 = y.1 + y.2 then weight q p x * weight q p y else 0) =
    (if x.1 + x.2 = y.1 + y.2 ∧ x ≠ y ∧ x.swap ≠ y
      then weight q p x * weight q p y else 0) +
    (if x = y then ((q^2)^x.1 * (p^2)^x.2) else 0) +
    (if x.swap = y then (q*p)^x.1 * (q*p)^x.2 else 0) -
    (if x = y then (if x.1=x.2 then ((q*p)^2)^x.1 else 0) else 0) := by
  rcases x with ⟨a,b⟩
  have hw (r : ℝ) (i : ℕ) : (r^2)^i = (r^i)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  by_cases h : (a,b) = y
  · subst y
    by_cases h' : a = b
    · subst b
      simp only [Prod.swap_prod_mk, weight, ne_eq, not_true_eq_false, and_false,
        ite_true, ite_false, hw, mul_pow]
      ring
    · simp [Prod.swap_prod_mk, h', Ne.symm h', weight, hw]
      ring
  by_cases k : (a,b).swap = y
  · subst y
    have hc : a+b=b+a := add_comm _ _
    have hn : a ≠ b := by intro hh; subst b; exact h rfl
    simp [weight, hc, hn, mul_pow]
    ring
  change (b,a) ≠ y at k
  simp [h, k]

lemma sum_diagonals (S : Finset ℕ) (q p : ℝ) :
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 + x.2 = y.1 + y.2 then weight q p x * weight q p y else 0) =
    off S q p + mass S (q^2) * mass S (p^2) +
      mass S (q*p)^2 - mass S ((q*p)^2) := by
  simp only [partition_weight, sum_add_distrib, sum_sub_distrib]
  have h1 (f : ℕ × ℕ → ℝ) :
      (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S, if x=y then f x else 0) =
      ∑ x ∈ S ×ˢ S, f x := by
    apply sum_congr rfl
    intro x hx
    simp [hx]
  have h2 (f : ℕ × ℕ → ℝ) :
      (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S, if x.swap=y then f x else 0) =
      ∑ x ∈ S ×ˢ S, f x := by
    apply sum_congr rfl
    intro x hx
    have hx' : x.swap ∈ S ×ˢ S := mem_product.mpr ⟨(mem_product.mp hx).2,(mem_product.mp hx).1⟩
    simp [hx']
  rw [h1, h2, h1]
  have hp (a b : ℝ) : ∑ x ∈ S ×ˢ S, a ^ x.1 * b ^ x.2 = mass S a * mass S b := by
    rw [sum_product]
    unfold mass
    rw [sum_mul]
    simp only [mul_sum]
  have hd : (∑ x ∈ S ×ˢ S, if x.1=x.2 then ((q*p)^2)^x.1 else 0) = mass S ((q*p)^2) := by
    rw [sum_product]
    apply sum_congr rfl
    intro x hx
    simp [hx]
  rw [hp, hp, hd, sq (mass S (q*p))]
  rfl

lemma formula_B (hs : support S L) (hl : 2*L ≤ m) (u q v p : ℝ) :
    B m S u q v p = X S u q * X S v p +
       (u*v) * (mass S (q*p)^2 - mass S ((q*p)^2) + off S q p) := by
  have he (z : ℂ) : Y S u q z * Y S v p z =
      (u*v) * ‖poly (S ×ˢ S) (fun x => x.1+x.2) (weight q p) z‖^2 := by
    unfold Y amplitude weight
    have hw := poly_mul (s := S) (t := S) (d := id) (e := id)
      (fun a => q^a) (fun a => p^a) z
    simp only [id_eq] at hw
    rw [← hw, norm_mul]
    ring
  have hd (x : ℕ × ℕ) (hx : x ∈ S ×ˢ S) : x.1 + x.2 < m := by
    have ha := hs _ (mem_product.mp hx).1
    have hb := hs _ (mem_product.mp hx).2
    omega
  unfold B X
  simp only [he]
  rw [av_scale, av_poly (s := S ×ˢ S) (d := fun x : ℕ × ℕ => x.1+x.2) hd, sum_diagonals]
  ring

lemma B_lower (hs : support S L) (hl : 2*L ≤ m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    X S u q * X S v p + (u*v) * mass S (q*p)^2 - v * X S u q ≤ B m S u q v p := by
  have h : (q*p)^2 ≤ q^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg q) (pow_le_one₀ hp hp')
  have hh := mass_mono S (sq_nonneg _) h
  rw [formula_B hs hl]
  unfold X
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hu hv),
    mul_nonneg (mul_nonneg hu hv) (off_nonneg S hq hp)]

lemma B_self (hs : support S L) (hl : 2*L ≤ m)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    2 * X S u q ^ 2 - u * X S u q + (u*u) * off S q q ≤ B m S u q u q := by
  have hh := mass_mono S (sq_nonneg (q*q))
    (show (q*q)^2 ≤ q^2 by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg q) (pow_le_one₀ hq hq'))
  rw [formula_B hs hl]
  unfold X
  rw [← sq q]
  rw [← sq q] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hu hu)]

lemma B_upper (hs : support S L) (hl : 2*L ≤ m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) (hp : 0 ≤ p) (h : p ≤ q) :
    B m S u q v p ≤ X S u q * X S v p + (u*v) * mass S (q*p)^2 +
      (u*v) * off S q q := by
  rw [formula_B hs hl]
  linarith only [mul_le_mul_of_nonneg_left (off_mono S hq hp h) (mul_nonneg hu hv),
    mul_nonneg (mul_nonneg hu hv) (mass_nonneg S (sq_nonneg (q*p)))]

end ThreeRadii

namespace ThreeRadii

/-! A common polynomial window for all radii. Its square norm has mean 1/M.
On the window, the projection of the cube onto the geometric polynomial already
costs almost six units in the normalized sixth moment. -/

variable {m L : ℕ} {S : Finset ℕ} {q p u H : ℝ}

def window (z : ℂ) : ℂ := poly (range M) id (fun _ => 1/(M:ℝ)) z

def peak (z : ℂ) := ‖window z‖^2

def smooth (q : ℝ) : ℝ := ∑ i ∈ range M, 1/(M:ℝ) * q^i

def main (m : ℕ) (S : Finset ℕ) (u q : ℝ) :=
  av m (fun z => peak z * (Y S u q z)^3)

lemma Mpos : 0 < M := by norm_num [M]

lemma peak_nonneg (z : ℂ) : 0 ≤ peak z := sq_nonneg _

lemma peak_le (z : ℂ) (hz : ‖z‖ = 1) : peak z ≤ 1 := by
  apply pow_le_one₀ (norm_nonneg _)
  unfold window poly
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show (0:ℝ) ≤ 1 / M by positivity), sum_const, card_range, nsmul_eq_mul]
  norm_num [M]

lemma av_peak (hm : M ≤ m) : av m peak = 1/(M:ℝ) := by
  unfold peak window
  rw [av_range (Mpos.trans_le hm) hm, sum_const, card_range, nsmul_eq_mul]
  norm_num [M]

lemma smooth_lower (hq : 0 ≤ q) (hq' : q ≤ 1) (hw : (M:ℝ) * (1-q) ≤ 1/10000000) :
    9999999/10000000 ≤ smooth q := by
  have hh (i : ℕ) (hi : i ∈ range M) : 9999999/10000000 ≤ q^i := by
    have hu := one_add_mul_le_pow (show -2 ≤ q-1 by linarith only [hq]) i
    rw [show 1+(q-1)=q by ring] at hu
    have hl : (i:ℝ) ≤ M := by exact_mod_cast (mem_range.mp hi).le
    have ht := (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hq')).trans hw
    linarith only [hu, ht]
  calc
    _ = ∑ _ ∈ range M, 1/(M:ℝ) * (9999999/10000000) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      norm_num [M]
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi) (by positivity)

lemma geometric_test {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ i ∈ s, d i < m) (u : α → ℝ) (q : ℝ) :
    av m (fun z => (poly s d u z * conj (amplitude (range m) q z)).re) =
    ∑ i ∈ s, u i * q ^ d i := by
  unfold amplitude
  rw [av_inner hd (e := id) (fun _ hi => mem_range.mp hi)]
  apply sum_congr rfl
  intro i hi
  simp [hd i hi]

lemma test_support (hs : support S L) {R : ℕ} (hl : R + 3*L ≤ m) :
    ∀ x ∈ range R ×ˢ triples S, x.1 + degree x.2 < m := by
  intro x hx
  rw [mem_product, mem_range] at hx
  have hb := deg_lt hs _ hx.2
  omega

lemma test_eval (hs : support S L) (hl : M + 3*L ≤ m) (q : ℝ) :
    av m (fun z => (window z * amplitude S q z ^ 3 * conj (amplitude (range m) q z)).re) =
      smooth q * mass S (q^2) ^ 3 := by
  unfold window
  simp only [cube_amplitude, poly_mul, id_eq]
  rw [geometric_test (range M ×ˢ triples S) (fun x => x.1 + degree x.2) (test_support hs hl), sum_product, ← cube_mass]
  unfold smooth
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [pow_add]
  rw [show (q^2)^degree j = (q^degree j)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]]
  ring

lemma window_projection (hs : support S L) (hl : M + 3*L ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (1-q^2) * (smooth q * mass S (q^2) ^ 3)^2 ≤
      av m (fun z => ‖window z * amplitude S q z ^ 3‖^2) := by
  have hm : 0 < m := lt_of_lt_of_le Mpos (by omega)
  let t := smooth q * mass S (q^2)^3
  have hp := projection hm (fun z => window z * amplitude S q z ^ 3)
    (amplitude (range m) q) ((1-q^2)*t)
  rw [test_eval hs hl] at hp
  have hr : av m (fun z => ‖amplitude (range m) q z‖^2) = ∑ i ∈ range m, (q^2)^i := by
    unfold amplitude
    rw [av_range hm le_rfl]
    apply sum_congr rfl
    intro i _
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [hr] at hp
  have hg := geom_sum_mul (q^2) m
  have hh : (1-q^2) * (∑ i ∈ range m, (q^2)^i) ≤ 1 := by
    linarith only [hg, pow_nonneg (sq_nonneg q) m]
  have hw := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hq hq' (n := 2))) (sq_nonneg t))
  change (1-q^2)*t^2 ≤ _
  change 2*((1-q^2)*t)*t - ((1-q^2)*t)^2 * _ ≤ _ at hp
  linarith only [hp, hw]

lemma main_lower (hs : support S L) (hl : M + 3*L ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : 0 < u) (hqu : 5999999/1000000 * u^3 ≤ 1-q^2)
    (hw : (M:ℝ) * (1-q) ≤ 1/10000000) (hx : 9999999/10000000 ≤ X S u q) :
    599999/100000 ≤ main m S u q := by
  have he (z : ℂ) : peak z * (Y S u q z)^3 =
      u^3 * ‖window z * amplitude S q z ^ 3‖^2 := by
    unfold peak Y
    rw [norm_mul, norm_pow]
    ring
  unfold main
  simp only [he]
  rw [av_scale]
  have h1 := smooth_lower hq hq' hw
  calc
    _ ≤ 5999999/1000000 * (9999999/10000000)^2 * (9999999/10000000)^6 := by norm_num
    _ ≤ 5999999/1000000 * (smooth q)^2 * (X S u q)^6 := by gcongr
    _ = u^3 * ((5999999/1000000 * u^3) * (smooth q * mass S (q^2) ^ 3)^2) := by
      unfold X
      ring
    _ ≤ u^3 * ((1-q^2) * (smooth q * mass S (q^2) ^ 3)^2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqu (sq_nonneg _))
        (pow_nonneg hu.le 3)
    _ ≤ _ := mul_le_mul_of_nonneg_left (window_projection hs hl hq hq') (pow_nonneg hu.le 3)

lemma avg_gap (hs : support S L) (hl : L ≤ m) (u q : ℝ) :
    av m (fun z => gap (Y S u q z)) =
      C m S u q - 4*B m S u q u q + 4*X S u q := by
  unfold gap
  simp only [av_add, av_sub, av_scale, av_Y hs hl]
  unfold C B
  simp only [sq]

lemma gap_lower (hs : support S L) (hl : M + 3*L ≤ m) (hu : 0 ≤ u)
    (ht : 599999/100000 ≤ main m S u q) :
    599997/100000 ≤ C m S u q - 4*B m S u q u q + 4*X S u q := by
  have hm : M ≤ m := by omega
  have ha := av_mono (Mpos.trans_le hm)
    (f := fun z => 999999/1000000 * (peak z * Y S u q z ^ 3) - 125000000000000 * peak z)
    (g := fun z => gap (Y S u q z))
    (fun z hz => restricted_gap (mul_nonneg hu (sq_nonneg _)) (peak_nonneg z) (peak_le z hz))
  rw [av_sub, av_scale, av_scale, av_peak hm, avg_gap hs (by omega)] at ha
  unfold main at ht
  norm_num [M] at ha
  linarith only [ha, ht]

lemma loss_lower (hs : support S L) (hl : M + 3*L ≤ m)
    {u₁ u₂ u₃ q₁ q₂ q₃ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₃ : 0 ≤ u₃)
    (ht₁ : 599999/100000 ≤ main m S u₁ q₁)
    (ht₂ : 599999/100000 ≤ main m S u₂ q₂)
    (ht₃ : 599999/100000 ≤ main m S u₃ q₃) :
    179999/10000 ≤
      (C m S u₁ q₁ - 4*B m S u₁ q₁ u₁ q₁ + 4*X S u₁ q₁) +
      (C m S u₂ q₂ - 4*B m S u₂ q₂ u₂ q₂ + 4*X S u₂ q₂) +
      (C m S u₃ q₃ - 4*B m S u₃ q₃ u₃ q₃ + 4*X S u₃ q₃) -
      (1/5)*(B m S u₁ q₁ u₂ q₂ + B m S u₂ q₂ u₃ q₃ - B m S u₁ q₁ u₃ q₃ - 2*X S u₂ q₂) +
      (1/100)*X S u₂ q₂ := by
  have hm : M ≤ m := by omega
  have hm' : L ≤ m := by omega
  have ha := av_mono (Mpos.trans_le hm)
    (f := fun z => 999999/1000000 * (peak z * Y S u₁ q₁ z ^ 3 +
      peak z * Y S u₂ q₂ z ^ 3 + peak z * Y S u₃ q₃ z ^ 3) - 375000000000000 * peak z)
    (g := fun z => loss (Y S u₁ q₁ z) (Y S u₂ q₂ z) (Y S u₃ q₃ z))
    (fun z hz => restricted_loss (mul_nonneg hu₁ (sq_nonneg _)) (mul_nonneg hu₂ (sq_nonneg _))
      (mul_nonneg hu₃ (sq_nonneg _)) (peak_nonneg z) (peak_le z hz))
  simp only [loss, mix, av_sub, av_add, av_scale, av_peak hm, avg_gap hs hm', av_Y hs hm'] at ha
  unfold main at ht₁ ht₂ ht₃
  unfold B at ha ⊢
  norm_num [M] at ha
  linarith only [ha, ht₁, ht₂, ht₃]

end ThreeRadii

namespace ThreeRadii

/-! Quantitative estimates at nearby radii. -/

variable {m L K : ℕ} {S : Finset ℕ} {d H u v t : ℝ}

def radius (u : ℝ) := 1 - 3*u^3

structure Data (S : Finset ℕ) (m L K : ℕ) (d H : ℝ) : Prop where
  hs : support S L
  hb : basisOn S K L
  he : energyBound S H
  hl : M + 3*L ≤ m
  hH : 0 ≤ H
  hd : 0 < d
  tiny : d * ((K:ℝ) + 1 + H) ≤ 1/10000000000000000
  tail : radius d ^ L ≤ 1/100000000

structure Level (m : ℕ) (S : Finset ℕ) (u : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1/1000000
  nonneg : 0 ≤ radius u
  le : radius u ≤ 1
  Xlo : 999999/1000000 ≤ X S u (radius u)
  Xhi : X S u (radius u) ≤ 10003/10000
  Chi : C m S u (radius u) ≤ 1000334/100000
  Blo : 2*X S u (radius u)^2 - (1/1000000)*X S u (radius u) ≤
    B m S u (radius u) u (radius u)
  mainLo : 599999/100000 ≤ main m S u (radius u)
  offHi : (u*u)*off S (radius u) (radius u) ≤ 86/100000

lemma radius_le (hu : 0 ≤ u) : radius u ≤ 1 := by
  unfold radius
  linarith only [pow_nonneg hu 3]

lemma radius_anti (hu : 0 ≤ u) (h : u ≤ v) : radius v ≤ radius u := by
  unfold radius
  linarith only [pow_le_pow_left₀ hu h 3]

lemma radius_small (hu : 0 < u) (hu' : u ≤ 1/1000000000000000) :
    0 ≤ radius u ∧ 5999999/1000000 * u^3 ≤ 1 - radius u ^ 2 ∧
    (M:ℝ) * (1 - radius u) ≤ 1/10000000 := by
  have hh := pow_le_pow_left₀ hu.le hu' 3
  unfold radius
  refine ⟨by linarith only [hh], ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hu.le 3), pow_nonneg hu.le 3]
  · norm_num [M]
    linarith only [hh]

lemma Data.small (P : Data S m L K d H) (hu : u ≤ 10*d) (hu' : 0 ≤ u) :
    u*((K:ℝ)+1) ≤ 1/100000000 ∧ u ≤ 1/1000000000000000 ∧ u^3*H ≤ 1/1000000 := by
  have hH := P.hH
  have hw := mul_le_mul_of_nonneg_right hu (show 0 ≤ (K:ℝ)+1+H by positivity)
  have hk : 0 ≤ u * (K:ℝ) := by positivity
  have hv : 0 ≤ u * H := by positivity
  have h1 : u ≤ 1/1000000000000000 := by linarith only [hw, hk, hv, P.tiny]
  refine ⟨by linarith only [hw, hv, P.tiny], h1, ?_⟩
  have h2 : u ^ 3 ≤ u :=
    pow_le_of_le_one hu' (by linarith only [h1]) (by decide)
  linarith only [hw, hk, hu', P.tiny, mul_le_mul_of_nonneg_right h2 hH]

lemma Data.product_mass (P : Data S m L K d H) {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ radius d) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 10*d) (h : 1 - p*q ≤ 6*t^3) :
    9999999/10000000 ≤ t * mass S (p*q) := by
  have hpq := (mul_le_of_le_one_right hp hq').trans hp'
  have hn := mul_nonneg hp hq
  exact mass_lower P.hb hn (hpq.trans (radius_le P.hd.le))
    ((pow_le_pow_left₀ hn hpq L).trans P.tail) ht (P.small ht' ht.le).1 h

lemma Data.at_radius (P : Data S m L K d H) (h : d ≤ u) (h' : u ≤ 10*d) :
    Level m S u := by
  have hu := P.hd.trans_le h
  obtain ⟨_, hu', hw⟩ := P.small h' hu.le
  obtain ⟨hq, hqu, hwq⟩ := radius_small hu hu'
  have hq' := radius_le hu.le
  have hx : 9999999/10000000 ≤ X S u (radius u) := by
    unfold X
    rw [sq]
    apply P.product_mass hq (radius_anti P.hd.le h) hq hq' hu h'
    unfold radius
    linarith only [sq_nonneg (u^3)]
  have hx' : 999999/1000000 ≤ X S u (radius u) := by linarith only [hx]
  have hl := P.hl
  have hc := C_bound P.hs (show 3*L ≤ m by omega) P.he hu hq hq' hqu hw
  have ht := main_lower P.hs hl hq hq' hu hqu hwq hx
  have hg := gap_lower P.hs hl hu.le ht
  have hb₀ := B_self P.hs (show 2*L ≤ m by omega) hu.le hq hq'
  have hx₀ : 0 ≤ X S u (radius u) := by linarith only [hx]
  have hu₀ : u ≤ 1/1000000 := by linarith only [hu']
  have hb : 2*X S u (radius u)^2 - (1/1000000)*X S u (radius u) +
      (u*u) * off S (radius u) (radius u) ≤ B m S u (radius u) u (radius u) := by
    linarith only [hb₀, mul_le_mul_of_nonneg_right hu₀ hx₀]
  have hb' := le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hu.le hu.le) (off_nonneg S hq hq))) hb
  obtain ⟨hxhi, he⟩ := one_radius hx' hc hg hb'
  exact ⟨hu, hu₀, hq, hq', hx', hxhi, hc, hb', ht, by linarith only [he, hb]⟩

lemma Data.adjacent (P : Data S m L K d H)
    (Tu : Level m S u) (Tv : Level m S v) (hu : d ≤ u)
    (ht : 0 < t) (ht' : t ≤ 10*d) (h1 : u^3+v^3 ≤ 2*t^3)
    (h2 : (8895/10000)*t^2 ≤ u*v) :
    1889/1000 ≤ B m S u (radius u) v (radius v) := by
  have hh : 1 - radius u * radius v ≤ 6*t^3 := by
    unfold radius
    linarith only [h1, mul_nonneg (pow_nonneg Tu.pos.le 3) (pow_nonneg Tv.pos.le 3)]
  have hw := P.product_mass Tu.nonneg (radius_anti P.hd.le hu) Tv.nonneg Tv.le ht ht' hh
  have hl := P.hl
  have hb := B_lower P.hs (show 2*L ≤ m by omega)
    Tu.pos.le Tv.pos.le Tu.nonneg Tv.nonneg Tv.le
  let R := mass S (radius u * radius v)
  have hc : (8895/10000) * (9999999/10000000)^2 ≤ (u*v)*R^2 := by
    calc
      _ ≤ (8895/10000) * (t*R)^2 := by gcongr
      _ = ((8895/10000)*t^2) * R^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hx := mul_le_mul Tu.Xlo Tv.Xlo (by norm_num)
    (show 0 ≤ X S u (radius u) by linarith only [Tu.Xlo])
  have hy := mul_le_mul Tv.small Tu.Xhi
    (show 0 ≤ X S u (radius u) by linarith only [Tu.Xlo]) (by norm_num)
  unfold R at hc
  linarith only [hc, hx, hy, hb]

lemma Data.distant (P : Data S m L K d H)
    (Tu : Level m S u) (Tv : Level m S v) (Tt : Level m S t)
    (huv : u ≤ v) (hvu : v ≤ (9/4)*u)
    (h1 : 2*t^3 ≤ u^3 + v^3) (h2 : u*v ≤ (669/1000)*t^2) :
    B m S u (radius u) v (radius v) ≤ 1672/1000 := by
  have hh : radius u + radius v ≤ 2*radius t := by
    unfold radius
    linarith only [h1]
  have hmid : radius u * radius v ≤ radius t ^ 2 := by
    have hh2 := pow_le_pow_left₀ (add_nonneg Tu.nonneg Tv.nonneg) hh 2
    linarith only [hh2, sq_nonneg (radius u - radius v)]
  have hm := mass_mono S (mul_nonneg Tu.nonneg Tv.nonneg) hmid
  have hl := P.hl
  have hb := B_upper P.hs (show 2*L ≤ m by omega)
    Tu.pos.le Tv.pos.le Tu.nonneg Tv.nonneg (radius_anti Tu.pos.le huv)
  have hc : (u*v) * mass S (radius u * radius v)^2 ≤ (669/1000) * (10003/10000)^2 := by
    calc
      _ ≤ ((669/1000)*t^2) * mass S (radius t ^ 2)^2 :=
        mul_le_mul h2 (pow_le_pow_left₀ (mass_nonneg S (mul_nonneg Tu.nonneg Tv.nonneg)) hm 2)
          (sq_nonneg _) (by positivity)
      _ = (669/1000) * (X S t (radius t))^2 := by unfold X; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [Tt.Xlo]) Tt.Xhi 2) (by norm_num)
  have hx := mul_le_mul Tu.Xhi Tv.Xhi
    (show 0 ≤ X S v (radius v) by linarith only [Tv.Xlo]) (by norm_num)
  have ho := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvu Tu.pos.le)
    (off_nonneg S Tu.nonneg Tu.nonneg)
  linarith only [hc, hx, ho, hb, Tu.offHi]

lemma Data.impossible (P : Data S m L K d H) : False := by
  have hd := P.hd
  have Td := P.at_radius (u := 4*d) (by linarith only [hd]) (by linarith only [hd])
  have Te := P.at_radius (u := 6*d) (by linarith only [hd]) (by linarith only [hd])
  have Tf := P.at_radius (u := 9*d) (by linarith only [hd]) (by linarith only [hd])
  have Tg := P.at_radius (u := (734/100)*d) (by linarith only [hd]) (by linarith only [hd])
  have huv := P.adjacent (t := (5193/1000)*d) Td Te (by linarith only [hd])
    (by positivity) (by linarith only [hd]) (by linarith only [pow_nonneg hd.le 3])
    (by linarith only [sq_nonneg d])
  have hvw := P.adjacent (t := (15579/2000)*d) Te Tf (by linarith only [hd])
    (by positivity) (by linarith only [hd]) (by linarith only [pow_nonneg hd.le 3])
    (by linarith only [sq_nonneg d])
  have huw := P.distant Td Tf Tg (by linarith only [hd]) (by linarith only [hd])
    (by linarith only [pow_nonneg hd.le 3]) (by linarith only [sq_nonneg d])
  have h := loss_lower P.hs P.hl Td.pos.le Te.pos.le Tf.pos.le Td.mainLo Te.mainLo Tf.mainLo
  exact incompatible Td.Xlo Te.Xlo Tf.Xlo Td.Chi Te.Chi Tf.Chi Td.Blo Te.Blo Tf.Blo
    huv hvw huw h

end ThreeRadii

namespace ThreeRadii

/-- No additive constant can make a slope of 60.02 sufficient for all partial sums. -/
theorem unbounded_excess_sparse (A : Set ℕ) (hb : sparseBasis A) (H : ℝ) (hH : 0 ≤ H) :
    ∃ L : ℕ, (60020/1000) * (L:ℝ) + H <
      ∑ n ∈ range L, (reps A n : ℝ)^2 := by
  by_contra! h
  obtain ⟨K, E, hE, hK⟩ := hb
  let d : ℝ := (1/10000000000000000) / ((K:ℝ)+1+H)
  have hd : 0 < d := by unfold d; positivity
  have ht : d * ((K:ℝ)+1+H) ≤ 1/10000000000000000 := by
    unfold d
    rw [div_mul_cancel₀ _ (show (K:ℝ)+1+H ≠ 0 by positivity)]
  have hd' : d ≤ 1/1000000000000000 := by
    linarith only [ht, mul_nonneg hd.le hH, mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) K)]
  have hq := (radius_small hd hd').1
  have hq' : radius d < 1 := by
    unfold radius
    linarith only [pow_pos hd 3]
  obtain ⟨L, hL⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').eventually
    (gt_mem_nhds (show (0:ℝ) < 1/100000000 by norm_num))).exists
  have hs : support (cut A L) L := fun _ hx => mem_range.mp (mem_filter.mp hx).1
  have hcov : basisOn (cut A L) K L := by
    refine ⟨E,hE,?_⟩
    intro n hn hn'
    obtain ⟨a, ha, b, hb', c, hc, he⟩ := hK n hn
    exact ⟨a, mem_filter.mpr ⟨mem_range.mpr (by omega), ha⟩,
      b, mem_filter.mpr ⟨mem_range.mpr (by omega), hb'⟩,
      c, mem_filter.mpr ⟨mem_range.mpr (by omega), hc⟩, he⟩
  have he : energyBound (cut A L) H := by
    intro n
    apply le_trans _ (h n)
    apply sum_le_sum
    intro k _
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast coeff_le_reps A L k) 2
  have P : Data (cut A L) (M+3*L) L K d H :=
    ⟨hs, hcov, he, le_rfl, hH, hd, ht, le_of_lt hL⟩
  exact P.impossible

/-- For every set representing all but a sparse exceptional set by triples and every N, some n ≥ N
has a mean square number of ordered representations (repetitions allowed) above
60.02 on the interval from 0 through n. -/
theorem mean_square_triples_sparse (A : Set ℕ) (hb : sparseBasis A) (N : ℕ) :
    ∃ n ≥ N, 60020 * (n+1) < 1000 * ∑ k ∈ range (n+1), reps A k ^ 2 := by
  let H := ∑ k ∈ range N, (reps A k : ℝ)^2
  have hH : 0 ≤ H := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨L,hL⟩ := unbounded_excess_sparse A hb H hH
  have hN : N < L := by
    by_contra! h
    have hh : ∑ k ∈ range L, (reps A k : ℝ)^2 ≤ H :=
      sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => sq_nonneg _)
    linarith only [hh, hL, Nat.cast_nonneg (α := ℝ) L]
  cases L with
  | zero => omega
  | succ n =>
    refine ⟨n, by omega, ?_⟩
    have hw : (60020:ℝ) * ((n+1:ℕ):ℝ) <
        1000 * ∑ k ∈ range (n+1), (reps A k:ℝ)^2 := by linarith only [hL, hH]
    exact_mod_cast hw

/-- In particular, no asymptotic basis admits the indicated additive bound. -/
theorem unbounded_excess (A : Set ℕ) (hb : basis A) (H : ℝ) (hH : 0 ≤ H) :
    ∃ L : ℕ, (60020/1000) * (L:ℝ) + H <
      ∑ n ∈ range L, (reps A n : ℝ)^2 :=
  unbounded_excess_sparse A hb.sparseBasis H hH

/-- For every asymptotic basis of order three there are arbitrarily large
prefixes with ordered representation mean square above 60.02. -/
theorem mean_square_triples (A : Set ℕ) (hb : basis A) (N : ℕ) :
    ∃ n ≥ N, 60020 * (n+1) < 1000 * ∑ k ∈ range (n+1), reps A k ^ 2 :=
  mean_square_triples_sparse A hb.sparseBasis N

end ThreeRadii

#print axioms ThreeRadii.unbounded_excess_sparse
#print axioms ThreeRadii.mean_square_triples_sparse
#print axioms ThreeRadii.unbounded_excess
#print axioms ThreeRadii.mean_square_triples
