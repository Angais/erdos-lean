import ErdosNotes.P1087.GraphBound
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Weighted lines and planes in dimension at most nine

Consider independent draws with replacement from a finite, weighted
family of subspaces. There is an arrow from one position to another
if their subspaces are orthogonal and the target has dimension two.
We use Seijo's notion of a clean tuple: no fork of arrows and no
perfect matching of mutually adjacent positions.
-/

set_option autoImplicit false

namespace D9

noncomputable section

open Module

/-- The line mass minimizing the lower bound. -/
def p4 : ℝ := 1 / (1 + √192)

/-- The resulting lower bound for the probability of a clean tuple. -/
def m4 : ℝ := 3 * p4 ^ 2 - 2 * p4 ^ 3

theorem p4_eq : 191 * p4 ^ 2 + 2 * p4 - 1 = 0 := by
  have hs : (√192 : ℝ)^2 = 192 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) < 1 + √192 := by positivity
  unfold p4
  field_simp
  nlinarith only [hs]

/-- Minimize the quartic by factoring its difference from its value at p4. -/
theorem quartic_min (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y = 1) :
    m4 ≤ x ^ 4 + 4 * x ^ 3 * y + y ^ 4 / 64 := by
  have hp : 0 ≤ p4 := by unfold p4; positivity
  have hf :
      64 * (x ^ 4 + 4 * x ^ 3 * y + y ^ 4 / 64 - m4) =
      (x - p4) ^ 2 *
        (3 + 191*x*y + 61*x + 128*p4 + 382*p4*y) := by
    rw [show y = 1 - x by linarith only [hs], m4]
    linear_combination
      ((p4 - 1) * (-4*x + 3*p4 + 1) - 3*(x - p4)^2) * p4_eq
  have hr : 0 ≤ (x - p4) ^ 2 *
      (3 + 191*x*y + 61*x + 128*p4 + 382*p4*y) := by positivity
  linarith only [hf, hr]

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Arrows have planes as their targets. -/
def Arrow (U : V → Submodule ℝ E) (i j : V) : Prop :=
  finrank ℝ (U j) = 2 ∧ U i ⟂ U j

/-- At most one outgoing arrow from the first of four positions. -/
def NoFork (U : V → Submodule ℝ E) (a b c d : V) : Prop :=
  ¬ (Arrow U a b ∧ Arrow U a c) ∧ ¬ (Arrow U a b ∧ Arrow U a d) ∧
  ¬ (Arrow U a c ∧ Arrow U a d)

/-- An undirected edge means arrows in both directions. -/
def Mutual (U : V → Submodule ℝ E) (a b : V) : Prop := Arrow U a b ∧ Arrow U b a

/-- The positions are ordered. Their labels need not be distinct. -/
def Clean (U : V → Submodule ℝ E) (a b c d : V) : Prop :=
  NoFork U a b c d ∧ NoFork U b a c d ∧ NoFork U c a b d ∧ NoFork U d a b c ∧
  ¬ (Mutual U a b ∧ Mutual U c d) ∧
  ¬ (Mutual U a c ∧ Mutual U b d) ∧
  ¬ (Mutual U a d ∧ Mutual U b c)

def planeEdges (U : V → Submodule ℝ E) (a b : V) : Bool := by
  classical
  exact decide (Mutual U a b)

theorem planeEdges_iff (U : V → Submodule ℝ E) (a b : V) :
    planeEdges U a b = true ↔ finrank ℝ (U a) = 2 ∧ finrank ℝ (U b) = 2 ∧ U a ⟂ U b := by
  classical
  unfold planeEdges
  rw [decide_eq_true_eq]
  unfold Mutual Arrow
  constructor
  · exact fun ⟨⟨hb,h⟩,ha,_⟩ => ⟨ha,hb,h⟩
  · exact fun ⟨ha,hb,h⟩ => ⟨⟨hb,h⟩,ha,h.symm⟩

theorem planeEdges_symm (U : V → Submodule ℝ E) (a b : V) :
    planeEdges U a b = planeEdges U b a := by
  classical
  rw [Bool.eq_iff_iff, planeEdges_iff, planeEdges_iff]
  constructor
  · exact fun ⟨ha,hb,h⟩ => ⟨hb,ha,h.symm⟩
  · exact fun ⟨hb,ha,h⟩ => ⟨ha,hb,h.symm⟩

section Dimension

variable [FiniteDimensional ℝ E]

theorem ortho_add {A B : Submodule ℝ E} (h : A ⟂ B) :
    finrank ℝ (A ⊔ B : Submodule ℝ E) = finrank ℝ A + finrank ℝ B := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, h.disjoint.eq_bot, finrank_bot, add_zero]

/-- Five pairwise orthogonal two-dimensional subspaces require dimension ten. -/
theorem free_planes (U : V → Submodule ℝ E) (hdim : finrank ℝ E ≤ 9)
    (a b c d e : V) :
    ¬ (planeEdges U a b && planeEdges U a c && planeEdges U a d && planeEdges U a e &&
       planeEdges U b c && planeEdges U b d && planeEdges U b e &&
       planeEdges U c d && planeEdges U c e && planeEdges U d e) = true := by
  intro h
  simp only [Bool.and_eq_true, planeEdges_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb,ab⟩,_,hc,ac⟩,_,hd,ad⟩,_,he,ae⟩,_,_,bc⟩,_,_,bd⟩,_,_,be⟩,
    _,_,cd⟩,_,_,ce⟩,_,_,de⟩ := h
  have abc : U a ⊔ U b ⟂ U c := Submodule.isOrtho_sup_left.mpr ⟨ac,bc⟩
  have abcd : U a ⊔ U b ⊔ U c ⟂ U d :=
    Submodule.isOrtho_sup_left.mpr ⟨Submodule.isOrtho_sup_left.mpr ⟨ad,bd⟩,cd⟩
  have abcde : U a ⊔ U b ⊔ U c ⊔ U d ⟂ U e := by
    simp only [Submodule.isOrtho_sup_left, ae, be, ce, de, and_self]
  have hle := Submodule.finrank_add_finrank_le_of_disjoint abcde.disjoint
  rw [ortho_add abcd, ortho_add abc, ortho_add ab, ha, hb, hc, hd, he] at hle
  omega

end Dimension

/-- In a tuple with at most one plane there are no forks and no matching. -/
private theorem clean_few_planes (U : V → Submodule ℝ E) (a b c d : V)
    (h : ¬ (finrank ℝ (U a) = 2 ∧ finrank ℝ (U b) = 2) ∧
         ¬ (finrank ℝ (U a) = 2 ∧ finrank ℝ (U c) = 2) ∧
         ¬ (finrank ℝ (U a) = 2 ∧ finrank ℝ (U d) = 2) ∧
         ¬ (finrank ℝ (U b) = 2 ∧ finrank ℝ (U c) = 2) ∧
         ¬ (finrank ℝ (U b) = 2 ∧ finrank ℝ (U d) = 2) ∧
         ¬ (finrank ℝ (U c) = 2 ∧ finrank ℝ (U d) = 2)) : Clean U a b c d := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  have noFork {i j k l : V}
      (jk : ¬ (finrank ℝ (U j) = 2 ∧ finrank ℝ (U k) = 2))
      (jl : ¬ (finrank ℝ (U j) = 2 ∧ finrank ℝ (U l) = 2))
      (kl : ¬ (finrank ℝ (U k) = 2 ∧ finrank ℝ (U l) = 2)) : NoFork U i j k l :=
    ⟨fun h => jk ⟨h.1.1,h.2.1⟩, fun h => jl ⟨h.1.1,h.2.1⟩, fun h => kl ⟨h.1.1,h.2.1⟩⟩
  exact ⟨noFork bc bd cd, noFork ac ad cd, noFork ab ad bd, noFork ab ac bc,
    fun h => ab ⟨h.1.2.1,h.1.1.1⟩, fun h => ac ⟨h.1.2.1,h.1.1.1⟩, fun h => ad ⟨h.1.2.1,h.1.1.1⟩⟩

private theorem noFork_of_le (U : V → Submodule ℝ E) (a b c d : V)
    (ha : finrank ℝ (U a) = 2)
    (h : (planeEdges U a b).toNat + (planeEdges U a c).toNat +
      (planeEdges U a d).toNat ≤ 1) : NoFork U a b c d := by
  have one {i : V} (h : Arrow U a i) : (planeEdges U a i).toNat = 1 := by
    rw [(planeEdges_iff U a i).mpr ⟨ha,h⟩]
    rfl
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rintro ⟨h₁,h₂⟩
    rw [one h₁, one h₂] at h
    omega

private theorem noMatching_of_le (U : V → Submodule ℝ E) (a b c d : V)
    (h : (planeEdges U a b).toNat + (planeEdges U c d).toNat ≤ 1) :
    ¬ (Mutual U a b ∧ Mutual U c d) := by
  have one {i j : V} (h : Mutual U i j) : (planeEdges U i j).toNat = 1 := by
    rw [(planeEdges_iff U i j).mpr ⟨h.2.1,h.1⟩]
    rfl
  rintro ⟨h₁,h₂⟩
  rw [one h₁, one h₂] at h
  omega

/-- Among planes, at most one edge on the four positions suffices. -/
private theorem clean_sparse (U : V → Submodule ℝ E) (a b c d : V)
    (ha : finrank ℝ (U a) = 2) (hb : finrank ℝ (U b) = 2)
    (hc : finrank ℝ (U c) = 2) (hd : finrank ℝ (U d) = 2)
    (h : (planeEdges U a b).toNat + (planeEdges U a c).toNat + (planeEdges U a d).toNat +
      (planeEdges U b c).toNat + (planeEdges U b d).toNat + (planeEdges U c d).toNat ≤ 1) :
    Clean U a b c d := by
  refine ⟨noFork_of_le U a b c d ha ?_, noFork_of_le U b a c d hb ?_,
    noFork_of_le U c a b d hc ?_, noFork_of_le U d a b c hd ?_,
    noMatching_of_le U a b c d ?_, noMatching_of_le U a c b d ?_,
    noMatching_of_le U a d b c ?_⟩
  · omega
  · rw [planeEdges_symm U b a]; omega
  · rw [planeEdges_symm U c a, planeEdges_symm U c b]; omega
  · rw [planeEdges_symm U d a, planeEdges_symm U d b, planeEdges_symm U d c]; omega
  all_goals omega

open scoped Classical

def linePart (U : V → Submodule ℝ E) (w : V → ℝ) (i : V) : ℝ :=
  if finrank ℝ (U i) = 2 then 0 else w i

def planePart (U : V → Submodule ℝ E) (w : V → ℝ) (i : V) : ℝ :=
  if finrank ℝ (U i) = 2 then w i else 0

set_option maxHeartbeats 1000000 in
/-- Count four non-planes, one plane in any of four positions, and sparse
four-plane tuples. No other tuples contribute to the lower bound. -/
theorem tuple_bound (U : V → Submodule ℝ E) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (a b c d : V) :
    let l := linePart U w
    let r := planePart U w
    let g := planeEdges U
    l a * l b * l c * l d +
    r a * l b * l c * l d +
    l a * r b * l c * l d +
    l a * l b * r c * l d +
    l a * l b * l c * r d +
    r a * r b * r c * r d *
      (good (g a b) (g a c) (g a d) (g b c) (g b d) (g c d) : ℝ)
    ≤ if Clean U a b c d then w a * w b * w c * w d else 0 := by
  have hz : 0 ≤ (if Clean U a b c d then w a * w b * w c * w d else 0) := by
    split
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hw a) (hw b)) (hw c)) (hw d)
    · exact le_rfl
  by_cases ha : finrank ℝ (U a) = 2 <;> by_cases hb : finrank ℝ (U b) = 2 <;>
    by_cases hc : finrank ℝ (U c) = 2 <;> by_cases hd : finrank ℝ (U d) = 2 <;>
    simp only [linePart, planePart, ha, hb, hc, hd, ite_true, ite_false, zero_mul,
      mul_zero, add_zero, zero_add]
  · unfold good
    split
    next ht =>
      rw [ite_eq_left (clean_sparse U a b c d ha hb hc hd ht),
        Int.cast_one, mul_one]
    next =>
      rw [Int.cast_zero, mul_zero]
      exact hz
  all_goals first
    | exact hz
    | have h := clean_few_planes U a b c d (by simp [ha, hb, hc, hd])
      rw [ite_eq_left h]

variable [Fintype V]

/-- Probability of the clean event under four independent draws. -/
def cleanProbability (U : V → Submodule ℝ E) (w : V → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, if Clean U a b c d then w a * w b * w c * w d else 0

theorem fourfold_factor (f g h k : V → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a * g b * h c * k d)
    = (∑ a, f a) * (∑ b, g b) * (∑ c, h c) * (∑ d, k d) := by
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

theorem clean_bound (U : V → Submodule ℝ E) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ a, linePart U w a)^4 + 4*(∑ a, linePart U w a)^3 * (∑ a, planePart U w a)
    + sparseProbability (planeEdges U) (planePart U w) ≤ cleanProbability U w := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
        Finset.sum_le_sum (s := Finset.univ) (fun d _ => tuple_bound U w hw a b c d))))
  simp only [Finset.sum_add_distrib, fourfold_factor] at h
  unfold cleanProbability sparseProbability
  convert h using 1
  ring

/-- The subspaces can be repeated or weighted by zero. Every non-plane
is treated as a line, so the result includes families of lines and planes. -/
theorem clean_lower [FiniteDimensional ℝ E]
    (U : V → Submodule ℝ E) (hdim : finrank ℝ E ≤ 9)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    m4 ≤ cleanProbability U w := by
  have hL : ∀ i, 0 ≤ linePart U w i := by
    intro i
    unfold linePart
    split <;> first | exact hw i | exact le_rfl
  have hP : ∀ i, 0 ≤ planePart U w i := by
    intro i
    unfold planePart
    split <;> first | exact hw i | exact le_rfl
  have hsum : (∑ a, linePart U w a) + (∑ a, planePart U w a) = 1 := by
    rw [← Finset.sum_add_distrib, ← hs]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold linePart planePart
    split <;> simp
  have hq := quartic_min _ _ (Finset.sum_nonneg fun i _ => hL i)
    (Finset.sum_nonneg fun i _ => hP i) hsum
  have hg := weighted (planeEdges U) (planeEdges_symm U)
    (free_planes U hdim) _ hP
  exact hq.trans ((add_le_add_right hg _).trans (clean_bound U w hw))

end
end D9
