import ErdosNotes.P1087.Stability

/-!
# Equality in the sharp weighted bound

Only vertices of positive weight affect the probability. On those
vertices, equality forces nonadjacency to be an equivalence relation.
Each class has weight one quarter, giving a balanced four-partition.
The converse follows by counting the four-tuples in one class.
-/

set_option autoImplicit false

namespace D9

noncomputable section

variable {V : Type} [Fintype V]

/-- On the support of the measure, two vertices are adjacent exactly when
their labels differ. Zero-weight vertices may be labelled arbitrarily. -/
def BalancedFourPartite (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∃ c : V → Fin 4,
    (∀ a b, 0 < w a → 0 < w b → (G.Adj a b ↔ c a ≠ c b)) ∧
    ∀ i, (∑ a, if c a = i then w a else 0) = 1/4

private theorem zero_on_support {w f : V → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hf : ∀ a, 0 ≤ f a) (h : ∑ a, w a * f a = 0)
    {a : V} (ha : 0 < w a) : f a = 0 := by
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => mul_nonneg (hw b) (hf b))).mp h a (Finset.mem_univ _)
  exact (mul_eq_zero.mp ht).resolve_left ha.ne'

private theorem local_zero (G : SimpleGraph V) (hG : G.CliqueFree 5)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (he : sparseProbability (edgeBit G) w = 1/64)
    {a : V} (ha : 0 < w a) :
    degreeMass (edgeBit G) w a = 3/4 ∧ defectMass (edgeBit G) w a = 0 := by
  let f := fun b => (4 * degreeMass (edgeBit G) w b - 3)^2 + (defectMass (edgeBit G) w b)^2
  have hf : ∀ b, 0 ≤ f b := fun b => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hz : ∑ b, w b * f b = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (hf b))
    have h := stability _ (edgeBit_symm G) (no_complete_tuple G hG) w hw hw₁
    rw [he, sub_self, mul_zero] at h
    exact h
  have h := zero_on_support hw hf hz ha
  unfold f at h
  obtain ⟨hd, hq⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  rw [sq_eq_zero_iff] at hd hq
  exact ⟨by linarith only [hd], hq⟩

private theorem no_open_triple (G : SimpleGraph V)
    {w : V → ℝ} (hw : ∀ a, 0 ≤ w a)
    {a b c : V} (hq : defectMass (edgeBit G) w a = 0)
    (hb : 0 < w b) (hc : 0 < w c) (hab : ¬G.Adj a b) (hac : ¬G.Adj a c) :
    ¬G.Adj b c := by
  let n (i j : V) : ℝ :=
    if !edgeBit G a i && !edgeBit G a j && edgeBit G i j then 1 else 0
  have hn : ∀ i j, 0 ≤ n i j := by
    intro i j
    unfold n
    split <;> norm_num
  have he : ∑ i, w i * (∑ j, w j * n i j) = 0 := by
    simpa only [defectMass, Finset.mul_sum, mul_assoc, n] using hq
  have h1 := zero_on_support hw (fun i => Finset.sum_nonneg
    fun j _ => mul_nonneg (hw j) (hn i j)) he hb
  have h2 := zero_on_support hw (hn b) h1 hc
  intro hbc
  have ab := Bool.eq_false_iff.mpr (mt (edgeBit_eq_true G a b).mp hab)
  have ac := Bool.eq_false_iff.mpr (mt (edgeBit_eq_true G a c).mp hac)
  simp [n, ab, ac, hbc] at h2

/-- Two vertices have the same neighborhood on the support exactly when
they belong to the same part. -/
private def row (G : SimpleGraph V) (w : V → ℝ) (a b : V) : Bool :=
  if 0 < w b then edgeBit G a b else false

private theorem row_eq (G : SimpleGraph V)
    {w : V → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hq : ∀ a, 0 < w a → defectMass (edgeBit G) w a = 0)
    {a b : V} (ha : 0 < w a) (hb : 0 < w b) :
    row G w a = row G w b ↔ ¬G.Adj a b := by
  constructor
  · intro h hab
    have e := congrFun h b
    simp [row, hb, (edgeBit_eq_true G a b).mpr hab, Bool.eq_false_iff.mpr
      (mt (edgeBit_eq_true G b b).mp (G.irrefl (v := b)))] at e
  · intro hab
    funext c
    by_cases hc : 0 < w c
    · simp only [row, ite_eq_left hc]
      rw [Bool.eq_iff_iff, edgeBit_eq_true, edgeBit_eq_true]
      exact not_iff_not.mp ⟨no_open_triple G hw (hq a ha) hb hc hab,
        no_open_triple G hw (hq b hb) ha hc (mt SimpleGraph.Adj.symm hab)⟩
    · simp [row, hc]

/-- The probability normalization forces exactly four positive-mass fibers.
Their labels are extended arbitrarily over the zero-mass vertices. -/
private theorem relabel {β : Type} [DecidableEq β] (f : V → β)
    {w : V → ℝ} (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (hparts : ∀ a, 0 < w a → (∑ b, if f b = f a then w b else 0) = 1/4) :
    ∃ c : V → Fin 4,
      (∀ a b, 0 < w a → 0 < w b → (c a = c b ↔ f a = f b)) ∧
      ∀ i, (∑ a, if c a = i then w a else 0) = 1/4 := by
  let R := (Finset.univ.filter (fun a => 0 < w a)).image f
  have hm (a : V) (ha : 0 < w a) : f a ∈ R :=
    Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  have he (r : β) (hr : r ∈ R) : (∑ a, if f a = r then w a else 0) = 1/4 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    exact hparts a (Finset.mem_filter.mp ha).2
  have htot : (∑ r ∈ R, ∑ a, if f a = r then w a else 0) = 1 := by
    rw [Finset.sum_comm]
    refine Eq.trans ?_ hw₁
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]
    rcases (hw a).eq_or_lt with hz | hp
    · simp [← hz]
    · simp [hm a hp]
  have hc : R.card = 4 := by
    have h := Finset.sum_congr (s₁ := R) (s₂ := R) rfl he
    rw [h, Finset.sum_const, nsmul_eq_mul] at htot
    apply Nat.cast_injective (R := ℝ)
    push_cast
    linarith
  let e := Finset.equivFinOfCardEq hc
  let c := fun a => if h : f a ∈ R then e ⟨f a, h⟩ else 0
  have hcpos (a : V) (ha : 0 < w a) : c a = e ⟨f a, hm a ha⟩ := by simp [c, hm a ha]
  refine ⟨c, ?_, ?_⟩
  · intro a b ha hb
    rw [hcpos a ha, hcpos b hb, e.injective.eq_iff, Subtype.mk.injEq]
  · intro i
    refine Eq.trans ?_ (he _ (e.symm i).property)
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases (hw a).eq_or_lt with hz | hp
    · simp [← hz]
    · simp only [hcpos a hp, ← e.eq_symm_apply, Subtype.ext_iff]

/-- Every equality case is a balanced complete four-partite graph on
the positive-weight vertices. -/
theorem balanced_of_equality (G : SimpleGraph V) (hG : G.CliqueFree 5)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (he : sparseProbability (edgeBit G) w = 1/64) : BalancedFourPartite G w := by
  classical
  have hq := fun a (ha : 0 < w a) => (local_zero G hG w hw hw₁ he ha).2
  have hm (a : V) (ha : 0 < w a) :
      (∑ b, if row G w b = row G w a then w b else 0) = 1/4 := by
    have h (b : V) : (if row G w b = row G w a then w b else 0) =
        w b - w b * ((edgeBit G a b).toNat : ℝ) := by
      rcases (hw b).eq_or_lt with hz | hp
      · simp [← hz]
      · have er : row G w b = row G w a ↔ ¬ edgeBit G a b = true :=
          eq_comm.trans ((row_eq G hw hq ha hp).trans (not_congr (edgeBit_eq_true G a b).symm))
        simp only [er]
        cases edgeBit G a b <;> simp
    simp_rw [h, Finset.sum_sub_distrib, hw₁]
    have hd := (local_zero G hG w hw hw₁ he ha).1
    unfold degreeMass at hd
    rw [hd]
    norm_num
  obtain ⟨c, hc, hmass⟩ := relabel (row G w) hw hw₁ hm
  refine ⟨c, ?_, hmass⟩
  intro a b ha hb
  rw [ne_eq, hc a b ha hb, row_eq G hw hq ha hb, not_not]

/-- In a complete four-partite graph, a sparse tuple is exactly a tuple
contained in one part. The computation has only four labels per position. -/
private theorem four_labels : ∀ a b c d : Fin 4,
    good (decide (a ≠ b)) (decide (a ≠ c)) (decide (a ≠ d))
         (decide (b ≠ c)) (decide (b ≠ d)) (decide (c ≠ d)) =
      if b = a ∧ c = a ∧ d = a then 1 else 0 := by decide +kernel

theorem equality_of_balanced (G : SimpleGraph V)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (h : BalancedFourPartite G w) : sparseProbability (edgeBit G) w = 1/64 := by
  obtain ⟨l, hl, hm⟩ := h
  have he (a b : V) (ha : 0 < w a) (hb : 0 < w b) :
      edgeBit G a b = decide (l a ≠ l b) := by
    rw [Bool.eq_iff_iff, edgeBit_eq_true, decide_eq_true_eq, hl a b ha hb]
  have hterm (a b c d : V) :
      w a * w b * w c * w d *
        (good (edgeBit G a b) (edgeBit G a c) (edgeBit G a d)
          (edgeBit G b c) (edgeBit G b d) (edgeBit G c d) : ℝ) =
      w a * (if l b = l a then w b else 0) * (if l c = l a then w c else 0) *
        (if l d = l a then w d else 0) := by
    rcases (hw a).eq_or_lt with hz | ha
    · simp [← hz]
    rcases (hw b).eq_or_lt with hz | hb
    · simp [← hz]
    rcases (hw c).eq_or_lt with hz | hc
    · simp [← hz]
    rcases (hw d).eq_or_lt with hz | hd
    · simp [← hz]
    rw [he a b ha hb, he a c ha hc, he a d ha hd, he b c hb hc,
      he b d hb hd, he c d hc hd, four_labels]
    by_cases h1 : l b = l a <;> by_cases h2 : l c = l a <;>
      by_cases h3 : l d = l a <;> simp [h1, h2, h3]
  unfold sparseProbability
  simp_rw [hterm]
  simp only [← Finset.mul_sum, hm, ← Finset.sum_mul, hw₁]
  norm_num

/-- Sharp characterization, including arbitrary zero-weight vertices. -/
theorem equality_iff (G : SimpleGraph V) (hG : G.CliqueFree 5)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1) :
    sparseProbability (edgeBit G) w = 1/64 ↔ BalancedFourPartite G w :=
  ⟨balanced_of_equality G hG w hw hw₁, equality_of_balanced G w hw hw₁⟩

end
end D9
