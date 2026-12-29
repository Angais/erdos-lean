import Erdos1011.Count
import Erdos1011.Peak

/-!
# Compressing an arbitrary distribution of labels

Give every required label one representative. On fixing the other side, the
contribution of each additional copy is linear. Therefore all extra copies
on a side can go to a single best label. Applying this successively on
the two sides leaves only a univariate quadratic to maximize.
-/

namespace Erdos1011
open SimpleGraph Finset
variable {C L R : Type} [DecidableEq C]

def copies (X : Finset (Finset C)) (A : Finset C) (x : ℕ) :
    (↥X ⊕ Fin x) → Finset C :=
  Sum.elim Subtype.val (fun _ => A)

@[simp] theorem labels_copies {X : Finset (Finset C)} {A : Finset C}
    (hA : A ∈ X) (x : ℕ) : labels (copies X A x) = X := by
  ext B
  rw [mem_labels]
  constructor
  · rintro ⟨i,rfl⟩
    rcases i with i|i
    · exact i.property
    · exact hA
  · exact fun h => ⟨Sum.inl ⟨B,h⟩,rfl⟩

omit [DecidableEq C] in
theorem copies_mem {X : Finset (Finset C)} {A : Finset C}
    (hA : A ∈ X) {x : ℕ} (i : ↥X ⊕ Fin x) : copies X A x i ∈ X := by
  rcases i with i|i
  · exact i.property
  · exact hA

omit [DecidableEq C] in
theorem sum_copies (X : Finset (Finset C)) (A : Finset C)
    (x : ℕ) (u : Finset C → ℕ) :
    (∑ i, u (copies X A x i)) = ∑ B ∈ X, u B + u A * x := by
  rw [Fintype.sum_sum_type]
  change (∑ i : ↥X, u i.val) + (∑ _ : Fin x, u A) = _
  rw [univ_eq_attach, sum_attach, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm x]

theorem concentrate [Fintype L] (l : L → Finset C) (h : (labels l).Nonempty)
    {X : Finset (Finset C)} (hX : X ⊆ labels l)
    (u : Finset C → ℕ) :
    ∃ A ∈ labels l, ∃ x : ℕ, X.card + x = Fintype.card L ∧
      (∑ i, u (l i)) ≤ ∑ j, u (copies X A x j) := by
  obtain ⟨A,hA,hmax⟩ := exists_max_image _ u h
  let d := Fintype.card L - X.card
  have hcard : X.card ≤ Fintype.card L := (card_le_card hX).trans (card_image_le.trans_eq card_univ)
  have he : X.card + d = Fintype.card L := Nat.add_sub_of_le hcard
  refine ⟨A,hA,d,he,?_⟩
  rw [sum_copies]
  let g (B : Finset C) := u A - u B
  have hu : (∑ B ∈ X, g B) + ∑ B ∈ X, u B = X.card * u A := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, u A := sum_congr rfl fun B hB => Nat.sub_add_cancel (hmax _ (hX hB))
      _ = _ := by simp
  have hv : (∑ i, g (l i)) + ∑ i, u (l i) = Fintype.card L * u A := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : L, u A := sum_congr rfl fun i _ =>
        Nat.sub_add_cancel (hmax _ (mem_labels.mpr ⟨i,rfl⟩))
      _ = _ := by simp
  have hw : (∑ B ∈ X, g B) ≤ ∑ i, g (l i) :=
    (sum_le_sum_of_subset_of_nonneg hX (fun _ _ _ => Nat.zero_le _)).trans
      (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
  rw [← he,add_mul,mul_comm d] at hv
  omega

variable [Fintype L] [Fintype R]

omit [DecidableEq C] in
theorem left_count (F : SimpleGraph C) (l : L → Finset C) (r : R → Finset C) :
    total F l r = F.edgeSet.ncard + (∑ j, (r j).card) +
      ∑ i, ((l i).card + ∑ j, flag (Disjoint (l i) (r j))) := by
  rw [total, sum_add_distrib]
  omega

omit [DecidableEq C] in
theorem right_count (F : SimpleGraph C) (l : L → Finset C) (r : R → Finset C) :
    total F l r = F.edgeSet.ncard + (∑ i, (l i).card) +
      ∑ j, ((r j).card + ∑ i, flag (Disjoint (l i) (r j))) := by
  rw [total, sum_add_distrib, sum_comm (s := (univ : Finset L))]
  omega

theorem compress (F : SimpleGraph C) (l : L → Finset C) (r : R → Finset C)
    (hl : (labels l).Nonempty) (hr : (labels r).Nonempty)
    {X Y : Finset (Finset C)} (hX : X ⊆ labels l) (hY : Y ⊆ labels r) :
    ∃ A ∈ labels l, ∃ B ∈ labels r, ∃ x y : ℕ,
      X.card + x = Fintype.card L ∧ Y.card + y = Fintype.card R ∧
      total F l r ≤ total F (copies X A x) (copies Y B y) := by
  obtain ⟨A,hA,x,hx,h1⟩ := concentrate l hl hX
    (fun U => U.card + ∑ j, flag (Disjoint U (r j)))
  let lp := copies X A x
  obtain ⟨B,hB,y,hy,h2⟩ := concentrate r hr hY
    (fun V => V.card + ∑ i, flag (Disjoint (lp i) V))
  refine ⟨A,hA,B,hB,x,y,hx,hy,le_trans (b := total F lp r) ?_ ?_⟩
  · rw [left_count, left_count]
    exact Nat.add_le_add_left h1 _
  · rw [right_count, right_count]
    exact Nat.add_le_add_left h2 _

/-- Edges with one representative of every label on each side. -/
noncomputable def baseCount (F : SimpleGraph C) (X Y : Finset (Finset C)) :=
  F.edgeSet.ncard + (∑ A ∈ X, A.card) + (∑ B ∈ Y, B.card) +
    ∑ A ∈ X, ∑ B ∈ Y, flag (Disjoint A B)

/-- Edges contributed by one extra left copy before extra right copies. -/
noncomputable def gainL (A : Finset C) (Y : Finset (Finset C)) :=
  A.card + ∑ B ∈ Y, flag (Disjoint A B)

noncomputable def gainR (X : Finset (Finset C)) (B : Finset C) :=
  B.card + ∑ A ∈ X, flag (Disjoint A B)

omit [DecidableEq C] in
theorem count_copies (F : SimpleGraph C) (X Y : Finset (Finset C)) (A B : Finset C) (x y : ℕ) :
    total F (copies X A x) (copies Y B y) =
      baseCount F X Y + (gainL A Y * x + gainR X B * y + flag (Disjoint A B) * x * y) := by
  unfold total baseCount gainL gainR
  rw [sum_copies X A x Finset.card, sum_copies Y B y Finset.card]
  rw [sum_copies X A x (fun U => ∑ j, flag (Disjoint U (copies Y B y j)))]
  have he (U : Finset C) :
      (∑ j, flag (Disjoint U (copies Y B y j))) =
        (∑ V ∈ Y, flag (Disjoint U V)) + flag (Disjoint U B) * y :=
    sum_copies Y B y (fun V => flag (Disjoint U V))
  simp only [he, sum_add_distrib, ← sum_mul]
  ring

end Erdos1011
