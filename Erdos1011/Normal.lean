import Erdos1011.Compress

/-!
# Disjoint neighborhoods for the extra vertices

The extra vertices may use arbitrary stable labels on the core.
A side whose gain is too low can use the empty label. If the two choices
conflict, the better of the two linear gains suffices and we can clear the
other label. Thus every row has a genuine quadratic term and its shift
is bounded by the order of the core.
-/

namespace Erdos1011
open SimpleGraph Finset
variable {C : Type} [DecidableEq C] {F : SimpleGraph C}
  {X Y X' Y' : Finset (Finset C)} {A B : Finset C}

theorem passes_mono {k : ℕ} (h : Passes k F X' Y') (hx : X ⊆ X') (hy : Y ⊆ Y') :
    Passes k F X Y := by
  obtain ⟨f,U,hf,_,hl,hr⟩ := h
  refine ⟨f,fun i => U i ∩ X,hf,fun _ => inter_subset_right,?_,?_⟩
  · intro V hV
    obtain ⟨i,hi,hui⟩ := hl V (hx hV)
    exact ⟨i,hi,mem_inter.mpr ⟨hui,hV⟩⟩
  · intro V hV
    obtain ⟨i,hi,hui⟩ := hr V (hy hV)
    exact ⟨i,hi,fun _ hA => hui _ (mem_inter.mp hA).1⟩

theorem labels_le_copies (X : Finset (Finset C)) (A : Finset C) (x : ℕ) :
    X ⊆ labels (copies X A x) :=
  fun B hB => mem_labels.mpr ⟨.inl ⟨B,hB⟩,rfl⟩

omit [DecidableEq C] in
theorem copies_stable (h : ∀ U ∈ X, Stable F U) (ha : Stable F A)
    {x : ℕ} (i : ↥X ⊕ Fin x) : Stable F (copies X A x i) := by
  rcases i with i|i
  · exact h _ i.property
  · exact ha

omit [DecidableEq C] in
theorem left_empty (Y : Finset (Finset C)) : gainL ∅ Y = Y.card := by
  simp [gainL,flag]

omit [DecidableEq C] in
theorem right_empty (X : Finset (Finset C)) : gainR X ∅ = X.card := by
  simp [gainR,flag]

omit [DecidableEq C] in
theorem gains_le (X Y : Finset (Finset C)) (A B : Finset C) :
    gainL A Y ≤ A.card + Y.card ∧ gainR X B ≤ B.card + X.card := by
  constructor
  · apply Nat.add_le_add_left
    simpa using sum_le_sum (s := Y) (fun V _ => flag_le_one (Disjoint A V))
  · apply Nat.add_le_add_left
    simpa using sum_le_sum (s := X) (fun U _ => flag_le_one (Disjoint U B))

omit [DecidableEq C] in
theorem normalize (X Y : Finset (Finset C)) (hA : Stable F A) (hB : Stable F B) (x y : ℕ) :
    ∃ U V : Finset C, Stable F U ∧ Stable F V ∧ Disjoint U V ∧
      Y.card ≤ gainL U Y ∧ X.card ≤ gainR X V ∧
      gainL A Y*x + gainR X B*y + flag (Disjoint A B)*x*y ≤
        peak (gainL U Y) (gainR X V) 1 (x+y) := by
  classical
  have hem : Stable F ∅ := by simp [Stable]
  by_cases hd : Disjoint A B
  · have l : ∃ U, Stable F U ∧ U ⊆ A ∧ Y.card ≤ gainL U Y ∧ gainL A Y ≤ gainL U Y := by
      rcases le_total Y.card (gainL A Y) with h|h
      · exact ⟨A,hA,Subset.rfl,h,le_rfl⟩
      · exact ⟨∅,hem,empty_subset _,by rw [left_empty],by rwa [left_empty]⟩
    have q : ∃ V, Stable F V ∧ V ⊆ B ∧ X.card ≤ gainR X V ∧ gainR X B ≤ gainR X V := by
      rcases le_total X.card (gainR X B) with h|h
      · exact ⟨B,hB,Subset.rfl,h,le_rfl⟩
      · exact ⟨∅,hem,empty_subset _,by rw [right_empty],by rwa [right_empty]⟩
    obtain ⟨U,hu,ua,gu,ha⟩ := l
    obtain ⟨V,hv,vb,gv,hb⟩ := q
    refine ⟨U,V,hu,hv,hd.mono ua vb,gu,gv,le_trans ?_ (peak_le _ _ _ x y le_rfl)⟩
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right x ha)
      (Nat.mul_le_mul_right y hb)) (Nat.mul_le_mul_right y
        (Nat.mul_le_mul_right x (flag_le_one _)))
  rw [show flag (Disjoint A B) = 0 by simp [flag,hd],zero_mul,zero_mul,add_zero]
  rcases le_total (gainL A Y) (gainR X B) with h|h
  · have ub : gainL A Y*x + gainR X B*y ≤ gainR X B*(x+y) := by
      rw [mul_add]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right x h) _
    rcases le_total X.card (gainR X B) with b|b
    · refine ⟨∅,B,hem,hB,by simp,by rw [left_empty],b,ub.trans ?_⟩
      simpa using peak_le (gainL ∅ Y) (gainR X B) 1 0 (x+y) le_rfl
    · refine ⟨∅,∅,hem,hem,by simp,by rw [left_empty],by rw [right_empty],
        ub.trans ((Nat.mul_le_mul_right _ b).trans ?_)⟩
      simpa [right_empty] using peak_le (gainL ∅ Y) (gainR X ∅) 1 0 (x+y) le_rfl
  · have ub : gainL A Y*x + gainR X B*y ≤ gainL A Y*(x+y) := by
      rw [mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right y h) _
    rcases le_total Y.card (gainL A Y) with a|a
    · refine ⟨A,∅,hA,hem,by simp,a,by rw [right_empty],ub.trans ?_⟩
      simpa using peak_le (gainL A Y) (gainR X ∅) 1 (x+y) 0 le_rfl
    · refine ⟨∅,∅,hem,hem,by simp,by rw [left_empty],by rw [right_empty],
        ub.trans ((Nat.mul_le_mul_right _ a).trans ?_)⟩
      simpa [left_empty] using peak_le (gainL ∅ Y) (gainR X ∅) 1 (x+y) 0 le_rfl

end Erdos1011
