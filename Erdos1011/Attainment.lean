import Erdos1011.Spectrum

/-!
# Attainment of both numerical coefficients

Each of the two gains counts an independent neighborhood in the base.
These two neighborhoods are disjoint, and the same base realizes both
the shift and the correction. It may have fewer vertices than the order
at which its first balanced optimum occurs.
-/

namespace Erdos1011
open Finset SimpleGraph Sum

variable {m r : ℕ} {D : Entry}

namespace Row

abbrev Domain (R : Row m) := Fin m ⊕ ↥R.left ⊕ ↥R.right

def First (R : Row m) : R.Domain → Prop
  | inl v => v ∈ R.a
  | inr (inl _) => False
  | inr (inr B) => Disjoint R.a B.val

def Second (R : Row m) : R.Domain → Prop
  | inl v => v ∈ R.b
  | inr (inl A) => Disjoint A.val R.b
  | inr (inr _) => False

open scoped Classical in
noncomputable def P (R : Row m) := univ.filter R.First

open scoped Classical in
noncomputable def Q (R : Row m) := univ.filter R.Second

private theorem count_sub (A : Finset (Fin m)) : (∑ a, flag (a ∈ A)) = A.card := by
  classical
  have he : univ.filter (fun v => v ∈ A) = A := by ext; simp
  conv_rhs => rw [← he,card_filter]
  exact sum_congr rfl fun v _ => by simp [flag]

theorem first_size (R : Row m) : R.P.card = gainL R.a R.right := by
  classical
  unfold P
  rw [card_filter]
  change (∑ i, flag (R.First i)) = _
  simp only [Domain,Fintype.sum_sum_type,First,flag_false,sum_const_zero,zero_add,count_sub]
  unfold gainL
  rw [← sum_coe_sort R.right]

theorem second_size (R : Row m) : R.Q.card = gainR R.left R.b := by
  classical
  unfold Q
  rw [card_filter]
  change (∑ i, flag (R.Second i)) = _
  simp only [Domain,Fintype.sum_sum_type,Second,flag_false,sum_const_zero,add_zero,count_sub]
  unfold gainR
  rw [← sum_coe_sort R.left]

def base (R : Row m) : SimpleGraph R.Domain :=
  completed R.core (fun x : ↥R.left => x.val) (fun y : ↥R.right => y.val)

theorem base_edges (R : Row m) :
    R.base.edgeSet.ncard = baseCount R.core R.left R.right := by
  classical
  rw [base,count_completed,total,baseCount]
  rw [← sum_coe_sort R.left Finset.card, ← sum_coe_sort R.right Finset.card]
  rw [← sum_coe_sort R.left (fun A => ∑ B ∈ R.right, flag (Disjoint A B))]
  congr 1
  exact sum_congr rfl fun A _ => (sum_coe_sort R.right (fun B => flag (Disjoint A.val B)))

theorem base_color (R : Row m) (hr : 0 < r) (hd : R.valid r) :
    r ≤ R.base.chromaticNumber := by
  apply (color_threshold hr).mpr
  intro hc
  have hp := passes_of_coloring hc
  exact hits_iff.mp hd.2.2.2.2.2.2.2.2.2.1 (passes_mono hp
    (fun A hA => mem_labels.mpr ⟨⟨A,hA⟩,rfl⟩) (fun B hB => mem_labels.mpr ⟨⟨B,hB⟩,rfl⟩))

theorem split (R : Row m) (hd : R.valid r) :
    Stable R.base R.P ∧ Stable R.base R.Q ∧ Disjoint R.P R.Q := by
  classical
  obtain ⟨_,_,ha,hb,hdj,_⟩ := hd
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hed
    have hu := (mem_filter.mp hx).2
    have hv := (mem_filter.mp hy).2
    change link R.core (fun x : ↥R.left => x.val) (fun y : ↥R.right => y.val) x y at hed
    rcases x with x|x|x <;> rcases y with y|y|y <;>
      simp only [link,First] at hu hv hed
    all_goals first
      | exact ha _ hu _ hv hed
      | exact disjoint_left.mp hv hu hed
      | exact disjoint_left.mp hu hv hed
  · intro x hx y hy hed
    have hu := (mem_filter.mp hx).2
    have hv := (mem_filter.mp hy).2
    change link R.core (fun x : ↥R.left => x.val) (fun y : ↥R.right => y.val) x y at hed
    rcases x with x|x|x <;> rcases y with y|y|y <;>
      simp only [link,Second] at hu hv hed
    all_goals first
      | exact hb _ hu _ hv hed
      | exact disjoint_left.mp hv hed hu
      | exact disjoint_left.mp hu hed hv
  · refine disjoint_left.mpr ?_
    intro x hx hy
    have h := (mem_filter.mp hx).2
    have k := (mem_filter.mp hy).2
    rcases x with x|x|x
    · exact disjoint_left.mp hdj h k
    · exact h
    · exact k

end Row

theorem catalog_profile {limit : ℕ} (hr : 0 < r) (h : D ∈ catalog r limit) :
    Profile r D.shift D.correction := by
  have hw := (catalog_bounds h).1
  obtain ⟨m,_,x,hx,rfl⟩ := catalog_mem.mp h
  let R := Code.row x
  have ha : (Code.toEntry x).a = R.P.card := by
    rw [Row.first_size]
    simp only [Code.toEntry,R,Code.row,gainL,Code.indicator_eq]
  have hb : (Code.toEntry x).b = R.Q.card := by
    rw [Row.second_size]
    simp only [Code.toEntry,R,Code.row,gainR,Code.indicator_eq]
  have he : (Code.toEntry x).base = R.base.edgeSet.ncard := by
    rw [Row.base_edges]
    simp only [Code.toEntry,R,Code.row,baseCount,Code.indicator_eq,Code.edges_eq]
  have hn : Fintype.card R.Domain = (Code.toEntry x).width := by
    change Fintype.card (Fin m ⊕ ↥R.left ⊕ ↥R.right) = m + R.left.card + R.right.card
    simp [add_assoc]
  obtain ⟨hP,hQ,hdj⟩ := R.split hx
  refine ⟨R.Domain,inferInstance,R.base,R.P,R.Q,?_,R.base_color hr hx,hP,hQ,hdj,?_,?_⟩
  · obtain ⟨ht,_,_,_,_,_,_,hl,hq,_⟩ := hx
    exact completed_free ht (fun i => hl _ i.property) (fun j => hq _ j.property)
  · rw [hn,Entry.shift,← ha,← hb]
    omega
  · rw [Entry.correction,he,ha,hb]

/-- Extrema over graphs of every order, attained by one finite base. -/
theorem Leads.coefficients (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D) :
    IsLeast {s | ∃ c, Profile r s c} D.shift ∧
    IsGreatest {c | Profile r D.shift c} D.correction := by
  have h := catalog_profile (by omega) hd.mem
  exact ⟨⟨⟨_,h⟩,fun _ ⟨_,hp⟩ => (hd.optimal hr hp).1⟩,
    ⟨h,fun _ hp => (hd.optimal hr hp).2 rfl⟩⟩

end Erdos1011
