import ErdosNotes.P19.Orbit
import ErdosNotes.P19.Exceptional
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Grouping translation orbits

At zero, each orbit contributes precisely the nonzero differences of one
representative. Contributions from disjoint invariant families do not
overlap. We pay for one ordinary orbit or two exceptional orbits at each
induction step, deferring at most one exceptional orbit to the final step.
-/

set_option autoImplicit false

namespace Erdos19
variable {G : Type*} [AddCommGroup G]

/-- Every translate of every line stays in the family. -/
def Stable (F : Set (Set G)) : Prop := ∀ l ∈ F, ∀ g, tr g l ∈ F

/-- For an invariant family, the neighbors of zero in the point graph. -/
def nbrs (F : Set (Set G)) : Set G := {x | ∃ l ∈ F, x ∈ diff l}

/-- For invariant families, incidence with a common line is determined
by the difference of the two vertices. -/
theorem point_neighbor_iff (F : Set (Set G)) (ht : Stable F) (x y : G) :
    (y ≠ x ∧ ∃ l ∈ F, x ∈ l ∧ y ∈ l) ↔ y - x ∈ nbrs F := by
  constructor
  · rintro ⟨hne,l,hl,hx,hy⟩
    exact ⟨l,hl,sub_ne_zero.mpr hne,y,hy,x,hx,rfl⟩
  rintro ⟨l,hl,hne,a,ha,b,hb,e⟩
  refine ⟨sub_ne_zero.mp hne,tr (x-b) l,ht l hl _,?_,?_⟩
  · simpa [tr] using hb
  have he : y - (x-b) = a := by
    rw [show y - (x-b) = (y-x) + b by abel, e, sub_add_cancel]
  simpa only [tr,Set.mem_ofPred_eq,he] using ha

/-- All vertices have the same point-graph degree, given by the number
of nonzero differences on the lines. -/
theorem point_degree (F : Set (Set G)) (ht : Stable F) (x : G) :
    Nat.card {y : G | y ≠ x ∧ ∃ l ∈ F, x ∈ l ∧ y ∈ l} = Nat.card (nbrs F) := by
  let f : {y : G // y ≠ x ∧ ∃ l ∈ F, x ∈ l ∧ y ∈ l} → nbrs F :=
    fun y => ⟨y.val - x, (point_neighbor_iff F ht x y.val).mp y.property⟩
  apply Nat.card_eq_of_bijective f
  constructor
  · intro y z e
    exact Subtype.ext (sub_left_inj.mp (congrArg (fun t : nbrs F => t.val) e))
  intro z
  have h : z.val + x - x ∈ nbrs F := by rw [add_sub_cancel_right]; exact z.property
  exact ⟨⟨z.val + x,(point_neighbor_iff F ht x _).mpr h⟩,
    Subtype.ext (add_sub_cancel_right z.val x)⟩

section Palettes
variable {A B : Set (Set G)} {k m : ℕ}

omit [AddCommGroup G] in
theorem Colorable.enlarge (h : Colorable A k) (hle : k ≤ m) : Colorable A m := by
  obtain ⟨c,hc⟩ := h
  exact ⟨Fin.castLE hle ∘ c, fun a b x hxa hxb e =>
    hc a b x hxa hxb (Fin.ext (congrArg (@Fin.val m) e))⟩

omit [AddCommGroup G] in
theorem Colorable.combine (ha : Colorable A k) (hb : Colorable B m) :
    Colorable (A ∪ B) (k + m) := by
  classical
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  let f : (A ∪ B : Set (Set G)) → Fin k ⊕ Fin m := fun a =>
    if h : a.val ∈ A then .inl (c ⟨a.val,h⟩)
    else .inr (d ⟨a.val,a.property.resolve_left h⟩)
  refine ⟨finSumFinEquiv ∘ f, ?_⟩
  intro a b x hxa hxb e
  have he : f a = f b := finSumFinEquiv.injective e
  unfold f at he
  split_ifs at he with ha hb hb
  · exact Subtype.ext (congrArg (fun z : A => z.val)
      (hc ⟨_,ha⟩ ⟨_,hb⟩ x hxa hxb (Sum.inl.inj he)))
  exact Subtype.ext (congrArg (fun z : B => z.val)
    (hd ⟨_,a.property.resolve_left ha⟩ ⟨_,b.property.resolve_left hb⟩
      x hxa hxb (Sum.inr.inj he)))

end Palettes

namespace Grouping
variable {F A B : Set (Set G)} {l m : Set G}

omit [AddCommGroup G] in
theorem sub_linear (hl : Linear F) (h : A ⊆ F) : Linear A :=
  fun a ha b hb => hl a (h ha) b (h hb)

theorem orb_stable (l : Set G) : Stable (orb l) := by
  rintro _ ⟨g,rfl⟩ h
  exact ⟨h + g, (tr_tr h g l).symm⟩

theorem orb_subset (ht : Stable F) (h : l ∈ F) : orb l ⊆ F := by
  rintro _ ⟨g,rfl⟩
  exact ht _ h g

private theorem stable_union (ha : Stable A) (hb : Stable B) : Stable (A ∪ B) := by
  rintro l (h|h) g
  · exact Or.inl (ha _ h g)
  exact Or.inr (hb _ h g)

theorem stable_sdiff (hf : Stable F) (ha : Stable A) : Stable (F \ A) := by
  rintro l ⟨h,hh⟩ g
  refine ⟨hf _ h g,fun hg => hh ?_⟩
  simpa only [tr_tr, neg_add_cancel, tr_zero] using ha _ hg (-g)

theorem diff_subset_nbrs (h : l ∈ F) : diff l ⊆ nbrs F :=
  fun _ hx => ⟨l,h,hx⟩

/-- Two families sharing a nonzero difference would have lines through
both zero and that difference. -/
theorem separate (hl : Linear F) (ha : A ⊆ F) (hb : B ⊆ F)
    (hta : Stable A) (htb : Stable B) (hd : Disjoint A B) :
    Disjoint (nbrs A) (nbrs B) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨l,h,ne,a,ea,b,eb,ex⟩ ⟨m,k,_,c,ec,d,ed,ey⟩
  have hu := hta _ h (-b)
  have hv := htb _ k (-d)
  have hx : x ∈ tr (-b) l := by simpa [tr,ex] using ea
  have hy : x ∈ tr (-d) m := by simpa [tr,ey] using ec
  have hz : (0 : G) ∈ tr (-b) l := by simpa [tr] using eb
  have hw : (0 : G) ∈ tr (-d) m := by simpa [tr] using ed
  have eq := (hl _ (ha hu) _ (hb hv) x hx 0 hz hy hw).resolve_left ne
  exact Set.disjoint_left.mp hd hu (eq.symm ▸ hv)

variable [Fintype G]

private theorem join_families (hl : Linear F) (ha : A ⊆ F) (hta : Stable A)
    (ht : Stable F) (hc : Colorable A (Nat.card (nbrs A)))
    (hr : Colorable (F \ A) (Nat.card (nbrs (F \ A)) + 1)) :
    Colorable F (Nat.card (nbrs F) + 1) := by
  have hd := separate hl ha Set.sdiff_subset hta (stable_sdiff ht hta)
    Set.disjoint_sdiff_right
  have hin : nbrs A ∪ nbrs (F \ A) ⊆ nbrs F := by
    rintro x (⟨l,h,hx⟩|⟨l,h,hx⟩)
    · exact ⟨l,ha h,hx⟩
    exact ⟨l,h.1,hx⟩
  have hle := Set.ncard_le_ncard hin
  rw [Set.ncard_union_eq hd] at hle
  have h := hc.combine hr
  rw [Set.union_sdiff_cancel ha, ← Nat.add_assoc] at h
  exact h.enlarge (Nat.add_le_add_right hle 1)

end Grouping

open Grouping

variable [Fintype G]

/-- Reduce the coloring to the case of at most one exceptional large
orbit and any lines of size at most two. -/
theorem group_large (F : Set (Set G)) (hl : Linear F) (ht : Stable F)
    (finish : ∀ T : Set (Set G), T ⊆ F → Stable T →
      ((∀ l ∈ T, Nat.card l < 3) ∨
       ∃ l ∈ T, 3 ≤ Nat.card l ∧ Exceptional l ∧ ∀ m ∈ T, 3 ≤ Nat.card m → m ∈ orb l) →
      Colorable T (Nat.card (nbrs T) + 1)) :
    Colorable F (Nat.card (nbrs F) + 1) := by
  classical
  induction eqn : F.ncard using Nat.strong_induction_on generalizing F with | _ n ih
  have drop : ∀ A : Set (Set G), A ⊆ F → Stable A → A.Nonempty →
      Colorable A (Nat.card (nbrs A)) → Colorable F (Nat.card (nbrs F) + 1) := by
    rintro A ha hta ⟨l,hl'⟩ hc
    have hsub : F \ A ⊆ F := Set.sdiff_subset
    have lt : (F \ A).ncard < n := by
      rw [← eqn]
      exact Set.ncard_lt_ncard ⟨hsub,fun h => (h (ha hl')).2 hl'⟩
    refine join_families hl ha hta ht hc ?_
    exact ih _ lt _ (sub_linear hl hsub) (stable_sdiff ht hta)
      (fun T hs => finish T (hs.trans hsub)) rfl
  have single : ∀ l ∈ F, Colorable (orb l) (Nat.card (diff l)) →
      Colorable F (Nat.card (nbrs F) + 1) := by
    intro l h hc
    exact drop (orb l) (orb_subset ht h) (orb_stable l) ⟨l,self_mem_orb l⟩
      (hc.enlarge (Set.ncard_le_ncard (diff_subset_nbrs (self_mem_orb l))))
  by_cases h : ∃ l ∈ F, 3 ≤ Nat.card l
  case neg =>
    exact finish F (Set.Subset.refl _) ht
      (.inl (fun l h' => lt_of_not_ge (fun e => h ⟨l,h',e⟩)))
  obtain ⟨l,hlf,hls⟩ := h
  have hla := orb_subset ht hlf
  rcases orbit_dichotomy l hls (sub_linear hl hla) with hc|he
  · exact single l hlf hc
  by_cases hh : ∃ m ∈ F, 3 ≤ Nat.card m ∧ m ∉ orb l
  case neg =>
    exact finish F (Set.Subset.refl _) ht (.inr ⟨l,hlf,hls,he,fun m hmf hms =>
      by_contra fun hm => hh ⟨m,hmf,hms,hm⟩⟩)
  obtain ⟨m,hmf,hms,hm⟩ := hh
  have hma := orb_subset ht hmf
  rcases orbit_dichotomy m hms (sub_linear hl hma) with hc|hf
  · exact single m hmf hc
  have hsub := Set.union_subset hla hma
  have hd : Disjoint (diff l) (diff m) :=
    (separate hl hla Set.sdiff_subset (orb_stable l) (stable_sdiff ht (orb_stable l))
      Set.disjoint_sdiff_right).mono (diff_subset_nbrs (self_mem_orb l))
      (diff_subset_nbrs (show m ∈ F \ orb l from ⟨hmf,hm⟩))
  have hc := exceptional_two l m hls hms (sub_linear hl hsub) he hf hd
  refine drop _ hsub (stable_union (orb_stable l) (orb_stable m))
    ⟨l,Or.inl (self_mem_orb l)⟩ (hc.enlarge ?_)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_union_eq hd]
  exact Set.ncard_le_ncard (Set.union_subset
    (diff_subset_nbrs (Or.inl (self_mem_orb l)))
    (diff_subset_nbrs (Or.inr (self_mem_orb m))))

/-- The line chromatic index is bounded by the degree of the point
graph plus one, for invariant linear families with lines of size at least three. -/
theorem abelian_efl (F : Set (Set G)) (hl : Linear F)
    (ht : ∀ l ∈ F, ∀ g, tr g l ∈ F) (hs : ∀ l ∈ F, 3 ≤ Nat.card l) :
    Colorable F (Nat.card {x : G | ∃ l ∈ F, x ∈ diff l} + 1) := by
  apply group_large F hl ht
  rintro T hsub hst (h|⟨l,hlT,hsize,he,honly⟩)
  · refine ⟨fun _ => 0, fun a => ?_⟩
    exact ((h a.val a.2).not_ge (hs _ (hsub a.2))).elim
  have eq : T = orb l :=
    Set.Subset.antisymm (fun m hm => honly m hm (hs m (hsub hm))) (orb_subset hst hlT)
  have hc := exceptional_one l hsize (sub_linear hl (orb_subset ht (hsub hlT))) he
  rw [eq]
  exact hc.enlarge (Nat.add_le_add_right
    (Set.ncard_le_ncard (diff_subset_nbrs (self_mem_orb l))) 1)

/-- In particular, as many colors as points suffice. -/
theorem abelian_efl_card (F : Set (Set G)) (hl : Linear F)
    (ht : ∀ l ∈ F, ∀ g, tr g l ∈ F) (hs : ∀ l ∈ F, 3 ≤ Nat.card l) :
    Colorable F (Fintype.card G) := by
  apply (abelian_efl F hl ht hs).enlarge
  have h : nbrs F ≠ Set.univ := by
    intro e
    obtain ⟨_,_,hn,_⟩ := (show (0 : G) ∈ nbrs F by rw [e]; exact Set.mem_univ _)
    exact hn rfl
  exact (Set.ncard_lt_card h).trans_eq (Nat.card_eq_fintype_card)

#print axioms Erdos19.point_degree
#print axioms Erdos19.abelian_efl
#print axioms Erdos19.abelian_efl_card

end Erdos19
