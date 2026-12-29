import ErdosNotes.P19.Global
import ErdosNotes.P19.Quotient
import ErdosNotes.P19.Vizing

/-!
# Translation-invariant linear families of all line sizes

After grouping the large orbits, only two-point lines and possibly one
exceptional orbit remain. The quotient coloring handles this residual
family within the point degree plus one.
-/

set_option autoImplicit false

namespace Erdos19
open Grouping

variable {G : Type*} [AddCommGroup G]

private theorem edges_shape {T : Set (Set G)} (hs : ∀ l ∈ T, Nat.card l = 2) :
    ∀ e ∈ T, ∃ x y, e = {x,y} ∧ y - x ∈ nbrs T := by
  intro e he
  obtain ⟨x,y,hne,eq⟩ := Set.ncard_eq_two.mp (hs e he)
  refine ⟨x,y,eq,e,he,sub_ne_zero.mpr hne.symm,y,?_,x,?_,rfl⟩ <;> simp [eq]

private theorem nbrs_neg (T : Set (Set G)) : ∀ x ∈ nbrs T, -x ∈ nbrs T := by
  rintro x ⟨l,hl,hx,a,ha,b,hb,e⟩
  exact ⟨l,hl,neg_ne_zero.mpr hx,b,hb,a,ha,by rw [e,neg_sub]⟩

private theorem not_zero_nbrs (T : Set (Set G)) : 0 ∉ nbrs T := by
  rintro ⟨_,_,h,_⟩
  exact h rfl

variable [Fintype G]

private theorem final_plane (T : Set (Set G)) (hl : Linear T) (ht : Stable T)
    (hs : ∀ l ∈ T, 2 ≤ Nat.card l)
    (l : Set G) (hlT : l ∈ T) (hsize : 3 ≤ Nat.card l) (he : Exceptional l)
    (honly : ∀ m ∈ T, 3 ≤ Nat.card m → m ∈ orb l) :
    Colorable T (Nat.card (nbrs T) + 1) := by
  obtain ⟨_,H,hH⟩ := he
  let R := T \ orb l
  have ha := orb_subset ht hlT
  have hr : R ⊆ T := Set.sdiff_subset
  have small : ∀ e ∈ R, Nat.card e = 2 := by
    intro e hep
    have hge := hs _ hep.1
    have hlt : ¬ 3 ≤ Nat.card e := fun h => hep.2 (honly _ hep.1 h)
    omega
  have hd : Disjoint (nbrs R) (diff l) :=
    (separate hl hr ha (stable_sdiff ht (orb_stable l)) (orb_stable l)
      Set.disjoint_sdiff_left).mono_right (diff_subset_nbrs (self_mem_orb l))
  have miss : ∀ a ∈ nbrs R, a ∉ H := by
    intro a ha' hmem
    apply Set.disjoint_left.mp hd ha'
    rw [hH]
    exact ⟨hmem, fun e => not_zero_nbrs R (e ▸ ha')⟩
  have hn : l.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.card_coe_set_eq, Set.ncard_empty] at hsize
    omega
  have hdiff : ∀ t ∈ diff l, t ∈ H := fun _ h => (hH ▸ h : _ ∈ {x | x ∈ H ∧ x ≠ 0}).1
  have hc := edges_plane (@vizing) R (nbrs R) l H (edges_shape small) (nbrs_neg R) miss hn hdiff
  have eq : R ∪ orb l = T := Set.sdiff_union_of_subset ha
  have card : Nat.card H = Nat.card (diff l) + 1 := by
    rw [hH]
    exact (Set.ncard_sdiff_singleton_add_one (show (0 : G) ∈ (H : Set G) from H.zero_mem)).symm
  have hin : nbrs R ∪ diff l ⊆ nbrs T := by
    rintro x (⟨m,hm,hx⟩|hx)
    · exact ⟨m,hr hm,hx⟩
    exact ⟨l,hlT,hx⟩
  have hle := Set.ncard_le_ncard hin
  rw [Set.ncard_union_eq hd] at hle
  rw [eq,card,← Nat.add_assoc] at hc
  exact hc.enlarge (Nat.add_le_add_right hle 1)

/-- The line chromatic index is bounded by the degree of the point
graph plus one, including when lines of size two occur. -/
theorem abelian_efl_full (F : Set (Set G)) (hl : Linear F)
    (ht : ∀ l ∈ F, ∀ g, tr g l ∈ F) (hs : ∀ l ∈ F, 2 ≤ Nat.card l) :
    Colorable F (Nat.card {x : G | ∃ l ∈ F, x ∈ diff l} + 1) := by
  apply group_large F hl ht
  rintro T hsub hst (h|⟨l,hlT,hsize,he,honly⟩)
  · have small : ∀ e ∈ T, Nat.card e = 2 := by
      intro e he
      have := hs e (hsub he)
      have := h e he
      omega
    exact edges_only (@vizing) T (nbrs T) (edges_shape small) (nbrs_neg T) (not_zero_nbrs T)
  exact final_plane T (sub_linear hl hsub) hst
    (fun m hm => hs m (hsub hm)) l hlT hsize he honly

/-- As many colors as points suffice, with no uniformity requirement. -/
theorem abelian_efl_full_card (F : Set (Set G)) (hl : Linear F)
    (ht : ∀ l ∈ F, ∀ g, tr g l ∈ F) (hs : ∀ l ∈ F, 2 ≤ Nat.card l) :
    Colorable F (Fintype.card G) := by
  apply (abelian_efl_full F hl ht hs).enlarge
  have h : nbrs F ≠ Set.univ := fun e => not_zero_nbrs F (e.symm ▸ Set.mem_univ _)
  exact (Set.ncard_lt_card h).trans_eq (Nat.card_eq_fintype_card)

#print axioms Erdos19.abelian_efl_full
#print axioms Erdos19.abelian_efl_full_card

section Partial

/-- Adjoin all translates. The set of nonzero differences does not grow. -/
def completion (F : Set (Set G)) : Set (Set G) := {a | ∃ l ∈ F, a ∈ orb l}

omit [Fintype G] in
theorem completion_stable (F : Set (Set G)) : Stable (completion F) := by
  rintro a ⟨l,h,ha⟩ g
  exact ⟨l,h,orb_stable l a ha g⟩

omit [Fintype G] in
theorem nbrs_completion (F : Set (Set G)) : nbrs (completion F) = nbrs F := by
  ext x
  constructor
  · rintro ⟨_,⟨l,h,g,rfl⟩,hne,a,ha,b,hb,e⟩
    exact ⟨l,h,hne,a-g,ha,b-g,hb,by rw [sub_sub_sub_cancel_right,e]⟩
  rintro ⟨l,h,hx⟩
  exact ⟨l,⟨l,h,self_mem_orb l⟩,hx⟩

omit [Fintype G] in
private theorem tr_card (l : Set G) (g : G) : Nat.card (tr g l) = Nat.card l := by
  have e : tr g l = (fun x => x+g) '' l := by
    ext x
    constructor
    · intro hx
      exact ⟨x-g,hx,sub_add_cancel x g⟩
    rintro ⟨y,hy,rfl⟩
    simpa [tr] using hy
  rw [e,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ (fun _ _ h => add_right_cancel h)]
  rfl

omit [Fintype G] in
private theorem match_large {F : Set (Set G)} (hl : Linear F)
    (ht : ∀ l ∈ F, 3 ≤ Nat.card l → ∀ g, tr g l ∈ F)
    {l m : Set G} (hlf : l ∈ F) (hmf : m ∈ F) (hb : 3 ≤ Nat.card l)
    {g h x y : G} (hxl : x ∈ tr g l) (hyl : y ∈ tr g l)
    (hxm : x ∈ tr h m) (hym : y ∈ tr h m) (hne : x ≠ y) :
    tr g l = tr h m := by
  have hx : x-h ∈ tr (g-h) l := by
    change x-h-(g-h) ∈ l
    rw [sub_sub_sub_cancel_right]
    exact hxl
  have hy : y-h ∈ tr (g-h) l := by
    change y-h-(g-h) ∈ l
    rw [sub_sub_sub_cancel_right]
    exact hyl
  have e := (hl _ (ht l hlf hb (g-h)) _ hmf _ hx _ hy hxm hym).resolve_left
    (fun he => hne (sub_left_inj.mp he))
  rw [← e,tr_tr,show h + (g-h) = g by abel]

omit [AddCommGroup G] in
private theorem pair_at_most_two {l : Set G} (h : Nat.card l < 3)
    {x y : G} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : l = {x,y} := by
  have hp : ({x,y} : Set G) ⊆ l :=
    Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have hc : ({x,y} : Set G).ncard = 2 := Set.ncard_eq_two.mpr ⟨x,y,hne,rfl⟩
  exact (Set.eq_of_subset_of_ncard_le hp (hc.symm ▸ Nat.le_of_lt_succ h)).symm

/-- Translating arbitrary two-point lines does not break linearity if
the lines of size at least three are already invariant. When a large
line is involved, translate both lines back until the other line lies
in the original family. -/
theorem completion_linear (F : Set (Set G)) (hl : Linear F)
    (ht : ∀ l ∈ F, 3 ≤ Nat.card l → ∀ g, tr g l ∈ F) :
    Linear (completion F) := by
  rintro _ ⟨l,hlf,g,rfl⟩ _ ⟨m,hmf,h,rfl⟩ x hxl y hyl hxm hym
  by_cases e : x = y
  · exact Or.inl e
  right
  by_cases h₁ : 3 ≤ Nat.card l
  · exact match_large hl ht hlf hmf h₁ hxl hyl hxm hym e
  by_cases h₂ : 3 ≤ Nat.card m
  · exact (match_large hl ht hmf hlf h₂ hxm hym hxl hyl e).symm
  have ha : Nat.card (tr g l) < 3 := by rw [tr_card]; exact lt_of_not_ge h₁
  have hb : Nat.card (tr h m) < 3 := by rw [tr_card]; exact lt_of_not_ge h₂
  exact (pair_at_most_two ha hxl hyl e).trans (pair_at_most_two hb hxm hym e).symm

/-- A partial collection of translation orbits suffices whenever its
completion is linear. The bound counts differences already present. -/
theorem abelian_efl_completion (F : Set (Set G)) (hl : Linear (completion F))
    (hs : ∀ l ∈ F, 2 ≤ Nat.card l) :
    Colorable F (Nat.card (nbrs F) + 1) := by
  have hs' : ∀ l ∈ completion F, 2 ≤ Nat.card l := by
    rintro _ ⟨l,h,g,rfl⟩
    rw [tr_card]
    exact hs l h
  have h := abelian_efl_full _ hl (completion_stable F) hs'
  change Colorable (completion F) (Nat.card (nbrs (completion F)) + 1) at h
  rw [nbrs_completion] at h
  obtain ⟨c,hc⟩ := h
  let i : F → completion F := fun l => ⟨l.val,l.val,l.property,self_mem_orb _⟩
  exact ⟨c ∘ i, fun a b x hxa hxb e =>
    Subtype.ext (congrArg (fun z : completion F => z.val) (hc (i a) (i b) x hxa hxb e))⟩

/-- The two-point lines can be completely arbitrary. The palette has
one more color than the number of nonzero differences. -/
theorem abelian_efl_partial_degree (F : Set (Set G)) (hl : Linear F)
    (ht : ∀ l ∈ F, 3 ≤ Nat.card l → ∀ g, tr g l ∈ F) (hs : ∀ l ∈ F, 2 ≤ Nat.card l) :
    Colorable F (Nat.card (nbrs F) + 1) :=
  abelian_efl_completion F (completion_linear F hl ht) hs

/-- Only the lines containing three or more points need to be invariant
for the bound by the number of points. -/
theorem abelian_efl_partial (F : Set (Set G)) (hl : Linear F)
    (ht : ∀ l ∈ F, 3 ≤ Nat.card l → ∀ g, tr g l ∈ F) (hs : ∀ l ∈ F, 2 ≤ Nat.card l) :
    Colorable F (Fintype.card G) := by
  apply (abelian_efl_partial_degree F hl ht hs).enlarge
  have h : nbrs F ≠ Set.univ := fun e => not_zero_nbrs F (e.symm ▸ Set.mem_univ _)
  exact (Set.ncard_lt_card h).trans_eq (Nat.card_eq_fintype_card)

end Partial

#print axioms Erdos19.abelian_efl_completion
#print axioms Erdos19.abelian_efl_partial_degree
#print axioms Erdos19.abelian_efl_partial

end Erdos19
