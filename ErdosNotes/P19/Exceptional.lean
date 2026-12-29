import ErdosNotes.P19.Coordinates
import ErdosNotes.P19.Geometry
import ErdosNotes.P19.Regular

/-!
# Coloring the exceptional orbits

Two exceptional orbits with disjoint nonzero differences split into
copies of the Cartesian product of two projective planes. We use the
larger plane's translation action to color both orbits at once.
-/

set_option autoImplicit false

namespace Erdos19
open Configuration

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Index the translates in each coset by the corresponding subgroup,
reusing the same palette on all cosets. -/
theorem exceptional_one (l : Set G) (hs : 3 ≤ Nat.card l)
    (hl : Linear (orb l)) (he : Exceptional l) :
    Colorable (orb l) (Nat.card (diff l) + 1) := by
  classical
  obtain ⟨A⟩ := Layer.of_exceptional hs hl he
  obtain ⟨r,hr,hcos⟩ := representatives A.H
  have ex : ∀ a : orb l, ∃ i : A.H, ∀ x ∈ a.val, tr (i.val + r (x - A.o)) l = a.val := by
    rintro ⟨_,⟨g,rfl⟩⟩
    refine ⟨⟨g-r g,hr g⟩,?_⟩
    intro x hx
    have hg : x - A.o - g ∈ A.H := by
      rw [show x - A.o - g = x - g - A.o by abel]
      exact A.sub_mem hx
    change tr (g - r g + r (x - A.o)) l = tr g l
    rw [hcos _ _ hg,sub_add_cancel]
  choose idx hi using ex
  rw [A.card_diff,Nat.card_eq_fintype_card]
  refine ⟨Fintype.equivFin A.H ∘ idx,?_⟩
  intro a b x hxa hxb e
  have eq := (Fintype.equivFin A.H).injective e
  apply Subtype.ext
  rw [← hi a x hxa,eq,hi b x hxb]

namespace Layer

variable {l m : Set G} (A : Layer l) (B : Layer m)

omit [Fintype G] in
private theorem separate (hd : Disjoint (diff l) (diff m)) :
    ∀ z, z ∈ A.H → z ∈ B.H → z = 0 := by
  rw [A.span,B.span] at hd
  intro z hz hz'
  by_contra hn
  exact Set.disjoint_left.mp hd (show z ∈ {x : G | x ∈ A.H ∧ x ≠ 0} from ⟨hz,hn⟩) ⟨hz',hn⟩

include A B in
private theorem color_pair (hd : Disjoint (diff l) (diff m))
    (hsize : Nat.card (diff m) ≤ Nat.card (diff l)) :
    Colorable (orb l ∪ orb m) (Nat.card (diff l) + 1) := by
  classical
  let : Membership A.H A.H := A.inc
  let : Membership B.H B.H := B.inc
  let : ProjectivePlane A.H A.H := A.plane
  let : ProjectivePlane B.H B.H := B.plane
  obtain ⟨C⟩ := Coordinates.exist (A.separate B hd)
  have hc : Fintype.card B.H ≤ Fintype.card A.H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← A.card_diff,← B.card_diff]
    omega
  have sym : ∀ i j k : A.H, i+j ∈ i+k ↔ j ∈ k := by
    intro i j k
    change A.has ((i+j)-(i+k)) ↔ A.has (j-k)
    rw [show (i+j)-(i+k) = j-k by abel]
  obtain ⟨c,hc'⟩ := sharp_upper A.H A.H B.H B.H
    (translated (Equiv.refl A.H) (Equiv.refl A.H) sym) hc
  -- In each coset r + H + K the grid labels determine a unique line.
  let decode (x : G) : Edge A.H A.H B.H B.H → Set G :=
    fun e => match e with
    | .inl (i,j) => tr (i.val + j.val + C.r x - A.o) l
    | .inr (i,j) => tr (i.val + j.val + C.r x - B.o) m
  have ex : ∀ s : (orb l ∪ orb m : Set (Set G)), ∃ t : Edge A.H A.H B.H B.H,
      ∀ x ∈ s.val, Incident (C.u x,C.v x) t ∧ decode x t = s.val := by
    rintro ⟨_,⟨g,rfl⟩|⟨g,rfl⟩⟩
    · refine ⟨.inl (C.u (g+A.o),C.v (g+A.o)),?_⟩
      intro x hx
      have h : x - (g+A.o) ∈ A.H := by rw [sub_add_eq_sub_sub]; exact A.sub_mem hx
      obtain ⟨hr,hv,hu⟩ := C.along_left h
      refine ⟨⟨?_,hv⟩,?_⟩
      · change (C.u x).val - (C.u (g+A.o)).val + A.o ∈ l
        rw [hu,sub_add_eq_sub_sub,sub_add_cancel]
        exact hx
      change tr ((C.u (g+A.o)).val + (C.v (g+A.o)).val + C.r x - A.o) l = tr g l
      rw [hr,C.decomp,sub_add_cancel,add_sub_cancel_right]
    refine ⟨.inr (C.u (g+B.o),C.v (g+B.o)),?_⟩
    intro x hx
    have h : x - (g+B.o) ∈ B.H := by rw [sub_add_eq_sub_sub]; exact B.sub_mem hx
    obtain ⟨hr,hu,hv⟩ := C.along_right h
    refine ⟨⟨hu,?_⟩,?_⟩
    · change (C.v x).val - (C.v (g+B.o)).val + B.o ∈ m
      rw [hv,sub_add_eq_sub_sub,sub_add_cancel]
      exact hx
    change tr ((C.u (g+B.o)).val + (C.v (g+B.o)).val + C.r x - B.o) m = tr g m
    rw [hr,C.decomp,sub_add_cancel,add_sub_cancel_right]
  choose tag ht using ex
  rw [A.card_diff,Nat.card_eq_fintype_card]
  refine ⟨c ∘ tag,?_⟩
  intro s t x hxs hxt e
  have h₁ := ht s x hxs
  have h₂ := ht t x hxt
  have eq := hc' (C.u x,C.v x) (tag s) (tag t) h₁.1 h₂.1 e
  exact Subtype.ext (h₁.2.symm.trans ((congrArg (decode x) eq).trans h₂.2))

end Layer

/-- Two exceptional orbits can share the entire smaller palette. -/
theorem exceptional_two_sharp (l m : Set G) (hs : 3 ≤ Nat.card l) (ht : 3 ≤ Nat.card m)
    (hl : Linear (orb l ∪ orb m)) (he : Exceptional l) (hf : Exceptional m)
    (hd : Disjoint (diff l) (diff m)) :
    Colorable (orb l ∪ orb m) (max (Nat.card (diff l)+1) (Nat.card (diff m)+1)) := by
  obtain ⟨A⟩ := Layer.of_exceptional hs
    (fun a ha b hb => hl a (Or.inl ha) b (Or.inl hb)) he
  obtain ⟨B⟩ := Layer.of_exceptional ht
    (fun a ha b hb => hl a (Or.inr ha) b (Or.inr hb)) hf
  rcases le_total (Nat.card (diff m)) (Nat.card (diff l)) with h|h
  · rw [max_eq_left (Nat.add_le_add_right h 1)]
    exact A.color_pair B hd h
  rw [max_eq_right (Nat.add_le_add_right h 1),Set.union_comm]
  exact B.color_pair A hd.symm h

private theorem diff_positive (l : Set G) (hs : 3 ≤ Nat.card l) : 1 ≤ Nat.card (diff l) := by
  classical
  rw [Nat.card_eq_fintype_card] at hs ⊢
  obtain ⟨⟨a,b,h⟩⟩ := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card l)
  have hne : a.val ≠ b.val := fun e => h (Subtype.ext e)
  exact Fintype.card_pos_iff.mpr ⟨⟨a.val-b.val,sub_ne_zero.mpr hne,a.val,a.property,
    b.val,b.property,rfl⟩⟩

/-- In particular, the union uses at most the sum of its degree
contributions. -/
theorem exceptional_two (l m : Set G) (hs : 3 ≤ Nat.card l) (ht : 3 ≤ Nat.card m)
    (hl : Linear (orb l ∪ orb m)) (he : Exceptional l) (hf : Exceptional m)
    (hd : Disjoint (diff l) (diff m)) :
    Colorable (orb l ∪ orb m) (Nat.card (diff l) + Nat.card (diff m)) := by
  obtain ⟨c,hc⟩ := exceptional_two_sharp l m hs ht hl he hf hd
  have h₁ := diff_positive l hs
  have h₂ := diff_positive m ht
  have h : max (Nat.card (diff l)+1) (Nat.card (diff m)+1) ≤
      Nat.card (diff l) + Nat.card (diff m) := by omega
  exact ⟨Fin.castLE h ∘ c, fun a b x ha hb e => hc a b x ha hb
    (Fin.ext (congrArg (@Fin.val (Nat.card (diff l) + Nat.card (diff m))) e))⟩

/-- Each of the |H| translates indexed by H must have a different
color, even if the family also contains other lines. -/
theorem exceptional_lower (l : Set G) (he : Exceptional l) {F : Set (Set G)}
    (hs : orb l ⊆ F) {k : ℕ} (hc : Colorable F k) :
    Nat.card (diff l) + 1 ≤ k := by
  classical
  obtain ⟨hi,H,hH⟩ := he
  obtain ⟨c,hc⟩ := hc
  let L : H → F := fun g => ⟨tr g.val l,hs ⟨g.val,rfl⟩⟩
  have inj : Function.Injective (c ∘ L) := by
    intro g h eq
    by_contra hn
    have hg : g.val ≠ h.val := fun e => hn (Subtype.ext e)
    have hd : g.val - h.val ∈ diff l := by
      rw [hH]
      exact ⟨H.sub_mem g.property h.property,sub_ne_zero.mpr hg⟩
    obtain ⟨_,a,ha,b,hb,hab⟩ := hd
    have h₁ : b + g.val ∈ (L g).val := by
      change b + g.val - g.val ∈ l
      rwa [add_sub_cancel_right]
    have h₂ : b + g.val ∈ (L h).val := by
      change b + g.val - h.val ∈ l
      rw [add_sub_assoc,hab,add_sub_cancel]
      exact ha
    exact hg (hi (congrArg Subtype.val (hc _ _ _ h₁ h₂ eq)))
  have hcard : Nat.card (diff l) + 1 = Nat.card H := by
    rw [hH]
    exact Set.ncard_sdiff_singleton_add_one (show (0 : G) ∈ (H : Set G) from H.zero_mem)
  rw [hcard,Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective _ inj).trans_eq (Fintype.card_fin _)

/-- The upper bound for a pair of exceptional orbits is exact. -/
theorem exceptional_two_exact (l m : Set G) (hs : 3 ≤ Nat.card l) (ht : 3 ≤ Nat.card m)
    (hl : Linear (orb l ∪ orb m)) (he : Exceptional l) (hf : Exceptional m)
    (hd : Disjoint (diff l) (diff m)) (k : ℕ) :
    Colorable (orb l ∪ orb m) k ↔ max (Nat.card (diff l)+1) (Nat.card (diff m)+1) ≤ k := by
  constructor
  · intro hc
    exact max_le (exceptional_lower l he Set.subset_union_left hc)
      (exceptional_lower m hf Set.subset_union_right hc)
  intro hk
  obtain ⟨c,hc⟩ := exceptional_two_sharp l m hs ht hl he hf hd
  exact ⟨Fin.castLE hk ∘ c,fun a b x hxa hxb eq =>
    hc _ _ _ hxa hxb (Fin.ext (congrArg (@Fin.val k) eq))⟩

#print axioms Erdos19.exceptional_two_exact
#print axioms Erdos19.exceptional_one
#print axioms Erdos19.exceptional_two_sharp
#print axioms Erdos19.exceptional_two
end Erdos19
