import ErdosNotes.P19.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card

/-!
# A quotient multigraph for two-point lines

The quotient vertices are the cosets of a subgroup H. A difference a
between points of two distinct cosets describes an entire matching
x ↦ x + a between those cosets. An edge records its two orientations,
including the difference in the original group to distinguish parallel
matchings. One edge coloring of the quotient multigraph frees an entire
palette of |H| colors in each coset.
-/

set_option autoImplicit false

namespace Erdos19
namespace Matching

variable {G : Type*} [AddCommGroup G]
local notation "π" => QuotientAddGroup.mk'

private def arcs (H : AddSubgroup G) (v : G ⧸ H) (a : G) : Set ((G ⧸ H) × G) :=
  {(v, a), (v + π H a, -a)}

private def edges (H : AddSubgroup G) (A : Set G) : Set (Set ((G ⧸ H) × G)) :=
  {e | ∃ v, ∃ a ∈ A, e = arcs H v a}

variable {H : AddSubgroup G} {A : Set G}

private def inc (v : G ⧸ H) (e : ↥(edges H A)) : Prop := ∃ a, (v, a) ∈ e.val

private lemma sep (hd : ∀ a ∈ A, a ∉ H) (v : G ⧸ H) {a : G} (ha : a ∈ A) :
    v ≠ v + π H a := by
  intro he
  have hz : π H a = 0 := add_left_cancel (he.symm.trans (add_zero v).symm)
  exact hd a ha ((QuotientAddGroup.eq_zero_iff a).mp hz)

private lemma inc_iff (v w : G ⧸ H) (a : G) (ha : a ∈ A) :
    inc w (A := A) ⟨arcs H v a, v, a, ha, rfl⟩ ↔ w = v ∨ w = v + π H a := by
  constructor
  · rintro ⟨b, hb⟩
    rcases Set.mem_insert_iff.mp hb with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst (Set.mem_singleton_iff.mp h))
  rintro (rfl | rfl)
  · exact ⟨a, Set.mem_insert _ _⟩
  exact ⟨-a, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩

private lemma two_ends (hd : ∀ a ∈ A, a ∉ H) (e : ↥(edges H A)) :
    Nat.card {v // inc v e} = 2 := by
  rcases e with ⟨_, v, a, ha, rfl⟩
  have he : {w | inc w (A := A) ⟨arcs H v a, v, a, ha, rfl⟩} = {v, v + π H a} := by
    ext w
    exact (inc_iff v w a ha).trans (by simp)
  exact (Nat.card_coe_set_eq _).trans (he ▸ Set.ncard_pair (sep hd v ha))

private lemma orient (ha : ∀ a ∈ A, -a ∈ A) (v : G ⧸ H) (e : ↥(edges H A))
    (h : inc v e) : ∃ a ∈ A, e.val = arcs H v a := by
  rcases e with ⟨_, u, a, hmem, rfl⟩
  rcases (inc_iff u v a hmem).mp h with rfl | rfl
  · exact ⟨a, hmem, rfl⟩
  refine ⟨-a, ha _ hmem, ?_⟩
  change arcs H u a = arcs H (u + π H a) (-a)
  simp only [arcs, map_neg, neg_neg, add_neg_cancel_right]
  exact Set.pair_comm _ _

private lemma unique_label (hd : ∀ a ∈ A, a ∉ H) (v : G ⧸ H) (e : ↥(edges H A))
    {a b : G} (ha : (v, a) ∈ e.val) (hb : (v, b) ∈ e.val) : a = b := by
  rcases e with ⟨_, u, t, ht, rfl⟩
  have hn := sep hd u ht
  change (v, a) ∈ arcs H u t at ha
  change (v, b) ∈ arcs H u t at hb
  simp only [arcs, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at ha hb
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (hb.resolve_right fun h => hn h.1).2.symm
  exact (hb.resolve_left fun h => hn h.1.symm).2.symm

private lemma degree [Finite G] (ha : ∀ a ∈ A, -a ∈ A) (v : G ⧸ H) :
    Nat.card {e : ↥(edges H A) // inc v e} ≤ Nat.card A := by
  let f : A → {e : ↥(edges H A) // inc v e} := fun a =>
    ⟨⟨arcs H v a.val, v, a.val, a.property, rfl⟩, ⟨a.val, Set.mem_insert _ _⟩⟩
  refine Nat.card_le_card_of_surjective f ?_
  rintro ⟨e, he⟩
  obtain ⟨a, hmem, heq⟩ := orient ha v e he
  exact ⟨⟨a, hmem⟩, Subtype.ext (Subtype.ext heq.symm)⟩

/-- All the differences giving a fixed displacement in the quotient
belong to one coset and can be indexed by H itself. -/
private lemma coset_embed (H : AddSubgroup G) (v : G ⧸ H) :
    Nonempty ({a // π H a = v} ↪ H) := by
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective H v
  have good (x : {a // π H a = v}) : x.val - b ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change π H (x.val - b) = 0
    rw [map_sub, x.property, hb, sub_self]
  exact ⟨⟨fun x => ⟨x.val - b, good x⟩, fun _ _ he =>
    Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))⟩⟩

private lemma multiplicity [Finite G] (ha : ∀ a ∈ A, -a ∈ A)
    (v w : G ⧸ H) (hne : v ≠ w) :
    Nat.card {e : ↥(edges H A) // inc v e ∧ inc w e} ≤ Nat.card H := by
  let B := {e : ↥(edges H A) // inc v e ∧ inc w e}
  have known (e : B) : ∃ a ∈ A, e.val.val = arcs H v a ∧ π H a = w - v := by
    obtain ⟨a, hmem, he⟩ := orient ha v e.val e.property.1
    have hu : e.val = ⟨arcs H v a, v, a, hmem, rfl⟩ := Subtype.ext he
    have hw := (inc_iff v w a hmem).mp (hu ▸ e.property.2)
    exact ⟨a, hmem, he, by rw [hw.resolve_left hne.symm]; simp⟩
  choose a _ he hp using known
  obtain ⟨embed⟩ := coset_embed H (w-v)
  refine Nat.card_le_card_of_injective (fun e : B => embed ⟨a e,hp e⟩) ?_
  intro e f hef
  have h : a e = a f := congrArg Subtype.val (embed.injective hef)
  exact Subtype.ext (Subtype.ext (by rw [he e, he f, h]))

/-- For every point reserve a color not seen on any quotient edge
incident with its coset. Points in a common coset have distinct
reserved colors. -/
private lemma reserve [Finite G] (ha : ∀ a ∈ A, -a ∈ A)
    (c : ↥(edges H A) → Fin (Nat.card A + Nat.card H)) :
    ∃ r : G → Fin (Nat.card A + Nat.card H),
      (∀ x y, π H x = π H y → r x = r y → x = y) ∧
      (∀ x e, inc (π H x) e → c e ≠ r x) := by
  classical
  let : Finite (G ⧸ H) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective H)
  let k := Nat.card A + Nat.card H
  let used (v : G ⧸ H) : Set (Fin k) := c '' {e | inc v e}
  have unused (v : G ⧸ H) : Nonempty ({x // π H x = v} ↪ ↥((used v)ᶜ)) := by
    obtain ⟨index⟩ := coset_embed H v
    let _ := Fintype.ofFinite H
    have hu : Nat.card (used v) ≤ Nat.card A := by
      exact (Nat.card_image_le (Set.toFinite _)).trans (degree ha v)
    rw [Nat.card_eq_fintype_card] at hu
    have hs : Fintype.card H ≤ Fintype.card ↥((used v)ᶜ) := by
      rw [Fintype.card_compl_set, Fintype.card_fin, ← Nat.card_eq_fintype_card]
      dsimp only [k]
      omega
    obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le hs
    exact ⟨index.trans t⟩
  let p := fun v => Classical.choice (unused v)
  let r (x : G) := (p (π H x) ⟨x, rfl⟩).val
  have hr (x : G) (v : G ⧸ H) (h : π H x = v) : r x = (p v ⟨x, h⟩).val := by
    subst v
    rfl
  refine ⟨r, ?_, ?_⟩
  · intro x y he hc
    rw [hr x _ he, hr y _ rfl] at hc
    exact congrArg Subtype.val ((p _).injective (Subtype.ext hc))
  intro x e he heq
  exact (p (π H x) ⟨x, rfl⟩).property ⟨e, he, heq⟩

/-- Each original pair maps to a single quotient edge. At either
endpoint its other endpoint can be recovered from the orientation. -/
private lemma pair_label {x y : G} (h : y - x ∈ A) :
    ∃ e : ↥(edges H A), ∀ z ∈ ({x,y} : Set G),
      ∃ a : G, (π H z,a) ∈ e.val ∧ ({x,y} : Set G) = {z,z+a} := by
  refine ⟨⟨arcs H (π H x) (y-x), π H x, y-x, h, rfl⟩, ?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact ⟨y-z,Set.mem_insert _ _,by simp⟩
  obtain rfl := Set.mem_singleton_iff.mp hz
  refine ⟨-(z-x), Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_), ?_⟩
  · simp
  rw [← sub_eq_add_neg, sub_sub_cancel]
  exact Set.pair_comm _ _

/-- A translate in the one remaining orbit can be indexed by a point
of its own coset. -/
private lemma plane_label {l : Set G} (hl : l.Nonempty)
    (hs : ∀ t ∈ diff l, t ∈ H) :
    ∃ b : G, ∀ e ∈ orb l, ∃ y, e = tr (y - b) l ∧
      ∀ x ∈ e, π H x = π H y := by
  obtain ⟨b,hb⟩ := hl
  refine ⟨b,?_⟩
  rintro _ ⟨t,rfl⟩
  refine ⟨t+b, by rw [add_sub_cancel_right], ?_⟩
  intro x hx
  by_cases he : x = t + b
  · rw [he]
  have hm : x - (t+b) ∈ H := hs _ ⟨sub_ne_zero.mpr he,x-t,hx,b,hb,by abel⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hm

/-- A quotient coloring and the unused colors at each coset suffice
for the whole family. -/
private lemma lift [Finite G] (F : Set (Set G)) (l : Set G)
    (hf : ∀ e ∈ F, ∃ x y, e = {x,y} ∧ y - x ∈ A)
    (ha : ∀ a ∈ A, -a ∈ A) (hd : ∀ a ∈ A, a ∉ H) (hl : l.Nonempty)
    (hs : ∀ t ∈ diff l, t ∈ H)
    (c : ↥(edges H A) → Fin (Nat.card A + Nat.card H))
    (hc : ∀ v, Set.InjOn c {e | inc v e}) :
    Colorable (F ∪ orb l) (Nat.card A + Nat.card H) := by
  obtain ⟨r, hr, hrc⟩ := reserve ha c
  obtain ⟨b,hb⟩ := plane_label hl hs
  have assign (s : ↥(F ∪ orb l)) :
      ∃ k : Fin (Nat.card A + Nat.card H),
        (∃ e, c e = k ∧ ∀ x ∈ s.val, ∃ a, (π H x,a) ∈ e.val ∧ s.val = {x,x+a}) ∨
        (∃ y, r y = k ∧ s.val = tr (y-b) l ∧ ∀ x ∈ s.val, π H x = π H y) := by
    rcases s.property with h | h
    · obtain ⟨x,y,hxy,ha'⟩ := hf _ h
      obtain ⟨e,he⟩ := pair_label (H:=H) ha'
      exact ⟨c e,Or.inl ⟨e,rfl,by rw [hxy]; exact he⟩⟩
    obtain ⟨y,hy⟩ := hb _ h
    exact ⟨r y,Or.inr ⟨y,rfl,hy⟩⟩
  choose color witness using assign
  refine ⟨color, ?_⟩
  intro s t x hxs hxt hst
  rcases witness s with ⟨e,ce,he⟩ | ⟨y,cy,hy,hu⟩ <;>
    rcases witness t with ⟨f,cf,hf'⟩ | ⟨z,cz,hz,hv⟩
  · obtain ⟨a,hax,hsa⟩ := he x hxs
    obtain ⟨b,hbx,htb⟩ := hf' x hxt
    have hef := hc (π H x) (show inc (π H x) e from ⟨a,hax⟩)
      (show inc (π H x) f from ⟨b,hbx⟩) (ce.trans (hst.trans cf.symm))
    subst f
    have hab := unique_label hd _ _ hax hbx
    exact Subtype.ext (hsa.trans (hab ▸ htb.symm))
  · obtain ⟨a,hax,_⟩ := he x hxs
    have hi : inc (π H x) e := ⟨a,hax⟩
    rw [hv x hxt] at hi
    exact (hrc z e hi (ce.trans (hst.trans cz.symm))).elim
  · obtain ⟨a,hax,_⟩ := hf' x hxt
    have hi : inc (π H x) f := ⟨a,hax⟩
    rw [hu x hxs] at hi
    exact (hrc y f hi (cf.trans (hst.symm.trans cy.symm))).elim
  have he := hr y z ((hu x hxs).symm.trans (hv x hxt)) (cy.trans (hst.trans cz.symm))
  subst z
  exact Subtype.ext (hy.trans hz.symm)

end Matching

universe u

/-- The multigraph edge-coloring bound used in the quotient argument. -/
def MultiVizing : Prop := ∀ {V E : Type u} [Finite V] [Finite E] {d q : ℕ}
    (P : V → E → Prop), (∀ e, Nat.card {v // P v e} = 2) →
    (∀ v, Nat.card {e // P v e} ≤ d) →
    (∀ v w, v ≠ w → Nat.card {e // P v e ∧ P w e} ≤ q) →
    ∃ c : E → Fin (d+q), ∀ v, Set.InjOn c {e | P v e}

variable {G : Type u} [AddCommGroup G] [Finite G]

open Matching in
/-- Two-point lines and one exceptional orbit can share one palette.
The exceptional orbit is only required to lie in the cosets of H. -/
theorem edges_plane (hv : MultiVizing.{u}) (F : Set (Set G)) (A : Set G)
    (l : Set G) (H : AddSubgroup G)
    (hf : ∀ e ∈ F, ∃ x y, e = {x,y} ∧ y - x ∈ A)
    (ha : ∀ a ∈ A, -a ∈ A) (hd : ∀ a ∈ A, a ∉ H)
    (hl : l.Nonempty) (hs : ∀ t ∈ diff l, t ∈ H) :
    Colorable (F ∪ orb l) (Nat.card A + Nat.card H) := by
  let : Finite (G ⧸ H) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective H)
  obtain ⟨c,hc⟩ := hv (inc (H:=H) (A:=A)) (two_ends hd) (degree ha) (multiplicity ha)
  exact Matching.lift F l hf ha hd hl hs c hc

/-- Take the zero subgroup for a family made only of pairs. -/
theorem edges_only (hv : MultiVizing.{u}) (F : Set (Set G)) (A : Set G)
    (hf : ∀ e ∈ F, ∃ x y, e = {x,y} ∧ y - x ∈ A)
    (ha : ∀ a ∈ A, -a ∈ A) (h0 : 0 ∉ A) : Colorable F (Nat.card A + 1) := by
  have hd : ∀ a ∈ A, a ∉ (⊥ : AddSubgroup G) := by
    intro a h he
    exact h0 (AddSubgroup.mem_bot.mp he ▸ h)
  have hs : ∀ t ∈ diff ({0} : Set G), t ∈ (⊥ : AddSubgroup G) := by
    rintro _ ⟨_,x,hx,y,hy,rfl⟩
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, sub_self]
    exact AddSubgroup.zero_mem _
  have h := edges_plane hv F A {0} ⊥ hf ha hd (Set.singleton_nonempty _) hs
  rw [show Nat.card (⊥ : AddSubgroup G) = 1 from Nat.card_unique] at h
  obtain ⟨c,hc⟩ := h
  refine ⟨fun e => c ⟨e.val,Or.inl e.property⟩, fun s t x hx hy he => ?_⟩
  have hEq := congrArg Subtype.val (hc ⟨s.val,Or.inl s.property⟩
    ⟨t.val,Or.inl t.property⟩ x hx hy he)
  exact Subtype.ext hEq

#print axioms Erdos19.edges_plane
#print axioms Erdos19.edges_only

end Erdos19
