import ErdosNotes.P19.Global
import ErdosNotes.P19.Vizing

/-!
# Absorbing the last graph color

A proper large-line coloring using c colors extends over a simple graph
of maximum degree d with only d additional colors, provided the two
endpoints of each graph edge see fewer than c large lines in total.

In particular, suppose the point graph from the large lines is regular
of degree r. Each point then sees at most r/2 large lines. Any bound
of r+1 on their chromatic index gives the Berge–Füredi bound for the
entire family, even when its two-point lines are arbitrary.
-/

set_option autoImplicit false

namespace Erdos19

variable {X : Type*}

/-- Other points sharing a line with x. -/
def neighbors (F : Set (Set X)) (x : X) : Set X :=
  {y | y ≠ x ∧ ∃ l ∈ F, x ∈ l ∧ y ∈ l}

/-- All lines containing x. -/
def star (F : Set (Set X)) (x : X) : Set F := {l | x ∈ l.val}

namespace Absorb
variable [Finite X] {H E : Set (Set X)} {k d : ℕ}

theorem count (H : Set (Set X)) (hl : Linear H)
    (hs : ∀ l ∈ H, k + 1 ≤ Nat.card l) (x : X) :
    Nat.card (star H x) * k ≤ Nat.card (neighbors H x) := by
  classical
  let _ := Fintype.ofFinite X
  have pick (l : star H x) : Nonempty (Fin k ↪ ↥(l.val.val \ {x})) := by
    have h := Set.ncard_sdiff_singleton_add_one (show x ∈ l.val.val from l.property)
    have h' := hs l.val.val l.val.property
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [Nat.card_coe_set_eq] at h'
    omega
  let f := fun l => Classical.choice (pick l)
  have hy (l : star H x) (i : Fin k) : (f l i).val ≠ x :=
    fun h => (f l i).property.2 (Set.mem_singleton_iff.mpr h)
  let g : star H x × Fin k → neighbors H x := fun p =>
    ⟨(f p.1 p.2).val,hy _ _,p.1.val.val,p.1.val.property,p.1.property,
      (f p.1 p.2).property.1⟩
  have inj : Function.Injective g := by
    rintro ⟨l,i⟩ ⟨m,j⟩ h
    have he : (f l i).val = (f m j).val := congrArg Subtype.val h
    have hm : (f l i).val ∈ m.val.val := he.symm ▸ (f m j).property.1
    have eq : l = m := Subtype.ext (Subtype.ext
      ((hl _ l.val.property _ m.val.property _ (f l i).property.1 x l.property
        hm m.property).resolve_left (hy l i)))
    subst m
    exact Prod.ext rfl ((f l).injective (Subtype.ext he))
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective g inj

private theorem reserve (c : H → Fin k) (e : Set X) (he : Nat.card e = 2)
    (h : ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
      Nat.card (star H x) + Nat.card (star H y) < k) :
    ∃ i : Fin k, ∀ l : H, ∀ x ∈ e, x ∈ l.val → c l ≠ i := by
  obtain ⟨x,y,hxy,rfl⟩ := Set.ncard_eq_two.mp he
  let U := (c '' star H x) ∪ (c '' star H y)
  have lt : U.ncard < k :=
    lt_of_le_of_lt ((Set.ncard_union_le _ _).trans (Nat.add_le_add
      (Set.ncard_image_le (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))))
      (h x (by simp) y (by simp) hxy)
  have ex : ∃ i, i ∉ U := by
    by_contra! h
    have hu : U = Set.univ := Set.eq_univ_of_forall h
    rw [hu,Set.ncard_univ,Nat.card_fin] at lt
    exact lt.false
  obtain ⟨i,hi⟩ := ex
  refine ⟨i,fun l z hz hzl eq => hi ?_⟩
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact Or.inl ⟨l,hzl,eq⟩
  obtain rfl := Set.mem_singleton_iff.mp hz
  exact Or.inr ⟨l,hzl,eq⟩

private theorem simple_graph (E : Set (Set X)) (hl : Linear E)
    (he : ∀ e ∈ E, Nat.card e = 2) (hd : ∀ x, Nat.card (star E x) ≤ d) :
    ∃ c : E → Fin (d+1), ∀ x, Set.InjOn c (star E x) := by
  apply vizing (fun x (e : E) => x ∈ e.val) (fun e => he _ e.property) hd
  intro x y hxy
  apply Finite.card_le_one_iff_subsingleton.mpr
  constructor
  rintro ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  exact Subtype.ext (Subtype.ext
    ((hl _ a.property _ b.property x ha y ha' hb hb').resolve_left hxy))

end Absorb

open Absorb

/-- A color class of the second family is a matching. If every line of
that family can choose a color unused on the first family at all its
points, one color can be removed from the sum of the palette sizes. -/
theorem absorb_matching (H E : Set (Set X)) {k d : ℕ}
    (c : H → Fin k) (hc : ∀ a b : H, ∀ x : X,
      x ∈ a.val → x ∈ b.val → c a = c b → a = b)
    (g : E → Fin (d+1)) (hg : ∀ x, Set.InjOn g (star E x))
    (hfree : ∀ e : E, ∃ i : Fin k, ∀ l : H, ∀ x ∈ e.val, x ∈ l.val → c l ≠ i) :
    Colorable (H ∪ E) (k+d) := by
  classical
  choose r hr using hfree
  let f (e : E) : Fin k ⊕ Fin d :=
    if h : (g e).val < d then .inr ⟨(g e).val,h⟩ else .inl (r e)
  have graph (x : X) (a b : E) (ha : x ∈ a.val) (hb : x ∈ b.val)
      (eq : f a = f b) : a = b := by
    apply hg x (show a ∈ star E x from ha) (show b ∈ star E x from hb)
    apply Fin.ext
    unfold f at eq
    split_ifs at eq with h₁ h₂ h₂
    · exact congrArg (fun u : Fin d => u.val) (Sum.inr.inj eq)
    omega
  have cross (x : X) (l : H) (e : E) (hlx : x ∈ l.val) (hex : x ∈ e.val) :
      Sum.inl (c l) ≠ f e := by
    intro eq
    unfold f at eq
    split at eq
    · contradiction
    exact hr e l x hex hlx (Sum.inl.inj eq)
  let color : (H ∪ E : Set (Set X)) → Fin k ⊕ Fin d := fun a =>
    if h : a.val ∈ H then .inl (c ⟨a.val,h⟩) else f ⟨a.val,a.property.resolve_left h⟩
  refine ⟨finSumFinEquiv ∘ color,?_⟩
  intro a b x hxa hxb h
  have eq : color a = color b := finSumFinEquiv.injective h
  unfold color at eq
  split_ifs at eq with ha hb hb
  · exact Subtype.ext (congrArg (fun z : H => z.val)
      (hc ⟨a.val,ha⟩ ⟨b.val,hb⟩ x hxa hxb (Sum.inl.inj eq)))
  · exact (cross x ⟨a.val,ha⟩ ⟨b.val,b.property.resolve_left hb⟩ hxa hxb eq).elim
  · exact (cross x ⟨b.val,hb⟩ ⟨a.val,a.property.resolve_left ha⟩ hxb hxa eq.symm).elim
  exact Subtype.ext (congrArg (fun z : E => z.val)
    (graph x ⟨a.val,a.property.resolve_left ha⟩ ⟨b.val,b.property.resolve_left hb⟩ hxa hxb eq))

/-- The extra graph color from Vizing's theorem is a matching. Each
edge in this matching can independently use a color absent from all
old lines through its two endpoints. -/
theorem absorb_graph [Finite X] (H E : Set (Set X)) {k d : ℕ} (hc : Colorable H k)
    (hl : Linear E) (he : ∀ e ∈ E, Nat.card e = 2) (hd : ∀ x, Nat.card (star E x) ≤ d)
    (hmiss : ∀ e ∈ E, ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
      Nat.card (star H x) + Nat.card (star H y) < k) :
    Colorable (H ∪ E) (k+d) := by
  classical
  obtain ⟨c,hc⟩ := hc
  obtain ⟨g,hg⟩ := simple_graph E hl he hd
  exact absorb_matching H E c hc g hg
    (fun e => reserve c e.val (he _ e.property) (hmiss _ e.property))

#print axioms Erdos19.absorb_graph

/-- The subfamily consisting of the lines of size at least three. -/
def largeLines (F : Set (Set X)) : Set (Set X) :=
  {l | l ∈ F ∧ 3 ≤ Nat.card l}

/-- If the large lines have regular point degree r and can be colored
with r+1 colors, adding arbitrary two-point lines preserves the
Berge–Füredi bound as long as linearity is preserved. -/
theorem berge_furedi_regular_large [Finite X] [Nonempty X] (F : Set (Set X))
    (hl : Linear F) (hs : ∀ l ∈ F, 2 ≤ Nat.card l)
    (r : ℕ) (hr : ∀ x, Nat.card (neighbors (largeLines F) x) = r)
    (hc : Colorable (largeLines F) (r+1))
    (D : ℕ) (hd : ∀ x, Nat.card (neighbors F x) ≤ D) :
    Colorable F (D+1) := by
  let H := largeLines F
  let E := F \ H
  have ha : H ⊆ F := fun _ h => h.1
  have hb : E ⊆ F := Set.sdiff_subset
  have hL := Grouping.sub_linear hl ha
  have hG := Grouping.sub_linear hl hb
  have he : ∀ e ∈ E, Nat.card e = 2 := by
    rintro e ⟨h,h'⟩
    exact le_antisymm (Nat.le_of_lt_succ (by_contra fun ht =>
      h' ⟨h,le_of_not_gt ht⟩)) (hs _ h)
  have bound (x : X) : r + Nat.card (star E x) ≤ D := by
    have hdis : Disjoint (neighbors H x) (neighbors E x) := by
      refine Set.disjoint_left.mpr ?_
      rintro y ⟨hxy,a,haf,hxa,hya⟩ ⟨_,b,hbf,hxb,hyb⟩
      have eq := (hl a (ha haf) b (hb hbf) y hya x hxa hyb hxb).resolve_left hxy
      exact hbf.2 (eq ▸ haf)
    have hsub : neighbors H x ∪ neighbors E x ⊆ neighbors F x := by
      rintro y (⟨h,a,ha',hxa,hya⟩|⟨h,a,ha',hxa,hya⟩)
      · exact ⟨h,a,ha ha',hxa,hya⟩
      exact ⟨h,a,hb ha',hxa,hya⟩
    have hle := (Set.ncard_le_ncard hsub).trans (hd x)
    rw [Set.ncard_union_eq hdis] at hle
    have hcount := Absorb.count E (k := 1) hG (fun e h => (he e h).ge) x
    rw [Nat.mul_one] at hcount
    rw [← hr x]
    exact (Nat.add_le_add_left hcount _).trans hle
  have enough (x : X) : Nat.card (star H x) * 2 ≤ r :=
    (Absorb.count H (k := 2) hL (fun _ h => h.2) x).trans_eq (hr x)
  have graph : ∀ x, Nat.card (star E x) ≤ D-r := by
    intro x
    have h := bound x
    omega
  have hmiss : ∀ e ∈ E, ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
      Nat.card (star H x) + Nat.card (star H y) < r+1 := by
    intro _ _ x _ y _ _
    have hx := enough x
    have hy := enough y
    omega
  have h := absorb_graph H E hc hG he graph hmiss
  rw [show H ∪ E = F from Set.union_sdiff_cancel ha] at h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx := bound x
  exact h.enlarge (by omega)

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Berge–Füredi for families whose large lines are translation-invariant.
The maximum degree is measured in the original point graph even when
the two-point lines have no symmetry. -/
theorem berge_furedi_partial (F : Set (Set G)) (hl : Linear F)
    (ht : ∀ l ∈ F, 3 ≤ Nat.card l → ∀ g, tr g l ∈ F) (hs : ∀ l ∈ F, 2 ≤ Nat.card l)
    (D : ℕ) (hd : ∀ x, Nat.card {y : G | y ≠ x ∧ ∃ l ∈ F, x ∈ l ∧ y ∈ l} ≤ D) :
    Colorable F (D+1) := by
  have stable : Stable (largeLines F) := by
    rintro l ⟨hf,hsize⟩ g
    refine ⟨ht l hf hsize g,?_⟩
    have e : tr g l = (fun x => x+g) '' l := by
      ext x
      constructor
      · intro hx
        exact ⟨x-g,hx,sub_add_cancel x g⟩
      rintro ⟨y,hy,rfl⟩
      simpa [tr] using hy
    rw [e,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    exact hsize
  refine berge_furedi_regular_large F hl hs (Nat.card (nbrs (largeLines F)))
    (point_degree _ stable) ?_ D hd
  exact abelian_efl _ (Grouping.sub_linear hl (fun _ h => h.1)) stable (fun _ h => h.2)

#print axioms Erdos19.berge_furedi_regular_large
#print axioms Erdos19.berge_furedi_partial

end Erdos19
