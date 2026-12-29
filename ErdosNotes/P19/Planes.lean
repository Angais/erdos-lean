import Mathlib.Combinatorics.Configuration
import Mathlib.Tactic.FinCases

/-!
# Shared colors in Cartesian products of finite projective planes

For Erdős problem 19 we study the linear hypergraph whose vertices are
pairs of points and whose edges are the lines of each factor in every
row and column. If the two planes have q and p points respectively, the
grid can be edge-colored using at most q + p - 7 colors. Equality holds
if either plane has order two.
-/

set_option autoImplicit false

namespace Erdos19
open Configuration

section Geometry
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

private theorem two_more {x : P} {l : L} (h : x ∈ l) :
    ∃ a b : L, x ∈ a ∧ x ∈ b ∧ a ≠ l ∧ b ≠ l ∧ a ≠ b := by
  classical
  let z : {u : L // x ∈ u} := ⟨l, h⟩
  have hc := ProjectivePlane.two_lt_lineCount L x
  rw [lineCount, Nat.card_eq_fintype_card] at hc
  have he : 1 < (Finset.univ.erase z).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp he
  exact ⟨a, b, a.2, b.2, fun e => (Finset.mem_erase.mp ha).1 (Subtype.ext e),
    fun e => (Finset.mem_erase.mp hb).1 (Subtype.ext e), fun e => hab (Subtype.ext e)⟩

private theorem four_sides (P L : Type*) [Membership P L] [ProjectivePlane P L]
    [Fintype P] [Fintype L] :
    ∃ s : Fin 4 → L, ∀ x : P, ∃ i j : Fin 4, ∀ k, x ∈ s k → k = i ∨ k = j := by
  classical
  obtain ⟨_,p,q,_,l,m,_,_,_,hp,hpm,_,hq,hqm⟩ :=
    @ProjectivePlane.exists_config P L _ _
  have hpq : p ≠ q := fun e => hqm (e ▸ hpm)
  obtain ⟨a,b,hpa,hpb,hal,hbl,hab⟩ := two_more hp
  obtain ⟨c,d,hqc,hqd,hcl,hdl,hcd⟩ := two_more hq
  have hpc : p ∉ c := fun hc =>
    hcl ((Nondegenerate.eq_or_eq hc hqc hp hq).resolve_left hpq)
  have hpd : p ∉ d := fun hd =>
    hdl ((Nondegenerate.eq_or_eq hd hqd hp hq).resolve_left hpq)
  have hqa : q ∉ a := fun ha =>
    hal ((Nondegenerate.eq_or_eq hpa ha hp hq).resolve_left hpq)
  have hqb : q ∉ b := fun hb =>
    hbl ((Nondegenerate.eq_or_eq hpb hb hp hq).resolve_left hpq)
  refine ⟨![a,b,c,d], fun x => ?_⟩
  by_cases hp' : x = p
  · subst x
    refine ⟨0, 1, fun k => ?_⟩
    fin_cases k <;> simp [hpc,hpd]
  by_cases hq' : x = q
  · subst x
    refine ⟨2, 3, fun k => ?_⟩
    fin_cases k <;> simp [hqa,hqb]
  have no_ab : x ∈ a → x ∉ b := fun ha hb =>
    hp' ((Nondegenerate.eq_or_eq ha hpa hb hpb).resolve_right hab)
  have no_cd : x ∈ c → x ∉ d := fun hc hd =>
    hq' ((Nondegenerate.eq_or_eq hc hqc hd hqd).resolve_right hcd)
  refine ⟨if x ∈ a then 0 else 1, if x ∈ c then 2 else 3, fun k => ?_⟩
  fin_cases k <;> split_ifs with ha hc <;> simp_all

private theorem on_both (P : Type*) {L : Type*} [Membership P L] [ProjectivePlane P L]
    [Fintype P] [Fintype L] (a b : L) : ∃ x : P, x ∈ a ∧ x ∈ b := by
  classical
  by_cases h : a = b
  · subst b
    have hc := ProjectivePlane.two_lt_pointCount P a
    rw [pointCount, Nat.card_eq_fintype_card] at hc
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {x : P // x ∈ a})
    exact ⟨x, x.2, x.2⟩
  exact (HasPoints.existsUnique_point P L a b h).exists

end Geometry

/-- The diagonal labels in the seven-line pattern. -/
def diagonal (i : Fin 7) : Prop := i = 0 ∨ i = 1 ∨ i = 3

instance (i : Fin 7) : Decidable (diagonal i) := by
  unfold diagonal
  infer_instance

private def side : Fin 4 → Fin 7 := ![2,4,5,6]

/-- At the six side intersections the three marked lines have labels in
one of the six nonzero translates of the diagonal labels. -/
private abbrev hit (u : Fin 6) (i : Fin 7) := diagonal (i - u.succ)

private theorem side_pairs :
    ∀ u : Fin 6, ∃ a b : Fin 4, a ≠ b ∧
      ∀ k, hit u (side k) ↔ k = a ∨ k = b := by decide +kernel

private theorem rows_separate :
    ∀ u v : Fin 6, (∀ a, hit u (side a) ↔ hit v (side a)) → u = v := by
  decide +kernel

private theorem diagonal_pairs :
    ∀ i : Fin 7, diagonal i → ∃ a b : Fin 6, a ≠ b ∧
      ∀ u, hit u i ↔ u = a ∨ u = b := by decide +kernel

private theorem remaining_labels :
    ∀ i : Fin 7, ¬diagonal i → ∃ k : Fin 4, i = side k := by decide +kernel

private theorem separates_missing :
    ∀ i : Fin 7, diagonal i → ∀ u : Fin 6, ¬ hit u i →
      ∃ (k : Fin 4) (v w : Fin 6), hit u (side k) ∧ v ≠ u ∧
        hit v i ∧ hit v (side k) ∧ hit w i ∧ ¬ hit w (side k) := by decide +kernel

private theorem columns_separate :
    ∀ i j : Fin 7, (∀ u, hit u i ↔ hit u j) → i = j := by decide +kernel

private theorem side_crosses :
    ∀ i j : Fin 7, ¬ diagonal i → i ≠ j → ∃ u, hit u i ∧ hit u j := by decide +kernel

private theorem two_is_two {a b i j : Fin 4} (hab : a ≠ b)
    (hi : a = i ∨ a = j) (hj : b = i ∨ b = j) (k : Fin 4)
    (hk : k = i ∨ k = j) : k = a ∨ k = b := by
  grind

/-- At every point the incident marked lines are contained in a translate
of the three diagonal labels. -/
structure Labeling (P L : Type*) [Membership P L] where
  line : Fin 7 ↪ L
  shift : P → Fin 7
  support : ∀ x i, x ∈ line i → diagonal (i - shift x)

section Construction

variable (P L : Type*) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

private theorem intersections :
    ∃ (s : Fin 4 → L) (v : Fin 6 ↪ P), ∀ u k, v u ∈ s k ↔ hit u (side k) := by
  obtain ⟨s,hs⟩ := four_sides P L
  have hex : ∀ u : Fin 6, ∃ x : P, ∀ k, x ∈ s k ↔ hit u (side k) := by
    intro u
    obtain ⟨a,b,hab,h⟩ := side_pairs u
    obtain ⟨x,ha,hb⟩ := on_both P (s a) (s b)
    obtain ⟨i,j,hij⟩ := hs x
    refine ⟨x,fun k => ?_⟩
    rw [h]
    exact ⟨fun hk => two_is_two hab (hij a ha) (hij b hb) k (hij k hk),
      by rintro (rfl | rfl) <;> assumption⟩
  choose v hv using hex
  have hinj : Function.Injective v := by
    intro u w he
    apply rows_separate
    intro a
    rw [← hv, ← hv, he]
  exact ⟨s, ⟨v,hinj⟩, hv⟩

private theorem markings :
    ∃ (v : Fin 6 ↪ P) (l : Fin 7 ↪ L), ∀ u i, v u ∈ l i ↔ hit u i := by
  obtain ⟨s,v,hv⟩ := intersections P L
  have hex : ∀ i : Fin 7, ∃ l : L, ∀ u, v u ∈ l ↔ hit u i := by
    intro i
    by_cases h : diagonal i
    · obtain ⟨a,b,hab,hs⟩ := diagonal_pairs i h
      obtain ⟨l,⟨ha,hb⟩,_⟩ :=
        HasLines.existsUnique_line P L (v a) (v b) (v.injective.ne hab)
      have hon : ∀ u, hit u i → v u ∈ l := by
        intro u hu
        rcases (hs u).mp hu with rfl | rfl <;> assumption
      refine ⟨l, fun u => ⟨?_, hon u⟩⟩
      intro hu
      by_contra hm
      obtain ⟨k,w,z,hk,hw,hi,hkw,hz,hkz⟩ := separates_missing i h u hm
      have e := (Nondegenerate.eq_or_eq (hon w hi) hu ((hv w k).mpr hkw)
        ((hv u k).mpr hk)).resolve_left (v.injective.ne hw)
      exact hkz ((hv z k).mp (e ▸ hon z hz))
    obtain ⟨k,rfl⟩ := remaining_labels i h
    exact ⟨s k, fun u => hv u k⟩
  choose l hl using hex
  have hinj : Function.Injective l := by
    intro i j he
    apply columns_separate
    intro u
    rw [← hl, ← hl, he]
  exact ⟨v, ⟨l,hinj⟩, fun u i => hl i u⟩

theorem has_labeling : Nonempty (Labeling P L) := by
  classical
  obtain ⟨v,l,h⟩ := markings P L
  have ex : ∀ x : P, ∃ t : Fin 7, ∀ i, x ∈ l i → diagonal (i - t) := by
    intro x
    by_cases hx : ∃ u, v u = x
    · obtain ⟨u,rfl⟩ := hx
      exact ⟨u.succ, fun i => (h u i).mp⟩
    by_cases hy : ∃ i, ¬diagonal i ∧ x ∈ l i
    · obtain ⟨i,hi,hxi⟩ := hy
      refine ⟨i, ?_⟩
      intro j hxj
      by_cases he : i = j
      · rw [he, sub_self]
        exact Or.inl rfl
      obtain ⟨u,hui,huj⟩ := side_crosses i j hi he
      have eq := (Nondegenerate.eq_or_eq ((h u i).mpr hui) hxi
        ((h u j).mpr huj) hxj).resolve_right (l.injective.ne he)
      exact (hx ⟨u,eq⟩).elim
    refine ⟨0, fun i hi => ?_⟩
    rw [sub_zero]
    by_contra h'
    exact hy ⟨i,h',hi⟩
  choose shift hs using ex
  exact ⟨⟨l,shift,hs⟩⟩

end Construction

/-- The horizontal and vertical lines are indexed by (line,row) and
(column,line), respectively. -/
abbrev Edge (P L Q M : Type*) := L × Q ⊕ P × M

def Incident {P L Q M : Type*} [Membership P L] [Membership Q M]
    (z : P × Q) : Edge P L Q M → Prop
  | .inl (l,y) => z.1 ∈ l ∧ z.2 = y
  | .inr (x,m) => z.1 = x ∧ z.2 ∈ m

/-- Distinct edges through any point must have distinct colors. -/
def Proper {P L Q M C : Type*} [Membership P L] [Membership Q M]
    (c : Edge P L Q M → C) : Prop :=
  ∀ (z : P × Q) e f, Incident z e → Incident z f → c e = c f → e = f

section Palette
variable {P L Q M : Type*} [Membership P L] [Membership Q M]

private abbrev Rest (A : Labeling P L) := {l : L // l ∉ Set.range A.line}

/-- Seven shared colors, then disjoint sets of spare colors. -/
private abbrev Colors (A : Labeling P L) (B : Labeling Q M) :=
  Fin 7 ⊕ Rest A ⊕ Rest B

variable (A : Labeling P L) (B : Labeling Q M)

open Classical in
private noncomputable def rowColor (y : Q) (l : L) : Colors A B :=
  if h : l ∈ Set.range A.line then .inl (h.choose - B.shift y - 5)
  else .inr (.inl ⟨l,h⟩)

open Classical in
private noncomputable def colColor (x : P) (m : M) : Colors A B :=
  if h : m ∈ Set.range B.line then .inl (A.shift x - h.choose)
  else .inr (.inr ⟨m,h⟩)

private theorem rowColor_injective (y : Q) : Function.Injective (rowColor A B y) := by
  intro l r e
  unfold rowColor at e
  split_ifs at e with hl hr hr
  · have eq := sub_left_inj.mp (sub_left_inj.mp (Sum.inl.inj e))
    exact hl.choose_spec.symm.trans ((congrArg A.line eq).trans hr.choose_spec)
  exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj e))

private theorem colColor_injective (x : P) : Function.Injective (colColor A B x) := by
  intro m r e
  unfold colColor at e
  split_ifs at e with hm hr hr
  · have eq := sub_right_inj.mp (Sum.inl.inj e)
    exact hm.choose_spec.symm.trans ((congrArg B.line eq).trans hr.choose_spec)
  exact congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj e))

/-- The exceptional shift works because 5 is missing from {0,1,3}+{0,1,3}. -/
private theorem cross_rule :
    ∀ i j t u : Fin 7, diagonal (i - t) → diagonal (j - u) → i - u - 5 ≠ t - j := by
  decide +kernel

private theorem colors_differ {x : P} {y : Q} {l : L} {m : M}
    (hx : x ∈ l) (hy : y ∈ m) : rowColor A B y l ≠ colColor A B x m := by
  intro h
  unfold rowColor colColor at h
  split_ifs at h with hl hm hm
  · have h₁ := A.support x hl.choose (hl.choose_spec.symm ▸ hx)
    have h₂ := B.support y hm.choose (hm.choose_spec.symm ▸ hy)
    exact cross_rule _ _ _ _ h₁ h₂ (Sum.inl.inj h)
  cases h

private noncomputable def color : Edge P L Q M → Colors A B
  | .inl (l,y) => rowColor A B y l
  | .inr (x,m) => colColor A B x m

private theorem color_proper : Proper (color A B) := by
  rintro ⟨x,y⟩ (⟨l,z⟩ | ⟨w,m⟩) (⟨l',z'⟩ | ⟨w',m'⟩)
  all_goals simp only [Incident, color]
  · rintro ⟨_,rfl⟩ ⟨_,rfl⟩ e
    rw [rowColor_injective A B _ e]
  · rintro ⟨hx,rfl⟩ ⟨rfl,hy⟩ e
    exact (colors_differ A B hx hy e).elim
  · rintro ⟨rfl,hy⟩ ⟨hx,rfl⟩ e
    exact (colors_differ A B hx hy e.symm).elim
  · rintro ⟨rfl,_⟩ ⟨rfl,_⟩ e
    rw [colColor_injective A B _ e]

end Palette

section Result
variable (P L Q M : Type*) [Membership P L] [Membership Q M]
  [ProjectivePlane P L] [ProjectivePlane Q M]
  [Fintype P] [Fintype L] [Fintype Q] [Fintype M]

private theorem palette_size {P L : Type*} [Membership P L] [Fintype L]
    (A : Labeling P L) [Fintype (Rest A)] : Fintype.card (Rest A) + 7 = Fintype.card L := by
  classical
  have hs : Fintype.card (Set.range A.line) = 7 := (Fintype.card_range A.line).trans
    (Fintype.card_fin 7)
  have he := Fintype.card_subtype_compl (fun l => l ∈ Set.range A.line)
  have h := Fintype.card_le_of_injective A.line A.line.injective
  rw [Fintype.card_fin] at h
  change Fintype.card (Rest A) = Fintype.card L - Fintype.card (Set.range A.line) at he
  omega

omit [Fintype P] [Fintype L] [Fintype Q] [Fintype M] in
/-- Any two points on a pair of distinct grid lines agree. -/
theorem product_linear (z z' : P × Q) (e f : Edge P L Q M)
    (he : Incident z e) (he' : Incident z' e)
    (hf : Incident z f) (hf' : Incident z' f) : z = z' ∨ e = f := by
  obtain ⟨x,y⟩ := z
  obtain ⟨x',y'⟩ := z'
  rcases e with ⟨l,r⟩ | ⟨s,m⟩ <;> rcases f with ⟨l',r'⟩ | ⟨s',m'⟩
  all_goals simp only [Incident] at he he' hf hf'
  · rcases Nondegenerate.eq_or_eq he.1 he'.1 hf.1 hf'.1 with a|a
    · exact Or.inl (Prod.ext a (he.2.trans he'.2.symm))
    exact Or.inr (congrArg Sum.inl (Prod.ext a (he.2.symm.trans hf.2)))
  · exact Or.inl (Prod.ext (hf.1.trans hf'.1.symm) (he.2.trans he'.2.symm))
  · exact Or.inl (Prod.ext (he.1.trans he'.1.symm) (hf.2.trans hf'.2.symm))
  · rcases Nondegenerate.eq_or_eq he.2 he'.2 hf.2 hf'.2 with a|a
    · exact Or.inl (Prod.ext (he.1.trans he'.1.symm) a)
    exact Or.inr (congrArg Sum.inr (Prod.ext (he.1.symm.trans hf.1) a))

/-- Each grid line has at least two distinct points. -/
theorem product_no_singleton (e : Edge P L Q M) :
    ∃ z z' : P × Q, z ≠ z' ∧ Incident z e ∧ Incident z' e := by
  classical
  rcases e with ⟨l,y⟩|⟨x,m⟩
  · have hc := ProjectivePlane.two_lt_pointCount P l
    rw [pointCount, Nat.card_eq_fintype_card] at hc
    obtain ⟨⟨u,v,h⟩⟩ := Fintype.one_lt_card_iff_nontrivial.mp (lt_trans (by decide) hc)
    exact ⟨(u,y),(v,y),fun e => h (Subtype.ext (congrArg Prod.fst e)),⟨u.2,rfl⟩,⟨v.2,rfl⟩⟩
  · have hc := ProjectivePlane.two_lt_pointCount Q m
    rw [pointCount, Nat.card_eq_fintype_card] at hc
    obtain ⟨⟨u,v,h⟩⟩ := Fintype.one_lt_card_iff_nontrivial.mp (lt_trans (by decide) hc)
    exact ⟨(x,u),(x,v),fun e => h (Subtype.ext (congrArg Prod.snd e)),⟨rfl,u.2⟩,⟨rfl,v.2⟩⟩

/-- The palette saves seven colors compared with coloring each direction
using its own set of colors. -/
theorem product_upper :
    ∃ c : Edge P L Q M → Fin (Fintype.card P + Fintype.card Q - 7), Proper c := by
  classical
  obtain ⟨A⟩ := has_labeling P L
  obtain ⟨B⟩ := has_labeling Q M
  have h : Fintype.card (Colors A B) ≤ Fintype.card (Fin (Fintype.card P + Fintype.card Q - 7)) := by
    have h₁ := palette_size A
    have h₂ := palette_size B
    rw [ProjectivePlane.card_points_eq_card_lines P L,
      ProjectivePlane.card_points_eq_card_lines Q M]
    simp only [Colors, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨f ∘ color A B, fun z e g he hg hfg => color_proper A B z e g he hg (f.injective hfg)⟩

/-- Any one row forces at least as many colors as lines in the first
plane, and similarly for columns. -/
theorem product_lower {k : ℕ} (c : Edge P L Q M → Fin k) (h : Proper c) :
    max (Fintype.card P) (Fintype.card Q) ≤ k := by
  obtain ⟨x,_⟩ := @ProjectivePlane.exists_config P L _ _
  obtain ⟨y,_⟩ := @ProjectivePlane.exists_config Q M _ _
  have hr : Function.Injective (fun l : L => c (.inl (l,y))) := by
    intro a b he
    obtain ⟨z,ha,hb⟩ := on_both P a b
    exact congrArg Prod.fst (Sum.inl.inj
      (h (z,y) (.inl (a,y)) (.inl (b,y)) ⟨ha,rfl⟩ ⟨hb,rfl⟩ he))
  have hc : Function.Injective (fun m : M => c (.inr (x,m))) := by
    intro a b he
    obtain ⟨z,ha,hb⟩ := on_both Q a b
    exact congrArg Prod.snd (Sum.inr.inj
      (h (x,z) (.inr (x,a)) (.inr (x,b)) ⟨rfl,ha⟩ ⟨rfl,hb⟩ he))
  rw [ProjectivePlane.card_points_eq_card_lines P L,
    ProjectivePlane.card_points_eq_card_lines Q M]
  exact max_le ((Fintype.card_le_of_injective _ hr).trans_eq (Fintype.card_fin _))
    ((Fintype.card_le_of_injective _ hc).trans_eq (Fintype.card_fin _))

/-- If either factor is the Fano plane, the other plane's number of
points is exactly the least palette size. -/
theorem fano_exact
    (h : ProjectivePlane.order P L = 2 ∨ ProjectivePlane.order Q M = 2) (k : ℕ) :
    (∃ c : Edge P L Q M → Fin k, Proper c) ↔ max (Fintype.card P) (Fintype.card Q) ≤ k := by
  constructor
  · rintro ⟨c,hc⟩
    exact product_lower P L Q M c hc
  intro hk
  obtain ⟨c,hc⟩ := product_upper P L Q M
  have hle : Fintype.card P + Fintype.card Q - 7 ≤ k := by
    rcases h with h | h
    · have h₁ := ProjectivePlane.card_points P L
      rw [h] at h₁
      omega
    · have h₂ := ProjectivePlane.card_points Q M
      rw [h] at h₂
      omega
  exact ⟨(Fin.castLE hle) ∘ c, fun z e g he hg hfg => hc z e g he hg
    (Fin.ext (congrArg (@Fin.val k) hfg))⟩

end Result

#print axioms Erdos19.product_linear
#print axioms Erdos19.product_no_singleton
#print axioms Erdos19.product_upper
#print axioms Erdos19.product_lower
#print axioms Erdos19.fano_exact

end Erdos19
