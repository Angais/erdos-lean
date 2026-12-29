import ErdosNotes.P19.Kempe
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Vizing's bound for a finite loopless multigraph

We use a moving uncolored edge. If its fixed end is x, let U be all
attainable positions of the other end. Fix a color a missing at x.
For every b, the original a,b-component of x stays closed during all
moves. This gives disjointness of the original missing-color sets on U.
The multiplicity bound then precludes an uncolored edge.
-/

set_option autoImplicit false

namespace Erdos19
namespace Vizing
open Finset
open scoped Classical

variable {V E C : Type*}

private def Proper (P : V → E → Prop) (c : E → Option C) : Prop :=
  ∀ v e f a, P v e → P v f → c e = some a → c f = some a → e = f

private def Miss (P : V → E → Prop) (c : E → Option C) (v : V) (a : C) : Prop :=
  ∀ e, P v e → c e ≠ some a

private def Hole (P : V → E → Prop) (c : E → Option C) (x y : V) (e : E) : Prop :=
  P x e ∧ P y e ∧ y ≠ x ∧ c e = none

private def Closed (P : V → E → Prop) (c : E → Option C) (a b : C) (S : Set V) : Prop :=
  ∀ u v e, P u e → P v e → (c e = some a ∨ c e = some b) → u ∈ S → v ∈ S

private noncomputable def used [Fintype E] (c : E → Option C) : ℕ :=
  (univ.filter fun e => c e ≠ none).card

private def Maximal [Fintype E] (P : V → E → Prop) (c : E → Option C) : Prop :=
  Proper P c ∧ ∀ d : E → Option C, Proper P d → used d ≤ used c

private lemma chooseMaximal [Fintype E] [Fintype C] (P : V → E → Prop) :
    ∃ c : E → Option C, Maximal P c := by
  let s := univ.filter (Proper (C := C) P)
  have hs : s.Nonempty := by
    refine ⟨fun _ => none, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro v e f a _ _ h
    contradiction
  obtain ⟨c, hc, h⟩ := exists_max_image s used hs
  exact ⟨c, (mem_filter.mp hc).2, fun d hd => h d (mem_filter.mpr ⟨mem_univ _,hd⟩)⟩

private lemma twoEnds [Fintype V] {P : V → E → Prop}
    (h2 : ∀ e, Nat.card {v // P v e} = 2) (e : E) :
    ∃ x y, x ≠ y ∧ ∀ v, P v e ↔ v = x ∨ v = y := by
  have hc := h2 e
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  obtain ⟨x, y, hxy, hs⟩ := card_eq_two.mp hc
  refine ⟨x, y, hxy, fun v => ?_⟩
  have h := congrArg (fun s : Finset V => v ∈ s) hs
  simpa using h

private lemma otherEnd [Fintype V] {P : V → E → Prop}
    (h2 : ∀ e, Nat.card {v // P v e} = 2) {x : V} {e : E} (hx : P x e) :
    ∃ y, P y e ∧ y ≠ x := by
  obtain ⟨u,v,huv,h⟩ := twoEnds h2 e
  rcases (h x).mp hx with rfl | rfl
  · exact ⟨v,(h v).mpr (.inr rfl),huv.symm⟩
  · exact ⟨u,(h u).mpr (.inl rfl),huv⟩

private lemma ends [Fintype V] {P : V → E → Prop}
    (h2 : ∀ e, Nat.card {v // P v e} = 2) {x y v : V} {e : E}
    (hx : P x e) (hy : P y e) (hne : y ≠ x) (hv : P v e) : v = x ∨ v = y := by
  obtain ⟨s,t,_,h⟩ := twoEnds h2 e
  rcases (h x).mp hx with rfl | rfl <;> rcases (h y).mp hy with eq | eq <;>
    rcases (h v).mp hv with ev | ev <;> simp_all

variable [Fintype V] [Fintype E] {P : V → E → Prop} {c : E → Option C}
  {x y : V} {a b : C} {S : Set V} {e f : E}

omit [Fintype V] in
private lemma Maximal.transport (hm : Maximal P c)
    {d : E → Option C} (hp : Proper P d) (hu : used d = used c) : Maximal P d :=
  ⟨hp, fun g hg => hu.symm ▸ hm.2 g hg⟩

/-- A common missing color would allow one more edge to be colored. -/
private lemma noCommon (h2 : ∀ e, Nat.card {v // P v e} = 2)
    (hm : Maximal P c) (he : Hole P c x y e) (ha : Miss P c x a) :
    ¬ Miss P c y a := by
  intro hb
  let d : E → Option C := fun i => if i = e then some a else c i
  have havoid : ∀ v i, P v e → P v i → c i ≠ some a := by
    intro v i hv hi
    rcases ends h2 he.1 he.2.1 he.2.2.1 hv with rfl | rfl
    · exact ha i hi
    · exact hb i hi
  have hp : Proper P d := by
    intro v i j t hi hj hdi hdj
    by_cases hie : i = e
    · subst i
      by_cases hje : j = e
      · exact hje.symm
      simp only [d, ite_eq_left rfl, Option.some.injEq] at hdi
      simp only [d, ite_eq_right hje] at hdj
      exact False.elim (havoid v j hi hj (hdi.symm ▸ hdj))
    by_cases hje : j = e
    · subst j
      simp only [d, ite_eq_left rfl, Option.some.injEq] at hdj
      simp only [d, ite_eq_right hie] at hdi
      exact False.elim (havoid v i hj hi (hdj.symm ▸ hdi))
    exact hm.1 v i j t hi hj (by simpa [d,hie] using hdi) (by simpa [d,hje] using hdj)
  have hu : used d = used c + 1 := by
    have hu' : (univ.filter fun i => d i ≠ none) =
        insert e (univ.filter fun i => c i ≠ none) := by
      ext i
      by_cases hi : i = e <;> simp [d, hi]
    unfold used
    rw [hu', card_insert_of_notMem]
    simp [he.2.2.2]
  have h := hm.2 d hp
  rw [hu] at h
  exact Nat.not_succ_le_self _ h

/-- If the other endpoint is missing b then it lies in every closed
a,b-set containing x. Otherwise interchange the colors off the set. -/
private lemma forceInside (h2 : ∀ e, Nat.card {v // P v e} = 2)
    (hm : Maximal P c) (he : Hole P c x y e) (ha : Miss P c x a)
    (hb : Miss P c y b) (hx : x ∈ S) (hcl : Closed P c a b S) : y ∈ S := by
  by_contra hy
  let σ := Equiv.swap (some a) (some b)
  have hnone : σ none = none := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hba : σ (some b) = some a := Equiv.swap_apply_right _ _
  let d : E → Option C := fun i => if ∃ v ∈ S, P v i then c i else σ (c i)
  have hd : ∀ v i, P v i → d i = if v ∈ S then c i else σ (c i) := by
    intro v i hvi
    by_cases hv : v ∈ S
    · simp [d, hv, show ∃ w ∈ S, P w i from ⟨v,hv,hvi⟩]
    rw [ite_eq_right hv]
    unfold d
    split
    · next hu =>
      obtain ⟨u,hu,hui⟩ := hu
      exact (Equiv.swap_apply_of_ne_of_ne
        (fun h => hv (hcl u v i hui hvi (.inl h) hu))
        (fun h => hv (hcl u v i hui hvi (.inr h) hu))).symm
    · rfl
  have hp : Proper P d := by
    intro v i j t hi hj hdi hdj
    rw [hd v i hi] at hdi
    rw [hd v j hj] at hdj
    by_cases hv : v ∈ S
    · simp only [ite_eq_left hv] at hdi hdj
      exact hm.1 v i j t hi hj hdi hdj
    simp only [ite_eq_right hv] at hdi hdj
    have heq := σ.injective (hdi.trans hdj.symm)
    cases hci : c i with
    | none => rw [hci, hnone] at hdi; contradiction
    | some t' => exact hm.1 v i j t' hi hj hci (heq.symm.trans hci)
  have hu : used d = used c := by
    unfold used
    congr 1
    ext i
    have hn : σ (c i) = none ↔ c i = none := by
      rw [← hnone, σ.injective.eq_iff]
      exact Iff.rfl
    by_cases h : ∃ v ∈ S, P v i <;> simp [d,h,hn]
  have hax : Miss P d x a := by
    intro i hi
    rw [hd x i hi, ite_eq_left hx]
    exact ha i hi
  have hay : Miss P d y a := by
    intro i hi
    rw [hd y i hi, ite_eq_right hy]
    exact fun h => hb i hi (σ.injective (h.trans hba.symm))
  have he' : Hole P d x y e :=
    ⟨he.1,he.2.1,he.2.2.1,by rw [hd x e he.1, ite_eq_left hx, he.2.2.2]⟩
  exact noCommon h2 (hm.transport hp hu) he' hax hay

/-- Transfer the color of f to the blank edge e. -/
private noncomputable def slide (c : E → Option C) (e f : E) (i : E) : Option C :=
  c (Equiv.swap e f i)

omit [Fintype E] in
private lemma slide_e : slide c e f e = c f := by simp [slide]
omit [Fintype E] in
private lemma slide_f : slide c e f f = c e := by simp [slide]
omit [Fintype E] in
private lemma slide_other {i : E} (h : i ≠ e) (h' : i ≠ f) : slide c e f i = c i := by
  rw [slide, Equiv.swap_apply_of_ne_of_ne h h']

private lemma slide_max (h2 : ∀ i, Nat.card {v // P v i} = 2)
    (hm : Maximal P c) (he : Hole P c x y e) (hf : P x f)
    (hfb : c f = some b) (hb : Miss P c y b) : Maximal P (slide c e f) := by
  have hec := he.2.2.2
  have avoid : ∀ v i, P v e → P v i → i ≠ f → c i ≠ some b := by
    intro v i hv hi hif
    rcases ends h2 he.1 he.2.1 he.2.2.1 hv with rfl | rfl
    · exact fun h => hif (hm.1 v i f b hi hf h hfb)
    · exact hb i hi
  apply hm.transport
  · intro v i j t hi hj hdi hdj
    have hif : i ≠ f := by
      intro h
      rw [h, slide_f, hec] at hdi
      contradiction
    have hjf : j ≠ f := by
      intro h
      rw [h, slide_f, hec] at hdj
      contradiction
    by_cases hie : i = e
    · subst i
      by_cases hje : j = e
      · exact hje.symm
      rw [slide_e, hfb] at hdi
      rw [slide_other hje hjf] at hdj
      exact False.elim (avoid v j hi hj hjf (hdj.trans hdi.symm))
    rw [slide_other hie hif] at hdi
    by_cases hje : j = e
    · subst j
      rw [slide_e, hfb] at hdj
      exact False.elim (avoid v i hj hi hif (hdi.trans hdj.symm))
    rw [slide_other hje hjf] at hdj
    exact hm.1 v i j t hi hj hdi hdj
  · unfold used
    apply card_equiv (Equiv.swap e f)
    intro i
    simp only [mem_filter,mem_univ,true_and]
    exact Iff.rfl

/-- Reachability tracks the blank edge, its free endpoint, and the coloring.
The fixed endpoint, starting coloring and starting blank are parameters. -/
private inductive Walk (P : V → E → Prop) (x : V)
    (c₀ : E → Option C) (y₀ : V) (e₀ : E) : (E → Option C) → V → E → Prop
  | start : Walk P x c₀ y₀ e₀ c₀ y₀ e₀
  | move {d : E → Option C} {v w : V} {i j : E} {t : C} :
      Walk P x c₀ y₀ e₀ d v i → P x j → P w j → w ≠ x → d j = some t → Miss P d v t →
      Walk P x c₀ y₀ e₀ (slide d i j) w j

private def Attained (P : V → E → Prop) (x : V) (c : E → Option C)
    (y : V) (e : E) (v : V) : Prop := ∃ d i, Walk P x c y e d v i

variable {d : E → Option C} {v w : V} {i j : E}

private lemma Walk.valid (h2 : ∀ k, Nat.card {u // P u k} = 2)
    (hm : Maximal P c) (he : Hole P c x y e) (ha : Miss P c x a)
    (hw : Walk P x c y e d v i) :
    Maximal P d ∧ Hole P d x v i ∧ Miss P d x a := by
  induction hw with
  | start => exact ⟨hm,he,ha⟩
  | @move g r s k l t _ hxl hsl hs hlt ht ih =>
    obtain ⟨hg,hk,hag⟩ := ih
    refine ⟨slide_max h2 hg hk hxl hlt ht,
      ⟨hxl,hsl,hs,slide_f.trans hk.2.2.2⟩, ?_⟩
    intro u hu
    by_cases huk : u = k
    · rw [huk,slide_e]
      exact hag l hxl
    by_cases hul : u = l
    · rw [hul,slide_f, hk.2.2.2]
      simp
    rw [slide_other huk hul]
    exact hag u hu

/-- Only moves of color b could alter the two-color component or
the missing b's off it. Such moves take place entirely inside. -/
private lemma Walk.preserve (h2 : ∀ k, Nat.card {u // P u k} = 2)
    (hm : Maximal P c) (he : Hole P c x y e) (ha : Miss P c x a)
    (hx : x ∈ S) (hcl : Closed P c a b S) (hw : Walk P x c y e d v i) :
    Closed P d a b S ∧ ∀ u, u ∉ S → Miss P c u b → Miss P d u b := by
  induction hw with
  | start => exact ⟨hcl,fun _ _ h => h⟩
  | @move g r s k l t hprev hxl _ _ hlt ht ih =>
    obtain ⟨hg,hk,hag⟩ := hprev.valid h2 hm he ha
    have hr : g l = some b → r ∈ S := by
      intro h
      have htb := Option.some.inj (hlt.symm.trans h)
      exact forceInside h2 hg hk hag (htb ▸ ht) hx ih.1
    have hin : ∀ u, P u k → g l = some b → u ∈ S := by
      intro u hu h
      rcases ends h2 hk.1 hk.2.1 hk.2.2.1 hu with rfl | rfl
      · exact hx
      · exact hr h
    constructor
    · intro u z m hum hzm hcol hu
      by_cases hmk : m = k
      · subst m
        rw [slide_e] at hcol
        exact hin z hzm (hcol.resolve_left (hag l hxl))
      by_cases hml : m = l
      · rw [hml,slide_f,hk.2.2.2] at hcol
        simp at hcol
      rw [slide_other hmk hml] at hcol
      exact ih.1 u z m hum hzm hcol hu
    · intro u hu hbu m hum
      by_cases hmk : m = k
      · subst m
        rw [slide_e]
        exact fun h => hu (hin u hum h)
      by_cases hml : m = l
      · rw [hml,slide_f,hk.2.2.2]
        simp
      rw [slide_other hmk hml]
      exact ih.2 u hu hbu m hum

private lemma Attained.unique (h2 : ∀ k, Nat.card {u // P u k} = 2)
    (hm : Maximal P c) (he : Hole P c x y e) (ha : Miss P c x a)
    (hv : Attained P x c y e v) (hw : Attained P x c y e w)
    (hv' : Miss P c v b) (hw' : Miss P c w b) : v = w := by
  obtain ⟨S,hx,hcl,hunique⟩ := kempe_component P h2 c hm.1 x a b ha
  have inside : ∀ z, Attained P x c y e z → Miss P c z b → z ∈ S ∧ z ≠ x := by
    rintro z ⟨g,i,hg⟩ hz
    obtain ⟨hmg,hi,hag⟩ := hg.valid h2 hm he ha
    refine ⟨?_,hi.2.2.1⟩
    by_contra hzs
    obtain ⟨hclosed,hmiss⟩ := hg.preserve h2 hm he ha hx (b := b) hcl
    exact hzs (forceInside h2 hmg hi hag (hmiss z hzs hz) hx hclosed)
  obtain ⟨hsv,hnv⟩ := inside v hv hv'
  obtain ⟨hsw,hnw⟩ := inside w hw hw'
  exact hunique v w hsv hsw hnv hnw hv' hw'

/-- If b is absent on all starting edges between x and the attainable
set, no slide can ever involve b. -/
private lemma Walk.unmoved (h2 : ∀ k, Nat.card {u // P u k} = 2)
    (hm : Maximal P c) (he : Hole P c x y e) (ha : Miss P c x a)
    (habs : ∀ z, Attained P x c y e z → ∀ k, P x k → P z k → c k ≠ some b)
    (hw : Walk P x c y e d v i) : ∀ k, d k = some b ↔ c k = some b := by
  induction hw with
  | start => exact fun _ => Iff.rfl
  | @move g r s k l t hprev hxl hsl hs hlt ht ih =>
    have hk := (hprev.valid h2 hm he ha).2.1.2.2.2
    have hs' : Attained P x c y e s :=
      ⟨slide g k l,l,hprev.move hxl hsl hs hlt ht⟩
    have hnb := habs s hs' l hxl hsl
    have hnl : g l ≠ some b := fun h => hnb ((ih l).mp h)
    intro m
    rw [← ih m]
    by_cases hmk : m = k
    · rw [hmk, slide_e, hk]
      simp [hnl]
    by_cases hml : m = l
    · rw [hml, slide_f, hk]
      simp [hnl]
    rw [slide_other hmk hml]

private lemma Attained.cover (h2 : ∀ k, Nat.card {u // P u k} = 2)
    (hm : Maximal P c) (he : Hole P c x y e) (ha : Miss P c x a)
    (hv : Attained P x c y e v) (hb : Miss P c v b) :
    ∃ z, Attained P x c y e z ∧ ∃ k, P x k ∧ P z k ∧ c k = some b := by
  by_contra h
  have habs : ∀ z, Attained P x c y e z → ∀ k, P x k → P z k → c k ≠ some b :=
    fun z hz k hk hzk hkb => h ⟨z,hz,k,hk,hzk,hkb⟩
  obtain ⟨g,i,hg⟩ := hv
  obtain ⟨hmg,hi,_⟩ := hg.valid h2 hm he ha
  have hfix := hg.unmoved h2 hm he ha habs
  have hgv : Miss P g v b := fun k hk hkb => hb k hk ((hfix k).mp hkb)
  have hgx : Miss P g x b := by
    intro k hk hkb
    obtain ⟨z,hzk,hzx⟩ := otherEnd h2 hk
    have hz : Attained P x c y e z :=
      ⟨slide g i k,k,hg.move hk hzk hzx hkb hgv⟩
    exact habs z hz k hk hzk ((hfix k).mp hkb)
  exact noCommon h2 hmg hi hgx hgv

variable [Fintype C]

private noncomputable def missing (P : V → E → Prop) (c : E → Option C) (v : V) : Finset C :=
  univ.filter (Miss P c v)

omit [Fintype V] in
private lemma missing_count {D q : ℕ} (hC : Fintype.card C = D + q)
    (hD : ∀ v, Nat.card {k // P v k} ≤ D) (c : E → Option C) (v : V) :
    q ≤ (missing P c v).card := by
  have hbound := hD v
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hbound
  have hused : (univ.filter fun t => ¬Miss P c v t).card ≤ D := by
    refine le_trans ?_ (le_trans (card_image_le (f := c)) hbound)
    apply card_le_card_of_injOn (some : C → Option C)
    · intro t ht
      have hn := (mem_filter.mp ht).2
      have hex : ∃ k, P v k ∧ c k = some t := by
        by_contra h
        exact hn (fun k hk hkt => h ⟨k,hk,hkt⟩)
      obtain ⟨k,hk,hkt⟩ := hex
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,hkt⟩
    · exact fun _ _ _ _ h => Option.some.inj h
  have hsum := card_filter_add_card_filter_not (s := univ) (Miss P c v)
  rw [card_univ,hC] at hsum
  unfold missing
  omega

/-- The palette count. Every attainable vertex misses at least q
colors in the initial coloring. Their disjoint union has size at least
q times the number of such vertices, and every one of these colors
occurs on a spoke to that set. There is also an uncolored spoke. -/
private lemma noHole {D q : ℕ} (hC : Fintype.card C = D + q)
    (h2 : ∀ k, Nat.card {u // P u k} = 2)
    (hD : ∀ u, Nat.card {k // P u k} ≤ D)
    (hq : ∀ u z, u ≠ z → Nat.card {k // P u k ∧ P z k} ≤ q)
    (hm : Maximal P c) (he : Hole P c x y e) : False := by
  let U := univ.filter (Attained P x c y e)
  let spokes : V → Finset E := fun u => univ.filter fun k => P x k ∧ P u k
  have spokes_bound : ∀ u, u ≠ x → (spokes u).card ≤ q := by
    intro u hu
    have h := hq x u hu.symm
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  have hey : e ∈ spokes y := mem_filter.mpr ⟨mem_univ _,he.1,he.2.1⟩
  have hqpos := lt_of_lt_of_le (card_pos.mpr ⟨e,hey⟩) (spokes_bound y he.2.2.1)
  have hpos := lt_of_lt_of_le hqpos (missing_count hC hD c x)
  obtain ⟨a,ha'⟩ := card_pos.mp hpos
  have ha : Miss P c x a := (mem_filter.mp ha').2
  have hac : ∀ u ∈ U, Attained P x c y e u := fun _ h => (mem_filter.mp h).2
  have hy : y ∈ U := mem_filter.mpr ⟨mem_univ _, c,e,Walk.start⟩
  have hdis : (↑U : Set V).PairwiseDisjoint (missing P c) := by
    intro u hu z hz hne
    apply disjoint_left.mpr
    intro b hb hb'
    have hbu : Miss P c u b := (mem_filter.mp hb).2
    have hbz : Miss P c z b := (mem_filter.mp hb').2
    exact hne (Attained.unique h2 hm he ha (hac u hu) (hac z hz) hbu hbz)
  let M := U.biUnion (missing P c)
  let I := U.biUnion spokes
  have hlower : U.card * q ≤ M.card := by
    unfold M
    rw [card_biUnion hdis, ← sum_const_nat (s := U) (f := fun _ => q) (fun _ _ => rfl)]
    exact sum_le_sum (fun u _ => missing_count hC hD c u)
  have hupper : I.card ≤ U.card * q := by
    rw [← sum_const_nat (s := U) (f := fun _ => q) (fun _ _ => rfl)]
    apply le_trans card_biUnion_le
    apply sum_le_sum
    intro u hu
    obtain ⟨g,k,hg⟩ := hac u hu
    exact spokes_bound u (hg.valid h2 hm he ha).2.1.2.2.1
  have hsub : insert none (M.image some) ⊆ I.image c := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht'
    · exact mem_image.mpr ⟨e,mem_biUnion.mpr ⟨y,hy,hey⟩,he.2.2.2⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht'
    obtain ⟨u,hu,hbu⟩ := mem_biUnion.mp hb
    have hmiss : Miss P c u b := (mem_filter.mp hbu).2
    obtain ⟨z,hz,k,hxk,hzk,hkb⟩ := Attained.cover h2 hm he ha (hac u hu) hmiss
    have hz' : z ∈ U := mem_filter.mpr ⟨mem_univ _, hz⟩
    have hk : k ∈ spokes z := mem_filter.mpr ⟨mem_univ _, hxk,hzk⟩
    exact mem_image.mpr ⟨k,mem_biUnion.mpr ⟨z,hz',hk⟩,hkb⟩
  have hsize := (card_le_card hsub).trans card_image_le
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective C)] at hsize
  exact Nat.not_succ_le_self _ (hsize.trans (hupper.trans hlower))

end Vizing

open Vizing

/-- Vizing's multigraph edge-coloring theorem, with incidence predicate P,
maximum degree at most d and multiplicity at most q. -/
theorem vizing {V E : Type*} [Finite V] [Finite E] {d q : ℕ} (P : V → E → Prop)
    (h2 : ∀ e, Nat.card {v // P v e} = 2)
    (hd : ∀ v, Nat.card {e // P v e} ≤ d)
    (hq : ∀ v w, v ≠ w → Nat.card {e // P v e ∧ P w e} ≤ q) :
    ∃ c : E → Fin (d+q), ∀ v, Set.InjOn c {e | P v e} := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  obtain ⟨c,hm⟩ := chooseMaximal (C := Fin (d+q)) P
  have hall : ∀ e, ∃ t, c e = some t := by
    intro e
    cases he : c e with
    | some a => exact ⟨a,rfl⟩
    | none =>
      obtain ⟨x,y,hxy,h⟩ := twoEnds h2 e
      have hh : Hole P c x y e :=
        ⟨(h x).mpr (.inl rfl),(h y).mpr (.inr rfl),hxy.symm,he⟩
      exact False.elim (noHole (Fintype.card_fin _) h2 hd hq hm hh)
  choose g hg using hall
  refine ⟨g, ?_⟩
  intro v e he f hf h
  exact hm.1 v e f (g f) he hf ((hg e).trans (congrArg some h)) (hg f)

end Erdos19

#print axioms Erdos19.vizing
