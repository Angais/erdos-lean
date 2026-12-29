import Erdos1011.Partition
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# An edge bound for a smallest bipartizing deletion

For each side of the remaining bipartite graph, the neighbors of an
independent set in the deletion must be at least as numerous as that set.
We extract a small subfamily preserving every one of these inequalities.
The union of any collection of tight sets has no more neighbors than
vertices, even though the union itself need not be independent.

The expansion inequalities and the resulting edge estimate are due to
Cinna Davis, *Two possible quadratics for the chromatic triangle threshold*,
§§1–2. We give the direct tight-set argument for the small subfamily.
-/

set_option autoImplicit false
namespace Erdos1011.CoreBound

open SimpleGraph Finset
open scoped Classical

variable {V : Type}

/-- Pairwise nonadjacency including the vacuous diagonal. -/
def Stable (G : SimpleGraph V) (L : Finset V) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ¬ G.Adj x y

/-- Edges as ordered pairs from one set into the other. -/
noncomputable def links (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0

theorem Stable.mono {G : SimpleGraph V} {A B : Finset V} (h : Stable G B)
    (hs : A ⊆ B) : Stable G A :=
  fun x hx y hy => h x (hs hx) y (hs hy)

theorem links_comm (G : SimpleGraph V) (A B : Finset V) :
    links G A B = links G B A := by
  unfold links
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]

theorem links_union_left [DecidableEq V] (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B)
    (S : Finset V) : links G (A ∪ B) S = links G A S + links G B S :=
  sum_union h

theorem links_union_right [DecidableEq V] (G : SimpleGraph V) (S : Finset V) {A B : Finset V}
    (h : Disjoint A B) : links G S (A ∪ B) = links G S A + links G S B := by
  rw [links_comm, links_union_left G h, links_comm G A, links_comm G B]

theorem links_zero {G : SimpleGraph V} {A : Finset V} (ha : Stable G A) :
    links G A A = 0 := by
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right (ha x hx y hy)

theorem links_univ [Fintype V] (G : SimpleGraph V) :
    links G univ univ = 2 * G.edgeSet.ncard := by
  have he := G.sum_degrees_eq_twice_card_edges
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at he
  rw [← he]
  exact sum_congr rfl fun x _ => by
    rw [← card_filter, ← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp

theorem links_self [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    links G S S = 2 * (G.induce (↑S : Set V)).edgeSet.ncard := by
  rw [← links_univ]
  unfold links
  rw [← sum_coe_sort S]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort S]
  exact sum_congr rfl fun y _ => by simp

theorem count_split [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S L R : Finset V)
    (hsl : Disjoint S L) (hsr : Disjoint S R) (hlr : Disjoint L R)
    (hc : S ∪ L ∪ R = univ) (hl : Stable G L) (hr : Stable G R) :
    G.edgeSet.ncard = (G.induce (↑S : Set V)).edgeSet.ncard +
      links G L S + links G R S + links G L R := by
  have hd := disjoint_union_left.mpr ⟨hsr,hlr⟩
  have he := links_univ G
  rw [← hc, links_union_left G hd, links_union_left G hsl] at he
  simp only [links_union_right G _ hd, links_union_right G _ hsl, links_self G S,
    links_zero hl, links_zero hr, links_comm G S L, links_comm G S R, links_comm G R L] at he
  omega

/-- Neighborhood of `I` on side `L`. -/
noncomputable def touch (G : SimpleGraph V) (L I : Finset V) : Finset V :=
  L.filter fun x => ∃ y ∈ I, G.Adj x y

theorem mem_touch {G : SimpleGraph V} {L I : Finset V} {x : V} :
    x ∈ touch G L I ↔ x ∈ L ∧ ∃ y ∈ I, G.Adj x y := by
  simp [touch]

theorem touch_sub (G : SimpleGraph V) (L I : Finset V) : touch G L I ⊆ L :=
  filter_subset _ _

theorem touch_mono (G : SimpleGraph V) (L : Finset V) {I J : Finset V} (h : I ⊆ J) :
    touch G L I ⊆ touch G L J := by
  intro x hx
  obtain ⟨hx,y,hy,he⟩ := mem_touch.mp hx
  exact mem_touch.mpr ⟨hx,y,h hy,he⟩

/-- The expansion inequalities are required just on independent sets. -/
def Expands (G : SimpleGraph V) (S L : Finset V) : Prop :=
  ∀ I ⊆ S, Stable G I → I.card ≤ (touch G L I).card

theorem expands_of_maximal [DecidableEq V] (G : SimpleGraph V) (S L R : Finset V)
    (hsl : Disjoint S L) (hsr : Disjoint S R) (hlr : Disjoint L R)
    (hl : Stable G L)
    (hmax : ∀ L' : Finset V, Stable G L' → Disjoint L' R → L'.card ≤ L.card) :
    Expands G S L := by
  intro I hI hi
  let T := L \ touch G L I
  have hTL : T ⊆ L := sdiff_subset
  have ht := hl.mono hTL
  have hdis : Disjoint I T := disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp hsl (hI hx) (hTL hy)
  have htr : Disjoint T R := disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp hlr (hTL hx) hy
  have hir : Disjoint I R := disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp hsr (hI hx) hy
  have hti (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ I) : ¬ G.Adj x y := by
    intro he
    exact (mem_sdiff.mp hx).2 (mem_touch.mpr ⟨hTL hx,y,hy,he⟩)
  have hui : Stable G (I ∪ T) := by
    intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hi x hx y hy
    · exact fun he => hti y hy x hx he.symm
    · exact hti x hx y hy
    · exact ht x hx y hy
  have h := hmax _ hui (disjoint_union_left.mpr ⟨hir,htr⟩)
  rw [card_union_of_disjoint hdis] at h
  have htcard : T.card = L.card - (touch G L I).card :=
    card_sdiff_of_subset (touch_sub G L I)
  omega

theorem touch_submodular [DecidableEq V] (G : SimpleGraph V) (L U I : Finset V) :
    (touch G L (U ∪ I)).card + (touch G L (U ∩ I)).card ≤
      (touch G L U).card + (touch G L I).card := by
  rw [← card_union_add_card_inter (touch G L U) (touch G L I)]
  apply Nat.add_le_add
  · apply card_le_card
    intro x hx
    obtain ⟨hl,y,hy,he⟩ := mem_touch.mp hx
    rcases mem_union.mp hy with hy | hy
    · exact mem_union_left _ (mem_touch.mpr ⟨hl,y,hy,he⟩)
    · exact mem_union_right _ (mem_touch.mpr ⟨hl,y,hy,he⟩)
  · exact card_le_card <| subset_inter (touch_mono G L inter_subset_left)
      (touch_mono G L inter_subset_right)

/-- A subfamily of size at most `|S|` still certifies expansion on every
independent set. No enumeration of matchings is needed. -/
theorem small_expanding [DecidableEq V] {G : SimpleGraph V} {S L : Finset V}
    (hex : Expands G S L) :
    ∃ B ⊆ L, B.card ≤ S.card ∧ Expands G S B := by
  let choices := L.powerset.filter fun B => Expands G S B
  obtain ⟨B,hB,hmin⟩ := choices.exists_min_image Finset.card
    ⟨L, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hex⟩⟩
  obtain ⟨hb,hbe⟩ := mem_filter.mp hB
  have hbl := mem_powerset.mp hb
  refine ⟨B,hbl,?_,hbe⟩
  let sets := S.powerset.filter fun U => (touch G B U).card ≤ U.card
  have hem : (∅ : Finset V) ∈ sets := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [touch]⟩
  obtain ⟨U,hU,hmax⟩ := sets.exists_max_image Finset.card ⟨∅,hem⟩
  obtain ⟨hu₀,hu⟩ := mem_filter.mp hU
  have hus := mem_powerset.mp hu₀
  suffices B ⊆ touch G B U from
    (card_le_card this).trans (hu.trans (card_le_card hus))
  intro p hp
  by_contra hpU
  have fail : ¬Expands G S (B.erase p) := by
    intro e
    have hh := hmin (B.erase p)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hbl),e⟩)
    exact (card_erase_lt_of_mem hp).not_ge hh
  unfold Expands at fail
  push Not at fail
  obtain ⟨I,his,hi,hlt⟩ := fail
  have her : touch G (B.erase p) I = (touch G B I).erase p := by
    ext x
    simp [mem_touch,and_assoc]
  rw [her] at hlt
  have hi' := hbe I his hi
  have hpI : p ∈ touch G B I := by
    by_contra h
    rw [erase_eq_of_notMem h] at hlt
    omega
  rw [card_erase_of_mem hpI] at hlt
  have hib := hbe (U ∩ I) (inter_subset_right.trans his) (hi.mono inter_subset_right)
  have hu' := touch_submodular G B U I
  have hUi := card_union_add_card_inter U I
  have hin : U ∪ I ∈ sets :=
    mem_filter.mpr ⟨mem_powerset.mpr (union_subset hus his),by omega⟩
  have heq : U = U ∪ I := eq_of_subset_of_card_le subset_union_left (hmax _ hin)
  exact hpU (touch_mono G B (show I ⊆ U from heq.symm ▸ subset_union_right) hpI)

theorem filtered_stable {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (x : V) (S : Finset V) : Stable G (S.filter (G.Adj x)) := by
  intro u hu v hv he
  exact G.isIndepSet_neighborSet_of_triangleFree ht x
    (mem_filter.mp hu).2 (mem_filter.mp hv).2 he.ne he

theorem expansion_charge {G : SimpleGraph V} (ht : G.CliqueFree 3)
    {S P : Finset V} (hex : Expands G S P) (Q : Finset V) :
    links G Q S + links G Q P ≤ Q.card * P.card := by
  classical
  unfold links
  rw [← sum_add_distrib]
  have hb : ∀ x ∈ Q, (∑ y ∈ S, if G.Adj x y then 1 else 0) +
      (∑ y ∈ P, if G.Adj x y then 1 else 0) ≤ P.card := by
    intro x _
    rw [← card_filter, ← card_filter]
    let I := S.filter (G.Adj x)
    have hI := hex I (filter_subset _ _) (filtered_stable ht x S)
    have hd : Disjoint (touch G P I) (P.filter (G.Adj x)) := by
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      obtain ⟨_,z,hz,hyz⟩ := mem_touch.mp hy
      exact G.isIndepSet_neighborSet_of_triangleFree ht x
        (mem_filter.mp hy').2 (mem_filter.mp hz).2 hyz.ne hyz
    have hsub : touch G P I ∪ P.filter (G.Adj x) ⊆ P :=
      union_subset (touch_sub G P I) (filter_subset _ _)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hd] at hle
    exact (Nat.add_le_add_right hI _).trans hle
  simpa only [smul_eq_mul] using sum_le_card_nsmul Q _ P.card hb

theorem large_label (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (S B : Finset V) :
    ∃ A ⊆ S, Stable G A ∧ links G B S ≤ B.card * A.card := by
  let choices := S.powerset.filter fun A => Stable G A
  have he : (∅ : Finset V) ∈ choices :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Stable]⟩
  obtain ⟨A,hA,hmax⟩ := choices.exists_max_image Finset.card ⟨∅,he⟩
  obtain ⟨hs,hi⟩ := mem_filter.mp hA
  refine ⟨A,mem_powerset.mp hs,hi,?_⟩
  have hb : ∀ x ∈ B, (∑ y ∈ S, if G.Adj x y then 1 else 0) ≤ A.card := by
    intro x _
    rw [← card_filter]
    exact hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      filtered_stable ht x S⟩)
  unfold links
  simpa only [smul_eq_mul] using sum_le_card_nsmul B _ A.card hb

/-- All but at most `|S| α(G[S])` of the edges incident to the two sides
can be charged to distinct pairs in their product. -/
theorem bound_edges [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (S L R : Finset V) (hsl : Disjoint S L) (hsr : Disjoint S R) (hlr : Disjoint L R)
    (hc : S ∪ L ∪ R = univ) (hl : Stable G L) (hr : Stable G R)
    (hx : Expands G S L) (hy : Expands G S R) :
    ∃ A : Finset (↑S : Set V), Stable (G.induce (↑S : Set V)) A ∧
      G.edgeSet.ncard ≤ (G.induce (↑S : Set V)).edgeSet.ncard +
        L.card * R.card + S.card * A.card := by
  obtain ⟨B,hbl,hbs,hbe⟩ := small_expanding hx
  obtain ⟨A,has,ha,hA⟩ := large_label G ht S B
  let A' : Finset (↑S : Set V) := A.subtype (· ∈ S)
  have he : A'.card = A.card := by
    rw [show A' = _ from rfl, card_subtype, filter_eq_self.mpr fun _ h => has h]
  have hi : Stable (G.induce (↑S : Set V)) A' := by
    intro u hu v hv e
    exact ha u.val (mem_subtype.mp hu) v.val (mem_subtype.mp hv) (induce_adj.mp e)
  refine ⟨A',hi,?_⟩
  rw [he,count_split G S L R hsl hsr hlr hc hl hr]
  have hleft := hA.trans (Nat.mul_le_mul_right A.card hbs)
  have hright := expansion_charge ht hbe R
  rw [links_comm G R B, Nat.mul_comm R.card B.card] at hright
  have hrem := expansion_charge ht hy (L \ B)
  have hdis : Disjoint B (L \ B) := Finset.disjoint_sdiff
  have heq : B ∪ (L \ B) = L := (union_comm _ _).trans (sdiff_union_of_subset hbl)
  have eq1 := links_union_left G hdis S
  have eq2 := links_union_left G hdis R
  have eq3 := card_union_of_disjoint hdis
  rw [heq] at eq1 eq2 eq3
  have eq4 : L.card * R.card = B.card * R.card + (L \ B).card * R.card := by
    rw [eq3, Nat.add_mul]
  omega

end Erdos1011.CoreBound
