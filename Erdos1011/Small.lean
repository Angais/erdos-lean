import Erdos1011.Expansion
import Erdos1011.Padded

/-!
# Small lower-chromatic cores for every order

When the smallest bipartizing deletion has order at most one fifth of
the graph, its chromatic number must be exactly two below the threshold.
Otherwise a Mycielski graph padded on its two added sides gives strictly
more edges. For the other orders we use the two largest colour classes.
-/

set_option autoImplicit false

namespace Erdos1011

open SimpleGraph Finset CoreBound
open scoped Classical

/-- A witness of explicitly bounded order for every colour threshold. -/
theorem exists_witness (r : ℕ) :
    ∃ W : SimpleGraph (Fin (2 ^ r - 1)), W.CliqueFree 3 ∧ ↑r ≤ W.chromaticNumber := by
  induction r with
  | zero =>
    exact ⟨⊥,cliqueFree_bot (by decide), by simp⟩
  | succ r ih =>
    obtain ⟨W,ht,hc⟩ := ih
    have he : Fintype.card (Fin (2 ^ r - 1)) + (Fintype.card (Fin (2 ^ r - 1)) + 0)
        + 1 = 2 ^ (r+1) - 1 := by
      rw [Fintype.card_fin, pow_succ]
      have hp : 0 < 2 ^ r := Nat.pow_pos (by decide)
      omega
    obtain ⟨U,hu,hk,-⟩ := padded_mycielski W ht hc ∅ (by simp) (le_refl 1) he
    exact ⟨U,hu,hk⟩

variable {n r h : ℕ}

namespace CoreBound

private theorem adjacent_sides (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    {u v : Fin n} (huv : G.Adj u v) :
    Stable G (G.neighborFinset u) ∧ Stable G (G.neighborFinset v) ∧
    Disjoint (G.neighborFinset u) (G.neighborFinset v) ∧
    (G.neighborFinset u).Nonempty ∧ (G.neighborFinset v).Nonempty := by
  have stable (w : Fin n) : Stable G (G.neighborFinset w) := by
    intro x hx y hy he
    exact G.isIndepSet_neighborSet_of_triangleFree ht w
      ((G.mem_neighborFinset _ _).mp hx) ((G.mem_neighborFinset _ _).mp hy) he.ne he
  refine ⟨stable u, stable v, ?_, ⟨v,(G.mem_neighborFinset _ _).mpr huv⟩,
    ⟨u,(G.mem_neighborFinset _ _).mpr huv.symm⟩⟩
  refine Finset.disjoint_left.mpr ?_
  intro w hwu hwv
  exact stable u _ ((G.mem_neighborFinset _ _).mpr huv) _ hwu ((G.mem_neighborFinset _ _).mp hwv)

/-- Extend the size comparison from two neighborhoods to a largest
induced bipartite subgraph, retaining nonempty sides. -/
theorem minimum_split (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    {u v : Fin n} (huv : G.Adj u v) :
    ∃ S L R : Finset (Fin n), Disjoint S L ∧ Disjoint S R ∧ Disjoint L R ∧
      S ∪ L ∪ R = univ ∧ L.Nonempty ∧ R.Nonempty ∧ Stable G L ∧ Stable G R ∧
      Expands G S L ∧ Expands G S R ∧ S.card + L.card + R.card = n ∧
      G.degree u + G.degree v ≤ L.card + R.card := by
  let choices := univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
    Stable G p.1 ∧ Stable G p.2 ∧ Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty
  have seed : (G.neighborFinset u, G.neighborFinset v) ∈ choices :=
    mem_filter.mpr ⟨mem_univ _,adjacent_sides G ht huv⟩
  obtain ⟨⟨L,R⟩,hp,hmax⟩ := choices.exists_max_image (fun p => p.1.card + p.2.card)
    ⟨_,seed⟩
  obtain ⟨hl,hr,hlr,hnl,hnr⟩ : Stable G L ∧ Stable G R ∧ Disjoint L R ∧
      L.Nonempty ∧ R.Nonempty := (mem_filter.mp hp).2
  let S := (univ : Finset (Fin n)) \ (L ∪ R)
  have hsl : Disjoint S L := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_left _ h')
  have hsr : Disjoint S R := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_right _ h')
  have hcov : S ∪ L ∪ R = univ := by
    rw [union_assoc]
    exact sdiff_union_of_subset (subset_univ _)
  refine ⟨S,L,R,hsl,hsr,hlr,hcov,hnl,hnr,hl,hr,?_,?_,?_,?_⟩
  · apply expands_of_maximal G S L R hsl hsr hlr hl
    intro L' hL' hd
    by_cases h : L'.Nonempty
    · exact Nat.le_of_add_le_add_right <| hmax (L',R)
        (mem_filter.mpr ⟨mem_univ _, hL',hr,hd,h,hnr⟩)
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  · apply expands_of_maximal G S R L hsr hsl hlr.symm hr
    intro R' hR' hd
    by_cases h : R'.Nonempty
    · exact Nat.le_of_add_le_add_left <| hmax (L,R')
        (mem_filter.mpr ⟨mem_univ _, hl,hR',hd.symm,hnl,h⟩)
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  · rw [← card_union_of_disjoint hsl, ← card_union_of_disjoint
        (disjoint_union_left.mpr ⟨hsr,hlr⟩), hcov]
    simp
  · simpa only [card_neighborFinset_eq_degree] using hmax _ seed

/-- Choosing the larger side for the shadows supplies enough padding
to strictly improve any candidate with a high-chromatic small core. -/
theorem too_many_colours {V : Type} [Fintype V] {l q : ℕ}
    (hr : 3 ≤ r) (F : SimpleGraph V) (ht : F.CliqueFree 3)
    (hc : ¬ F.chromaticNumber ≤ ↑(r - 2 : ℕ))
    (A : Finset V) (hA : Stable F A) (hn : Fintype.card V + l + q = n)
    (hl : 1 ≤ l) (hq : 1 ≤ q) (hs : 5 * Fintype.card V ≤ n) :
    ∃ U : SimpleGraph (Fin n), U.CliqueFree 3 ∧ ↑r ≤ U.chromaticNumber ∧
      F.edgeSet.ncard + l*q + Fintype.card V * A.card < U.edgeSet.ncard := by
  have hchi : ↑(r - 1 : ℕ) ≤ F.chromaticNumber := by
    refine le_chromaticNumber_iff_colorable.mpr ?_
    intro m hm
    by_contra! h
    exact hc (hm.mono (show m ≤ r - 2 by omega)).chromaticNumber_le
  have htwo : 2 ≤ F.chromaticNumber := by
    have h := (ENat.natCast_le_natCast.mpr (show 2 ≤ r - 1 by omega)).trans hchi
    simpa using h
  have hpos : 0 < F.edgeSet.ncard := by
    apply Nat.pos_of_ne_zero
    intro he
    exact two_le_chromaticNumber_iff_ne_bot.mp htwo
      (edgeSet_eq_empty.mp ((Set.ncard_eq_zero F.edgeSet.toFinite).mp he))
  let a := max l q
  let b := min l q
  let t := a - Fintype.card V
  have ht' : Fintype.card V ≤ t := by omega
  have ha : Fintype.card V + t = a := by omega
  have hb : 1 ≤ b := by omega
  have hn' : Fintype.card V + (Fintype.card V + t) + b = n := by omega
  obtain ⟨U,htU,hcU,heU⟩ := padded_mycielski F ht hchi A hA hb hn'
  have hab : a * b = l * q := by
    rcases le_total l q with h|h
    · rw [show a = q from max_eq_right h, show b = l from min_eq_left h, Nat.mul_comm]
    · rw [show a = l from max_eq_left h, show b = q from min_eq_right h]
  rw [ha,hab] at heU
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hcU
  refine ⟨U,htU,hcU,?_⟩
  have htA := Nat.mul_le_mul_right A.card ht'
  omega

end CoreBound

/-- The order bound uses any lower-bound witness of order `h`, so the
user may substitute a smallest one or the explicit iterated construction. -/
theorem partition_small {n r h : ℕ} (hr : 3 ≤ r)
    (W : SimpleGraph (Fin h)) (htW : W.CliqueFree 3) (hcW : r ≤ W.chromaticNumber)
    (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber) :
    ∃ (H : SimpleGraph (Fin n)) (S L R : Finset (Fin n)),
    H.CliqueFree 3 ∧ r ≤ H.chromaticNumber ∧ G.edgeSet.ncard ≤ H.edgeSet.ncard ∧
    Disjoint S L ∧ Disjoint S R ∧ Disjoint L R ∧ S ∪ L ∪ R = Finset.univ ∧
    L.Nonempty ∧ R.Nonempty ∧ (∀ x ∈ L, ∀ y ∈ L, ¬ H.Adj x y) ∧
    (∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y) ∧
    (H.induce (↑S : Set (Fin n))).chromaticNumber = ↑(r-2 : ℕ) ∧
    r * S.card ≤ (r-2)*n ∧ S.card ≤ 10*h+5 := by
  by_cases hn : n ≤ 10*h+5
  · obtain ⟨H,S,L,R,a,b,c,d,e,f,g,i,j,k,l,m,o⟩ := partition_bound hr G ht hc
    exact ⟨H,S,L,R,a,b,c,d,e,f,g,i,j,k,l,m,o,
      (card_le_univ S).trans (by simpa using hn)⟩
  obtain ⟨H,htH,hchi,hmax⟩ := extremal_exact_color hr G ht hc
  obtain ⟨u,v,huv,hdeg⟩ := exists_dense_edge H W (by omega) htW hcW hmax
  obtain ⟨S,L,R,hsl,hsr,hlr,hcov,hnl,hnr,hl,hR,hx,hy,hcard,huv'⟩ :=
    minimum_split H htH huv
  have hs : S.card ≤ 2*h+1 := by omega
  have small : 5 * S.card ≤ n := by omega
  refine ⟨H,S,L,R,htH,hchi.ge,hmax G ht hc,hsl,hsr,hlr,hcov,hnl,hnr,hl,hR,?_,?_,by omega⟩
  · refine le_antisymm ?_ (core_chi_lower H hchi.ge _ _ _ hcov hl hR)
    by_contra hm
    obtain ⟨A,hA,hE⟩ := bound_edges H htH S L R hsl hsr hlr hcov hl hR hx hy
    have htF : (H.induce (↑S : Set (Fin n))).CliqueFree 3 :=
      htH.comap (Embedding.induce _).isContained
    have hs' : Fintype.card ↥(↑S : Set (Fin n)) = S.card := Fintype.card_coe S
    obtain ⟨U,htU,hcU,heU⟩ := too_many_colours hr _ htF hm A hA
      (show Fintype.card ↥(↑S : Set (Fin n)) + L.card + R.card = n by rwa [hs'])
      (card_pos.mpr hnl) (card_pos.mpr hnr) (by rwa [hs'])
    rw [hs'] at heU
    exact heU.not_ge ((hmax U htU hcU).trans hE)
  · have h : (r - 2) * S.card + 2 * S.card = r * S.card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hi := Nat.mul_le_mul_right (n-S.card) (show 1 ≤ r-2 by omega)
    rw [one_mul, Nat.mul_sub] at hi
    omega

end Erdos1011
