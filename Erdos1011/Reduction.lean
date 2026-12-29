import Erdos1011.Table
import Erdos1011.Partition

/-!
# From a partition of a witness to an entry of the table

Take the small graph on the remaining vertices as the core. Replacing
the bipartite graph by all pairs with disjoint core neighborhoods creates
no triangle and cannot reduce the chromatic number. The numerical
compression theorem now applies.
-/

namespace Erdos1011
open SimpleGraph Finset Sum

variable {n r : ℕ}

theorem partition_to_row_general {V : Type} [Fintype V] [DecidableEq V]
    (hv : Fintype.card V = n) (hr : 0 < r) (H : SimpleGraph V) (S L R : Finset V)
    (ht : H.CliqueFree 3) (hc : r ≤ H.chromaticNumber)
    (dsl : Disjoint S L) (dsr : Disjoint S R) (dlr : Disjoint L R)
    (he : S ∪ L ∪ R = Finset.univ) (hl : L.Nonempty) (hq : R.Nonempty)
    (il : ∀ x ∈ L, ∀ y ∈ L, ¬ H.Adj x y)
    (iq : ∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y)
    (hs : (H.induce (↑S : Set V)).chromaticNumber = ↑(r-2 : ℕ)) :
    ∃ D : Row S.card, D.valid r ∧ D.width ≤ n ∧ H.edgeSet.ncard ≤ D.value n := by
  classical
  have hn : S.card + L.card + R.card = n := by
    have := congrArg Finset.card he
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dsr,dlr⟩),
        card_union_of_disjoint dsl, card_univ, hv] at this
    exact this
  let e : Fin S.card ≃ ↥S := Fintype.equivOfCardEq (by simp)
  let a (i : Fin S.card) : V := (e i).val
  let f : Fin S.card ⊕ ↥L ⊕ ↥R → V := Sum.elim a (Sum.elim Subtype.val Subtype.val)
  have surj : Function.Surjective f := by
    intro x
    have hx : x ∈ S ∪ L ∪ R := he.symm ▸ mem_univ x
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
        exact ⟨inl i,congrArg Subtype.val hi⟩
      · exact ⟨inr (inl ⟨x,hx⟩),rfl⟩
    · exact ⟨inr (inr ⟨x,hx⟩),rfl⟩
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card f).mpr
    exact ⟨surj,by simp [← add_assoc,hn,hv]⟩
  let F : SimpleGraph (Fin S.card) := (H.induce (↑S : Set V)).comap e
  have htF : F.CliqueFree 3 := by
    intro s h
    obtain ⟨x,y,z,h1,h2,h3,_⟩ := is3Clique_iff.mp h
    exact no_triangle ht (x := a x) (y := a y) (z := a z) h1 h2 h3
  have hcF : F.chromaticNumber = ↑(r-2 : ℕ) :=
    (chromaticNumber_congr (Iso.comap e (H.induce (↑S : Set V)))).trans hs
  let label (x : V) : Finset (Fin S.card) := univ.filter (fun i => H.Adj x (a i))
  have mem (x : V) (i : Fin S.card) : i ∈ label x ↔ H.Adj x (a i) := by
    simp [label]
  have st (x : V) : Stable F (label x) := fun i hi j hj =>
    no_triangle ht ((mem x i).mp hi) ((mem x j).mp hj)
  have sep {x y : V} (h : H.Adj x y) : Disjoint (label x) (label y) :=
    disjoint_left.mpr fun i hi hj => no_triangle ht h ((mem x i).mp hi) ((mem y i).mp hj)
  let l (x : ↥L) := label x.val
  let q (y : ↥R) := label y.val
  have hdom : H.comap f ≤ completed F l q := by
    rintro (x|x|x) (y|y|y) h
    · exact h
    · exact (mem y.val x).mpr (H.symm.symm _ _ h)
    · exact (mem y.val x).mpr (H.symm.symm _ _ h)
    · exact (mem x.val y).mpr h
    · exact False.elim (il _ x.property _ y.property h)
    · exact sep (x := x.val) (y := y.val) h
    · exact (mem x.val y).mpr h
    · exact sep (x := y.val) (y := x.val) (H.symm.symm _ _ h)
    · exact False.elim (iq _ x.property _ y.property h)
  let iso : H.comap f ≃g H := Iso.comap (Equiv.ofBijective f bij) H
  have hχ : r ≤ (completed F l q).chromaticNumber :=
    (hc.trans_eq (chromaticNumber_congr iso).symm).trans (chromaticNumber_mono _ hdom)
  have le : H.edgeSet.ncard ≤ total F l q := by
    rw [← ncard_iso iso, ← count_completed]
    exact Set.ncard_mono (edgeSet_mono hdom)
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hq
  have hn' : S.card + Fintype.card ↥L + Fintype.card ↥R = n := by simpa using hn
  obtain ⟨D,hD,hsize,hval⟩ := Row.upper F l q hr hn' htF hcF
    ⟨_,mem_labels.mpr ⟨⟨x,hx⟩,rfl⟩⟩ ⟨_,mem_labels.mpr ⟨⟨y,hy⟩,rfl⟩⟩
    (fun z => st z.val) (fun z => st z.val) hχ
  exact ⟨D,hD,hsize,le.trans hval⟩

theorem partition_to_row (hr : 0 < r) (H : SimpleGraph (Fin n)) (S L R : Finset (Fin n))
    (ht : H.CliqueFree 3) (hc : r ≤ H.chromaticNumber)
    (dsl : Disjoint S L) (dsr : Disjoint S R) (dlr : Disjoint L R)
    (he : S ∪ L ∪ R = Finset.univ) (hl : L.Nonempty) (hq : R.Nonempty)
    (il : ∀ x ∈ L, ∀ y ∈ L, ¬ H.Adj x y)
    (iq : ∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y)
    (hs : (H.induce (↑S : Set (Fin n))).chromaticNumber = ↑(r-2 : ℕ)) :
    ∃ D : Row S.card, D.valid r ∧ D.width ≤ n ∧ H.edgeSet.ncard ≤ D.value n :=
  partition_to_row_general (Fintype.card_fin n) hr H S L R ht hc dsl dsr dlr he hl hq il iq hs

end Erdos1011
