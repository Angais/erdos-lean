import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Partitions for the chromatic triangle threshold

Among edge maximizers, maximize the degree at one fixed vertex. A single
vertex replacement costs at most one colour. Consequently, if the chromatic
constraint has slack, all nonadjacent pairs have equal degrees and the
neighbourhood of the distinguished vertex sees its entire complement.
This contradicts the chromatic constraint.

Removing two largest colour classes now gives a smaller core of exact
chromatic number two less.
-/

set_option autoImplicit false

namespace Erdos1011

open SimpleGraph Finset
open scoped Classical

variable {n r : ℕ}

private theorem replacement_preserves_lower (H : SimpleGraph (Fin n)) (s t : Fin n)
    (h : ¬ H.Colorable r) : ↑r ≤ (H.replaceVertex s t).chromaticNumber := by
  refine le_chromaticNumber_iff_colorable.mpr ?_
  rintro m ⟨C⟩
  by_contra! hmr
  apply h
  let c : Fin n → Option (Fin m) := fun v => if v = t then none else some (C v)
  have hc : ∀ {v w}, H.Adj v w → c v ≠ c w := by
    intro v w hvw
    by_cases hv : v = t
    · have hw : w ≠ t := fun hw => hvw.ne (hv.trans hw.symm)
      simp [c, hv, hw]
    by_cases hw : w = t
    · simp [c, hv, hw]
    have hne := C.valid <| (H.adj_replaceVertex_iff_of_ne s hv hw).mpr hvw
    simpa [c, hv, hw] using hne
  exact ((Coloring.mk c hc).colorable).mono (by simp; omega)

private theorem clone_edges (H : SimpleGraph (Fin n)) {s t : Fin n}
    (hn : ¬ H.Adj s t) :
    (H.replaceVertex s t).edgeSet.ncard = H.edgeSet.ncard + H.degree s - H.degree t := by
  simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using
    H.card_edgeFinset_replaceVertex_of_not_adj hn

private theorem clone_raises (H : SimpleGraph (Fin n)) {x s t : Fin n}
    (hs : H.Adj x s) (ht : ¬ H.Adj x t) (hne : x ≠ t) :
    H.degree x < (H.replaceVertex s t).degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_lt_card
  constructor
  · intro y hy
    rw [mem_neighborFinset] at hy ⊢
    have hyt : y ≠ t := fun e => ht (e ▸ hy)
    exact (H.adj_replaceVertex_iff_of_ne s hne hyt).mpr hy
  · intro sub
    apply ht
    rw [← mem_neighborFinset]
    exact sub <| by
      rw [mem_neighborFinset, adj_comm, H.adj_replaceVertex_iff_of_ne_right s hne]
      exact hs.symm

/-- An edge extremum can always be chosen with exactly the requested chromatic number. -/
theorem extremal_exact_color (hr : 3 ≤ r) (G : SimpleGraph (Fin n))
    (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber) :
    ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧ H.chromaticNumber = ↑r ∧
      ∀ J : SimpleGraph (Fin n), J.CliqueFree 3 → r ≤ J.chromaticNumber →
        J.edgeSet.ncard ≤ H.edgeSet.ncard := by
  have hrn : r ≤ n := by
    simpa only [Fintype.card_fin] using
      le_chromaticNumber_iff_colorable.mp hc _ (colorable_of_fintype G)
  let x : Fin n := ⟨0, by omega⟩
  let good := univ.filter fun J : SimpleGraph (Fin n) =>
    J.CliqueFree 3 ∧ ↑r ≤ J.chromaticNumber
  have hgood (J : SimpleGraph (Fin n)) :
      J ∈ good ↔ J.CliqueFree 3 ∧ ↑r ≤ J.chromaticNumber := by simp [good]
  obtain ⟨K, hK, hmax⟩ := good.exists_max_image (fun J => J.edgeSet.ncard)
    ⟨G, (hgood G).mpr ⟨ht,hc⟩⟩
  let best := good.filter fun J => J.edgeSet.ncard = K.edgeSet.ncard
  obtain ⟨H,hH,hdegree⟩ := best.exists_max_image (fun H => (H.neighborSet x).ncard)
    ⟨K, mem_filter.mpr ⟨hK,rfl⟩⟩
  obtain ⟨hgoodH,hHK⟩ := mem_filter.mp hH
  obtain ⟨htH,hcH⟩ := (hgood H).mp hgoodH
  have hmaxH (J : SimpleGraph (Fin n)) (htJ : J.CliqueFree 3)
      (hcJ : r ≤ J.chromaticNumber) : J.edgeSet.ncard ≤ H.edgeSet.ncard :=
    (hmax J ((hgood J).mpr ⟨htJ,hcJ⟩)).trans_eq hHK.symm
  refine ⟨H,htH,le_antisymm ?_ hcH,hmaxH⟩
  apply chromaticNumber_le_iff_colorable.mpr
  by_contra hstrict
  have ledeg (s t : Fin n) (hn : ¬ H.Adj s t) : H.degree s ≤ H.degree t := by
    have he := hmaxH _ (htH.replaceVertex s t) (replacement_preserves_lower H s t hstrict)
    rw [clone_edges H hn] at he
    omega
  have complete (s t : Fin n) (hs : H.Adj x s) (htx : ¬ H.Adj x t) : H.Adj s t := by
    by_cases hxt : x = t
    · subst t
      exact hs.symm
    by_contra hst
    have hdeg := le_antisymm (ledeg s t hst) (ledeg t s fun h => hst h.symm)
    have hbest : H.replaceVertex s t ∈ best := by
      refine mem_filter.mpr ⟨(hgood _).mpr ⟨htH.replaceVertex s t,
        replacement_preserves_lower H s t hstrict⟩, ?_⟩
      rw [clone_edges H hst, hdeg, Nat.add_sub_cancel, hHK]
    have hbound := hdegree _ hbest
    rw [ncard_neighborSet, ncard_neighborSet] at hbound
    exact (clone_raises H hs htx hxt).not_ge hbound
  have out_indep {u v : Fin n} (hu : ¬ H.Adj x u) (hv : ¬ H.Adj x v) : ¬ H.Adj u v := by
    intro huv
    have hdu := ledeg u x (fun h => hu h.symm)
    have hpos := (H.degree_pos_iff_exists_adj u).mpr ⟨v,huv⟩
    obtain ⟨s,hs⟩ := (H.degree_pos_iff_exists_adj x).mp (hpos.trans_le hdu)
    exact H.isIndepSet_neighborSet_of_triangleFree htH s (complete s u hs hu)
      (complete s v hs hv) huv.ne huv
  let c : Fin n → Bool := fun u => decide (H.Adj x u)
  have legal : ∀ {u v}, H.Adj u v → c u ≠ c v := by
    intro u v huv
    by_cases hu : H.Adj x u <;> by_cases hv : H.Adj x v
    · exact (H.isIndepSet_neighborSet_of_triangleFree htH x hu hv huv.ne huv).elim
    · simp [c, hu, hv]
    · simp [c, hu, hv]
    · exact (out_indep hu hv huv).elim
  exact hstrict ((Coloring.mk c legal).colorable.mono (by simp; omega))

/-- Deleting two independent classes costs at most two colours. -/
theorem core_chi_lower {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (hc : r ≤ H.chromaticNumber)
    (S L R : Finset V) (hcov : S ∪ L ∪ R = univ)
    (hl : ∀ x ∈ L, ∀ y ∈ L, ¬ H.Adj x y)
    (hr : ∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y) :
    ↑(r - 2 : ℕ) ≤ (H.induce (↑S : Set V)).chromaticNumber := by
  refine le_chromaticNumber_iff_colorable.mpr ?_
  rintro m ⟨C⟩
  let c : V → Fin m ⊕ Bool := fun x =>
    if h : x ∈ S then .inl (C ⟨x,h⟩) else .inr (decide (x ∈ L))
  have rest (x : V) (hx : x ∉ S) (hx' : x ∉ L) : x ∈ R := by
    have hu : x ∈ S ∪ L ∪ R := hcov.symm ▸ mem_univ x
    simpa [hx, hx'] using hu
  have valid : ∀ {x y}, H.Adj x y → c x ≠ c y := by
    intro x y he
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · have hne := C.valid (show (H.induce (↑S : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩
          from induce_adj.mpr he)
        simpa [c,hx,hy] using hne
      · simp [c,hx,hy]
    by_cases hy : y ∈ S
    · simp [c,hx,hy]
    by_cases hxl : x ∈ L <;> by_cases hyl : y ∈ L
    · exact (hl _ hxl _ hyl he).elim
    · simp [c,hx,hy,hxl,hyl]
    · simp [c,hx,hy,hxl,hyl]
    · exact (hr _ (rest _ hx hxl) _ (rest _ hy hyl) he).elim
  have h := le_chromaticNumber_iff_colorable.mp hc _ (Coloring.mk c valid).colorable
  simp at h
  omega

private theorem top_two (hr : 3 ≤ r) (f : Fin r → ℕ) :
    ∃ a b : Fin r, b ≠ a ∧ (∀ i, f i ≤ f a) ∧ 2 * ∑ i, f i ≤ r * (f a + f b) := by
  obtain ⟨a,ha,hmax⟩ := univ.exists_max_image f ⟨⟨0, by omega⟩, mem_univ _⟩
  have hj : (univ.erase a).card = r - 1 := by rw [card_erase_of_mem ha]; simp
  obtain ⟨b,hb,hsec⟩ := (univ.erase a).exists_max_image f (card_pos.mp (by omega))
  refine ⟨a,b,(mem_erase.mp hb).1,fun i => hmax i (mem_univ _),?_⟩
  have hab := hmax b (mem_univ _)
  have he := sum_le_card_nsmul (univ.erase a) f (f b) hsec
  rw [hj, smul_eq_mul] at he
  rw [← add_sum_erase univ f ha]
  have hb' : (r - 1) * f b + f b = r * f b := by
    rw [← Nat.succ_mul, show (r - 1).succ = r by omega]
  have he' : (r - 2) * f a + 2 * f a = r * f a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hf' : (r - 2) * f b + 2 * f b = r * f b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_add r]
  change 2 * (f a + (univ.erase a).sum f) ≤ _
  have hm := Nat.mul_le_mul_left (r - 2) hab
  omega

/-- Removing two largest colour classes also controls the size by the
complement of every individual colour class. -/
theorem partition_coloring {n r : ℕ} (hr : 3 ≤ r) (H : SimpleGraph (Fin n))
    (hchi : r ≤ H.chromaticNumber) (C : H.Coloring (Fin r)) :
    ∃ (S L R : Finset (Fin n)),
    Disjoint S L ∧ Disjoint S R ∧ Disjoint L R ∧ S ∪ L ∪ R = Finset.univ ∧
    L.Nonempty ∧ R.Nonempty ∧ (∀ x ∈ L, ∀ y ∈ L, ¬ H.Adj x y) ∧
    (∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y) ∧
    (H.induce (↑S : Set (Fin n))).chromaticNumber = ↑(r-2 : ℕ) ∧
    r * S.card ≤ (r-2)*n ∧
    ∀ i, S.card + (univ.filter fun v => C v = i).card ≤ n := by
  let D : Fin r → Finset (Fin n) := fun i => univ.filter (fun v => C v = i)
  have memD (i : Fin r) (x : Fin n) : x ∈ D i ↔ C x = i := by simp [D]
  have nonemptyD (i : Fin r) : (D i).Nonempty := by
    obtain ⟨x,hx⟩ := le_chromaticNumber_iff_forall_surjective.mp hchi C i
    exact ⟨x,(memD _ _).mpr hx⟩
  have indepD (i : Fin r) : ∀ x ∈ D i, ∀ y ∈ D i, ¬ H.Adj x y :=
    fun x hx y hy e => C.valid e (((memD _ _).mp hx).trans ((memD _ _).mp hy).symm)
  obtain ⟨a,b,hba,hle,hsize⟩ := top_two hr (fun i => (D i).card)
  have hsum : ∑ i, (D i).card = n := by
    simpa [D] using sum_card_fiberwise_eq_card_filter
      (univ : Finset (Fin n)) (univ : Finset (Fin r)) C
  rw [hsum] at hsize
  let S := (univ : Finset (Fin n)) \ (D a ∪ D b)
  have hda : Disjoint S (D a) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_left _ h')
  have hdb : Disjoint S (D b) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_right _ h')
  have hdab : Disjoint (D a) (D b) := disjoint_left.mpr fun x ha hb =>
    hba (((memD _ _).mp hb).symm.trans ((memD _ _).mp ha))
  have hcov : S ∪ D a ∪ D b = univ := by
    rw [union_assoc]
    exact sdiff_union_of_subset (subset_univ _)
  refine ⟨S,D a,D b,hda,hdb,hdab,hcov,nonemptyD a,
    nonemptyD b,indepD a,indepD b,?_,?_⟩
  · refine le_antisymm ?_ (core_chi_lower H hchi _ _ _ hcov (indepD a) (indepD b))
    let P := ((univ : Finset (Fin r)).erase a).erase b
    have hcP : Fintype.card ↥P = r - 2 := by
      rw [Fintype.card_coe, show P = _ from rfl, card_erase_of_mem
        (mem_erase.mpr ⟨hba,mem_univ _⟩), card_erase_of_mem (mem_univ _)]
      simp
      omega
    have hp (x : ↥(↑S : Set (Fin n))) : C x.val ∈ P := by
      have ha := disjoint_left.mp hda x.property
      have hb := disjoint_left.mp hdb x.property
      exact mem_erase.mpr ⟨mt (memD b x.val).mpr hb,
        mem_erase.mpr ⟨mt (memD a x.val).mpr ha,mem_univ _⟩⟩
    let C' : (H.induce (↑S : Set (Fin n))).Coloring ↥P :=
      Coloring.mk (fun x => ⟨C x.val, hp x⟩) fun {_ _} h e =>
        C.valid (induce_adj.mp h) (congrArg Subtype.val e)
    rw [← hcP]
    exact C'.colorable.chromaticNumber_le
  · have hsizeS : S.card + ((D a).card + (D b).card) = n := by
      rw [← card_union_of_disjoint hdab, ← card_union_of_disjoint
        (disjoint_union_right.mpr ⟨hda,hdb⟩), ← union_assoc, hcov]
      simp
    refine ⟨?_,fun i => ?_⟩
    · have ha := congrArg (r * ·) hsizeS
      rw [Nat.mul_add] at ha
      have hb : (r - 2) * n + 2 * n = r * n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    · change S.card + (D i).card ≤ n
      have h := hle i
      omega

/-- For every order, reducing to two independent parts leaves a host
of chromatic number exactly `r-2` and order at most `(1-2/r)n`. -/
theorem partition_bound {n r : ℕ} (hr : 3 ≤ r) (G : SimpleGraph (Fin n))
    (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber) :
    ∃ (H : SimpleGraph (Fin n)) (S L R : Finset (Fin n)),
    H.CliqueFree 3 ∧ r ≤ H.chromaticNumber ∧ G.edgeSet.ncard ≤ H.edgeSet.ncard ∧
    Disjoint S L ∧ Disjoint S R ∧ Disjoint L R ∧ S ∪ L ∪ R = Finset.univ ∧
    L.Nonempty ∧ R.Nonempty ∧ (∀ x ∈ L, ∀ y ∈ L, ¬ H.Adj x y) ∧
    (∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y) ∧
    (H.induce (↑S : Set (Fin n))).chromaticNumber = ↑(r-2 : ℕ) ∧
    r * S.card ≤ (r-2)*n := by
  obtain ⟨H,htH,hchi,hmax⟩ := extremal_exact_color hr G ht hc
  obtain ⟨C⟩ := chromaticNumber_le_iff_colorable.mp hchi.le
  obtain ⟨S,L,R,a,b,c,d,e,f,g,i,j,k,_⟩ := partition_coloring hr H hchi.ge C
  exact ⟨H,S,L,R,htH,hchi.ge,hmax G ht hc,a,b,c,d,e,f,g,i,j,k⟩

end Erdos1011
