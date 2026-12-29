import Erdos1011.Small

/-!
# An order bound from a witness two colours lower

A double Mycielski comparison bounds the size of a minimum bipartizing
deletion. Among all edge maximizers, take one with a largest induced
bipartite subgraph. Either side can occur as a single colour class.
This controls the intermediate orders, while at large orders the
minimum deletion itself has the required chromatic number.
-/

set_option autoImplicit false

namespace Erdos1011

open SimpleGraph Finset CoreBound
open scoped Classical

variable {n r h : ℕ}

namespace CoreBound

/-- A witness two colours lower supplies a quadratic comparison, using
the first shadow class for the extra vertices in the second step. -/
theorem exact_double_comparison (hr : 3 ≤ r)
    (W : SimpleGraph (Fin h)) (htW : W.CliqueFree 3)
    (hcW : ↑(r-2 : ℕ) ≤ W.chromaticNumber) (hn : 5*h+3 ≤ n) :
    ∃ U : SimpleGraph (Fin n), U.CliqueFree 3 ∧ ↑r ≤ U.chromaticNumber ∧
      n^2 + 24*(h+1) ≤ 17 + 4*U.edgeSet.ncard + 2*(h+1)*n + 7*(h+1)^2 := by
  let V := Fin h ⊕ Fin h ⊕ Fin 0 ⊕ Fin 1
  let F : SimpleGraph V := padded W ∅ 0 1
  have htF : F.CliqueFree 3 := padded_free W ∅ htW (by simp)
  have hcF : ↑(r-1 : ℕ) ≤ F.chromaticNumber := by
    rw [show r-1 = r-2+1 by omega]
    exact padded_chromatic W ∅ hcW (le_refl 1)
  have hcard : Fintype.card V = 2*h+1 := by simp [V]; omega
  have hF : h ≤ F.edgeSet.ncard := by
    have he := padded_edges (t := 0) (b := 1) W ∅
    simp only [Fintype.card_fin, add_zero, mul_one, zero_mul] at he
    exact (Nat.le_add_left _ _).trans he
  let shadow : Fin h → V := fun x => .inr (.inl x)
  let A := univ.image shadow
  have hA : A.card = h := by
    have hinj : Function.Injective shadow := by intro x y he; exact Sum.inl.inj (Sum.inr.inj he)
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hi : Stable F A := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact not_false
  let a := (n-h-1)/2
  let b := n-h-1-a
  let t := a-(2*h+1)
  let c := b-h
  have ht : Fintype.card V + t = a := by omega
  have hb : c+h = b := by omega
  have hn' : Fintype.card V + (Fintype.card V + t) + c = n := by omega
  obtain ⟨U,htU,hcU,heU⟩ := padded_mycielski F htF hcF A hi (show 1 ≤ c by omega) hn'
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hcU
  rw [ht,hA] at heU
  refine ⟨U,htU,hcU,?_⟩
  have haux : ∀ a b h t c n m e : ℕ, (b = a ∨ b = a+1) → n = h+1+a+b →
      2*h+1+t = a → c+h = b → h ≤ m → 3*m+a*c+t*h ≤ e →
      n^2 + 24*(h+1) ≤ 17 + 4*e + 2*(h+1)*n + 7*(h+1)^2 := by
    intro a b h t c n m e hab hn ht hc hm he
    have hprod := congrArg (· * h) ht
    have hprod' := congrArg (a * ·) hc
    subst n
    rcases hab with rfl | rfl <;> nlinarith
  exact haux a b h t c n _ _ (by omega) (by omega) (by omega) hb hF heU

theorem double_comparison (hr : 3 ≤ r)
    (W : SimpleGraph (Fin h)) (htW : W.CliqueFree 3)
    (hcW : ↑(r-2 : ℕ) ≤ W.chromaticNumber) (hn : 5*h+3 ≤ n) :
    ∃ U : SimpleGraph (Fin n), U.CliqueFree 3 ∧ ↑r ≤ U.chromaticNumber ∧
      n^2 ≤ 4*U.edgeSet.ncard + 2*(h+1)*n + 7*(h+1)^2 := by
  obtain ⟨U,ht,hc,he⟩ := exact_double_comparison hr W htW hcW hn
  exact ⟨U,ht,hc,by omega⟩



/-- Among graphs above a given edge threshold, maximize the total
number of vertices on the two independent sides. -/
structure Eligible (r e : ℕ) (H : SimpleGraph (Fin n)) (P Q : Finset (Fin n)) : Prop where
  free : H.CliqueFree 3
  chi : ↑r ≤ H.chromaticNumber
  edges : e ≤ H.edgeSet.ncard
  left : Stable H P
  right : Stable H Q
  disj : Disjoint P Q
  lpos : P.Nonempty
  rpos : Q.Nonempty

private theorem Eligible.flip {e : ℕ} {H : SimpleGraph (Fin n)} {P Q : Finset (Fin n)}
    (z : Eligible r e H P Q) : Eligible r e H Q P :=
  ⟨z.free,z.chi,z.edges,z.right,z.left,z.disj.symm,z.rpos,z.lpos⟩

theorem largest_split (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber) :
    ∃ (H : SimpleGraph (Fin n)) (P Q : Finset (Fin n)),
      Eligible r G.edgeSet.ncard H P Q ∧ Q.card ≤ P.card ∧
      ∀ (J : SimpleGraph (Fin n)) (L R : Finset (Fin n)), Eligible r H.edgeSet.ncard J L R →
        L.card + R.card ≤ P.card + Q.card := by
  let choices := univ.filter fun p : SimpleGraph (Fin n) × Finset (Fin n) × Finset (Fin n) =>
    Eligible r G.edgeSet.ncard p.1 p.2.1 p.2.2
  have hedge : ∃ u v, G.Adj u v := by
    by_contra h
    have htwo : 2 ≤ G.chromaticNumber := by
      simpa using (ENat.natCast_le_natCast.mpr (show 2 ≤ r by omega)).trans hc
    apply two_le_chromaticNumber_iff_ne_bot.mp htwo
    ext u v
    exact iff_of_false (fun he => h ⟨u,v,he⟩) (by simp)
  obtain ⟨u,v,huv⟩ := hedge
  obtain ⟨_,L,R,_,_,hlr,_,hnl,hnr,hl,hR,_⟩ := minimum_split G ht huv
  have hn : choices.Nonempty :=
    ⟨(G,L,R),mem_filter.mpr ⟨mem_univ _,ht,hc,le_rfl,hl,hR,hlr,hnl,hnr⟩⟩
  obtain ⟨⟨H,P,Q⟩,hp,hmax⟩ :=
    choices.exists_max_image (fun p => p.2.1.card + p.2.2.card) hn
  have z : Eligible r G.edgeSet.ncard H P Q := (mem_filter.mp hp).2
  have best (J : SimpleGraph (Fin n)) (L R : Finset (Fin n))
      (h : Eligible r H.edgeSet.ncard J L R) : L.card + R.card ≤ P.card + Q.card :=
    hmax (J,L,R) (mem_filter.mpr ⟨mem_univ _,{h with edges := z.edges.trans h.edges}⟩)
  rcases le_total Q.card P.card with h|h
  · exact ⟨H,P,Q,z,h,best⟩
  · exact ⟨H,Q,P,z.flip,h,fun J L R hJ => (best J L R hJ).trans_eq (Nat.add_comm _ _)⟩


/-- Replace one side by vertices whose entire neighbourhood is the other
side. The graph on its complement is unchanged. -/
private def resetSide (H : SimpleGraph (Fin n)) (P Q : Finset (Fin n))
    (hd : Disjoint P Q) : SimpleGraph (Fin n) where
  Adj x y := x ∈ P ∧ y ∈ Q ∨ y ∈ P ∧ x ∈ Q ∨ x ∉ P ∧ y ∉ P ∧ H.Adj x y
  symm.symm := by
    rintro x y (h | h | ⟨hx,hy,he⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hy,hx,he.symm⟩)
  loopless.irrefl := by
    rintro x (h | h | ⟨_,_,he⟩)
    · exact disjoint_left.mp hd h.1 h.2
    · exact disjoint_left.mp hd h.1 h.2
    · exact he.ne rfl

private theorem reset_properties {e : ℕ} {H : SimpleGraph (Fin n)} {S P Q : Finset (Fin n)}
    (z : Eligible r e H P Q) (hsp : Disjoint S P) (hsq : Disjoint S Q)
    (hcov : S ∪ P ∪ Q = univ) (hx : Expands H S Q) :
    let J := resetSide H P Q z.disj
    J.CliqueFree 3 ∧ H.edgeSet.ncard ≤ J.edgeSet.ncard ∧
    Stable J Q ∧ (∀ x ∈ S, Stable J (insert x P)) ∧
    ∀ x ∉ P, ∀ y ∉ P, H.Adj x y → J.Adj x y := by
  let J := resetSide H P Q z.disj
  have keep {x y : Fin n} (hx : x ∉ P) (hy : y ∉ P) : J.Adj x y ↔ H.Adj x y := by
    simp [J,resetSide,hx,hy]
  have side {x y : Fin n} (hx : x ∈ P) : J.Adj x y ↔ y ∈ Q := by
    simp [J,resetSide,hx,disjoint_left.mp z.disj hx]
  have hP : Stable J P := fun _ hx _ hy he => disjoint_left.mp z.disj hy ((side hx).mp he)
  have out {x} (hx : x ∈ Q) : x ∉ P := disjoint_left.mp z.disj.symm hx
  have hQ : Stable J Q := fun _ hx _ hy he =>
    z.right _ hx _ hy ((keep (out hx) (out hy)).mp he)
  have triangle {x y w : Fin n} (hx : x ∈ P) (hxy : J.Adj x y)
      (hxw : J.Adj x w) (hyw : J.Adj y w) : False :=
    hQ _ ((side hx).mp hxy) _ ((side hx).mp hxw) hyw
  refine ⟨?_,?_,hQ,?_,fun _ hx _ hy => (keep hx hy).mpr⟩
  · intro s hs
    obtain ⟨x,y,w,hxy,hxw,hyw,_⟩ := is3Clique_iff.mp hs
    by_cases hx : x ∈ P
    · exact triangle hx hxy hxw hyw
    by_cases hy : y ∈ P
    · exact triangle hy hxy.symm hyw hxw
    by_cases hw : w ∈ P
    · exact triangle hw hxw.symm hyw.symm hxy
    exact z.free _ (is3Clique_triple_iff.mpr
      ⟨(keep hx hy).mp hxy,(keep hx hw).mp hxw,(keep hy hw).mp hyw⟩)
  · have hs : J.induce (↑S : Set (Fin n)) = H.induce (↑S : Set (Fin n)) := by
      ext x y
      exact keep (disjoint_left.mp hsp x.property) (disjoint_left.mp hsp y.property)
    have hqs : links J Q S = links H Q S := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      exact if_congr (keep (out hx) (disjoint_left.mp hsp hy)) rfl rfl
    have hpq : links J P Q = P.card * Q.card := by
      calc
        _ = ∑ x ∈ P, ∑ _y ∈ Q, (1:ℕ) := by
          exact sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => ite_eq_left ((side hx).mpr hy)
        _ = _ := by simp
    have hc := expansion_charge z.free hx P
    change H.edgeSet.ncard ≤ J.edgeSet.ncard
    rw [count_split H S P Q hsp hsq z.disj hcov z.left z.right,
        count_split J S P Q hsp hsq z.disj hcov hP hQ,hs,hqs,hpq]
    omega
  · intro x hx a ha b hb he
    rcases mem_insert.mp ha with haeq | ha₀ <;> rcases mem_insert.mp hb with hbeq | hb₀
    · exact he.ne (haeq.trans hbeq.symm)
    · exact disjoint_left.mp hsq (haeq.symm ▸ hx) ((side hb₀).mp he.symm)
    · exact disjoint_left.mp hsq (hbeq.symm ▸ hx) ((side ha₀).mp he)
    · exact hP _ ha₀ _ hb₀ he


/-- If the complement of the first side still needs all colours, resetting
that side preserves eligibility and then any vertex of the core can be
moved onto the reset side. Maximality excludes this. -/
theorem full_class {e : ℕ} {H : SimpleGraph (Fin n)} {S P Q : Finset (Fin n)}
    (hr : 3 ≤ r) (z : Eligible r e H P Q) (hsp : Disjoint S P) (hsq : Disjoint S Q)
    (hcov : S ∪ P ∪ Q = univ) (hx : Expands H S Q)
    (hmax : ∀ (J : SimpleGraph (Fin n)) (L R : Finset (Fin n)), Eligible r H.edgeSet.ncard J L R →
      L.card + R.card ≤ P.card + Q.card) :
    ∃ (C : H.Coloring (Fin r)) (i : Fin r), P ⊆ univ.filter fun v => C v = i := by
  let J := resetSide H P Q z.disj
  obtain ⟨htJ,heJ,hQ,hP,keep⟩ := reset_properties z hsp hsq hcov hx
  have hcJ : J.Colorable (r-1) := by
    by_contra hf
    have hc : ↑r ≤ J.chromaticNumber := by
      apply le_chromaticNumber_iff_colorable.mpr
      intro m hm
      by_contra! h
      exact hf (hm.mono (by omega))
    have hpos : r-2 ≤ S.card := by
      have h := core_chi_lower H z.chi S P Q hcov z.left z.right
      have hm := le_chromaticNumber_iff_colorable.mp h _ (colorable_of_fintype _)
      rwa [show Fintype.card ↥(↑S : Set (Fin n)) = S.card from Fintype.card_coe S] at hm
    obtain ⟨x,hxS⟩ := card_pos.mp (show 0 < S.card by omega)
    have hd : Disjoint (insert x P) Q :=
      disjoint_insert_left.mpr ⟨disjoint_left.mp hsq hxS,z.disj⟩
    have he := hmax J (insert x P) Q
      ⟨htJ,hc,heJ,hP x hxS,hQ,hd,insert_nonempty _ _,z.rpos⟩
    rw [card_insert_of_notMem (disjoint_left.mp hsp hxS)] at he
    omega
  obtain ⟨C⟩ := hcJ
  let f : Option (Fin (r-1)) ≃ Fin r := Fintype.equivOfCardEq (by simp; omega)
  let c : Fin n → Fin r := fun v => f (if v ∈ P then none else some (C v))
  have valid : ∀ {u v}, H.Adj u v → c u ≠ c v := by
    intro u v huv
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
    · exact (z.left _ hu _ hv huv).elim
    · simp [c,hu,hv]
    · simp [c,hu,hv]
    · simpa [c,hu,hv] using C.valid (keep u hu v hv huv)
  refine ⟨Coloring.mk c valid,f none,fun x hx => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  change c x = f none
  simp [c,hx]


/-- For fixed sides of maximum total order, expansion holds on each
side, and the degree-sum estimate applies with the entire deletion size. -/
theorem split_estimates (hr : 3 ≤ r) (H : SimpleGraph (Fin n)) (ht : H.CliqueFree 3)
    (hc : r ≤ H.chromaticNumber) (S P Q : Finset (Fin n))
    (hsp : Disjoint S P) (hsq : Disjoint S Q) (hpq : Disjoint P Q)
    (hcov : S ∪ P ∪ Q = univ) (hl : Stable H P) (hr' : Stable H Q)
    (hnl : P.Nonempty) (hnr : Q.Nonempty)
    (hmax : ∀ L R : Finset (Fin n), Stable H L → Stable H R → Disjoint L R →
      L.Nonempty → R.Nonempty → L.card + R.card ≤ P.card + Q.card) :
    Expands H S P ∧ Expands H S Q ∧ S.card + P.card + Q.card = n ∧
    4 * H.edgeSet.ncard + n * S.card ≤ n^2 := by
  have hn : S.card + P.card + Q.card = n := by
    rw [← card_union_of_disjoint hsp, ← card_union_of_disjoint
        (disjoint_union_left.mpr ⟨hsq,hpq⟩), hcov]
    simp
  refine ⟨?_,?_,hn,?_⟩
  · apply expands_of_maximal H S P Q hsp hsq hpq hl
    intro L hL hd
    by_cases h : L.Nonempty
    · exact Nat.le_of_add_le_add_right <| hmax L Q hL hr' hd h hnr
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  · apply expands_of_maximal H S Q P hsq hsp hpq.symm hr'
    intro R hR hd
    by_cases h : R.Nonempty
    · exact Nat.le_of_add_le_add_left <| hmax P R hl hR hd.symm hnl h
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  · have hpos : 0 < H.edgeSet.ncard := by
      have htwo : 2 ≤ H.chromaticNumber := by
        simpa using (ENat.natCast_le_natCast.mpr (show 2 ≤ r by omega)).trans hc
      apply Nat.pos_of_ne_zero
      intro he
      exact two_le_chromaticNumber_iff_ne_bot.mp htwo
        (edgeSet_eq_empty.mp ((Set.ncard_eq_zero H.edgeSet.toFinite).mp he))
    apply degree_bound H S.card hpos
    intro u v huv
    obtain ⟨_,L,R,_,_,hlr,_,hnl',hnr',hl',hR',_,_,_,huv'⟩ := minimum_split H ht huv
    have h := hmax L R hl' hR' hlr hnl' hnr'
    omega

/-- At sufficiently large orders, *every* maximum induced bipartite
subgraph with two nonempty sides of *every* edge maximizer leaves a
core of chromatic number exactly two less than the threshold. -/
theorem minimum_core_chromatic (hr : 3 ≤ r)
    (W : SimpleGraph (Fin h)) (htW : W.CliqueFree 3)
    (hcW : ↑(r-2 : ℕ) ≤ W.chromaticNumber) (hn : 13*(h+1) ≤ n)
    (H : SimpleGraph (Fin n)) (ht : H.CliqueFree 3) (hc : r ≤ H.chromaticNumber)
    (he : ∀ U : SimpleGraph (Fin n), U.CliqueFree 3 → r ≤ U.chromaticNumber →
      U.edgeSet.ncard ≤ H.edgeSet.ncard)
    (S P Q : Finset (Fin n))
    (hsp : Disjoint S P) (hsq : Disjoint S Q) (hpq : Disjoint P Q)
    (hcov : S ∪ P ∪ Q = univ) (hl : Stable H P) (hr' : Stable H Q)
    (hnl : P.Nonempty) (hnr : Q.Nonempty)
    (hmax : ∀ L R : Finset (Fin n), Stable H L → Stable H R → Disjoint L R →
      L.Nonempty → R.Nonempty → L.card + R.card ≤ P.card + Q.card) :
    (H.induce (↑S : Set (Fin n))).chromaticNumber = ↑(r-2 : ℕ) ∧
    n*S.card ≤ 2*(h+1)*n + 7*(h+1)^2 ∧ 5*S.card ≤ n := by
  obtain ⟨hx,hy,hcard,hD⟩ :=
    split_estimates hr H ht hc S P Q hsp hsq hpq hcov hl hr' hnl hnr hmax
  obtain ⟨U,htU,hcU,heU⟩ := double_comparison hr W htW hcW (show 5*h+3 ≤ n by omega)
  have he' := he U htU hcU
  have bound : n*S.card ≤ 2*(h+1)*n + 7*(h+1)^2 := by omega
  have small : 5 * S.card ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    linarith only [bound,Nat.mul_le_mul_right n hn,Nat.mul_le_mul_right (h+1) hn,
      Nat.zero_le ((h+1)^2)]
  refine ⟨le_antisymm ?_ (core_chi_lower H hc _ _ _ hcov hl hr'),bound,small⟩
  by_contra hm
  obtain ⟨A,hA,hE⟩ := bound_edges H ht S P Q hsp hsq hpq hcov hl hr' hx hy
  have htF : (H.induce (↑S : Set (Fin n))).CliqueFree 3 :=
    ht.comap (Embedding.induce _).isContained
  have hs' : Fintype.card ↥(↑S : Set (Fin n)) = S.card := Fintype.card_coe S
  obtain ⟨J,htJ,hcJ,heJ⟩ := too_many_colours hr _ htF hm A hA
    (show Fintype.card ↥(↑S : Set (Fin n)) + P.card + Q.card = n by rwa [hs'])
    (card_pos.mpr hnl) (card_pos.mpr hnr) (by rwa [hs'])
  rw [hs'] at heJ
  exact heJ.not_ge ((he J htJ hcJ).trans hE)


end CoreBound

/-- Uniformly in the order, a witness two colours lower suffices. Both
the relative and the absolute order bounds hold for the same core. -/
theorem partition_sharp {n r h : ℕ} (hr : 3 ≤ r)
    (W : SimpleGraph (Fin h)) (htW : W.CliqueFree 3)
    (hcW : ↑(r-2 : ℕ) ≤ W.chromaticNumber)
    (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber) :
    ∃ (H : SimpleGraph (Fin n)) (S L R : Finset (Fin n)),
    H.CliqueFree 3 ∧ r ≤ H.chromaticNumber ∧ G.edgeSet.ncard ≤ H.edgeSet.ncard ∧
    Disjoint S L ∧ Disjoint S R ∧ Disjoint L R ∧ S ∪ L ∪ R = Finset.univ ∧
    L.Nonempty ∧ R.Nonempty ∧ (∀ x ∈ L, ∀ y ∈ L, ¬ H.Adj x y) ∧
    (∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y) ∧
    (H.induce (↑S : Set (Fin n))).chromaticNumber = ↑(r-2 : ℕ) ∧
    r * S.card ≤ (r-2)*n ∧ S.card ≤ 8*(h+1) := by
  by_cases hn : n ≤ 8*(h+1)
  · obtain ⟨H,S,L,R,a,b,c,d,e,f,g,i,j,k,l,m,o⟩ := partition_bound hr G ht hc
    exact ⟨H,S,L,R,a,b,c,d,e,f,g,i,j,k,l,m,o,
      (card_le_univ S).trans (by simpa using hn)⟩
  obtain ⟨K,htK,hchi,hbest⟩ := extremal_exact_color hr G ht hc
  obtain ⟨H,P,Q,z,hq,hmax⟩ := largest_split hr K htK hchi.ge
  have he (U : SimpleGraph (Fin n)) (htU : U.CliqueFree 3) (hcU : r ≤ U.chromaticNumber) :
      U.edgeSet.ncard ≤ H.edgeSet.ncard := (hbest U htU hcU).trans z.edges
  let S := (univ : Finset (Fin n)) \ (P ∪ Q)
  have hsp : Disjoint S P := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_left _ h')
  have hsq : Disjoint S Q := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_right _ h')
  have hcov : S ∪ P ∪ Q = univ := by
    rw [union_assoc]
    exact sdiff_union_of_subset (subset_univ _)
  have hfix (L R : Finset (Fin n)) (hl : Stable H L) (hr : Stable H R) (hd : Disjoint L R)
      (hnl : L.Nonempty) (hnr : R.Nonempty) : L.card + R.card ≤ P.card + Q.card :=
    hmax H L R ⟨z.free,z.chi,le_rfl,hl,hr,hd,hnl,hnr⟩
  have hsmall : S.card ≤ 3*(h+1) := by
    obtain ⟨_,_,_,hD⟩ :=
      split_estimates hr H z.free z.chi S P Q hsp hsq z.disj hcov z.left z.right z.lpos z.rpos hfix
    obtain ⟨U,htU,hcU,heU⟩ := double_comparison hr W htW hcW (show 5*h+3 ≤ n by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    linarith only [hD, heU, he U htU hcU,
      Nat.mul_le_mul_right (h+1) (show 7*(h+1) ≤ n by omega)]
  by_cases hlarge : 13*(h+1) ≤ n
  · obtain ⟨hchi',_,hs⟩ := minimum_core_chromatic hr W htW hcW hlarge H z.free z.chi he
      S P Q hsp hsq z.disj hcov z.left z.right z.lpos z.rpos hfix
    refine ⟨H,S,P,Q,z.free,z.chi,he G ht hc,hsp,hsq,z.disj,hcov,z.lpos,z.rpos,
      z.left,z.right,hchi',?_,by omega⟩
    have h : (r - 2) * S.card + 2 * S.card = r * S.card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hi := Nat.mul_le_mul_right (n-S.card) (show 1 ≤ r-2 by omega)
    rw [one_mul, Nat.mul_sub] at hi
    omega
  obtain ⟨_,hy,hcard,_⟩ :=
    split_estimates hr H z.free z.chi S P Q hsp hsq z.disj hcov z.left z.right z.lpos z.rpos hfix
  obtain ⟨C,i,hi⟩ := full_class hr z hsp hsq hcov hy hmax
  obtain ⟨T,L,R,a,b,c,d,e,f,g,j,k,l,hm⟩ := partition_coloring hr H z.chi C
  have hsize := (Nat.add_le_add_left (card_le_card hi) T.card).trans (hm i)
  exact ⟨H,T,L,R,z.free,z.chi,he G ht hc,a,b,c,d,e,f,g,j,k,l,by omega⟩

end Erdos1011
