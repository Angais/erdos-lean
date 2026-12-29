import Erdos1011.Sharp

/-!
# A sharper simultaneous bound

In a hypothetical high-chromatic residual graph, deleting any independent
set still leaves a witness two colours below the target. Use whichever
is smaller between this witness and the supplied one. Comparing the
edge count with a padded Mycielski graph controls the number of edges
available inside the residual graph.
-/

set_option autoImplicit false

namespace Erdos1011

open SimpleGraph Finset CoreBound
open scoped Classical

variable {n r h : ℕ}

namespace CoreBound

private theorem shortened_witness {V : Type} [Fintype V] (hr : 3 ≤ r)
    (W : SimpleGraph (Fin h)) (htW : W.CliqueFree 3)
    (hcW : ↑(r-2 : ℕ) ≤ W.chromaticNumber)
    (F : SimpleGraph V) (ht : F.CliqueFree 3)
    (hc : ¬ F.chromaticNumber ≤ ↑(r - 2 : ℕ))
    (A : Finset V) (hA : Stable F A) :
    ∃ (g : ℕ) (J : SimpleGraph (Fin g)), J.CliqueFree 3 ∧ ↑(r-2 : ℕ) ≤ J.chromaticNumber ∧
      1 ≤ g ∧ g ≤ h ∧ A.card + g ≤ Fintype.card V := by
  have pos (t : ℕ) (J : SimpleGraph (Fin t)) (hj : ↑(r-2 : ℕ) ≤ J.chromaticNumber) :
      1 ≤ t := by
    have h := le_chromaticNumber_iff_colorable.mp hj _ (colorable_of_fintype J)
    rw [Fintype.card_fin] at h
    omega
  by_cases he : A.card + h ≤ Fintype.card V
  · exact ⟨h,W,htW,hcW,pos h W hcW,le_rfl,he⟩
  let T := univ \ A
  let K := F.induce (↑T : Set V)
  have htK : K.CliqueFree 3 := ht.comap (Embedding.induce _).isContained
  have hk : ↑(r-2 : ℕ) ≤ K.chromaticNumber := by
    refine le_chromaticNumber_iff_coloring.mpr ?_
    intro m C
    by_contra! h
    apply hc
    let c : V → Option (Fin m) := fun x => if h : x ∈ T then some (C ⟨x,h⟩) else none
    have valid : ∀ {x y}, F.Adj x y → c x ≠ c y := by
      intro x y he
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
      · have hv := C.valid (show K.Adj ⟨x,hx⟩ ⟨y,hy⟩ from induce_adj.mpr he)
        simpa [c,hx,hy] using hv
      · simp [c,hx,hy]
      · simp [c,hx,hy]
      · simp [T] at hx hy
        exact (hA _ hx _ hy he).elim
    exact ((Coloring.mk c valid).colorable.mono (by simp; omega : _ ≤ r-2)).chromaticNumber_le
  obtain ⟨J,htJ,hcJ,_⟩ := realise_on_fin K htK hk (Nat.zero_le _) (Fintype.card_coe T)
  have hcard : T.card + A.card = Fintype.card V := by
    rw [← card_union_of_disjoint (show Disjoint T A from sdiff_disjoint),
      sdiff_union_of_subset (subset_univ _),card_univ]
  exact ⟨T.card,J,htJ,hcJ,pos _ J hcJ,by omega,by omega⟩


private theorem cross {a b c d : ℕ} (h : a ≤ b) (h' : c ≤ d) :
    a*d + b*c ≤ a*c + b*d := by
  nlinarith only [h,h']

/-- The extra constant in the exact double construction absorbs the
difference between the witness order and the order plus one. -/
private theorem impossible_order {s a e m p q d n : ℕ}
    (hd : 2 ≤ d) (hn : 11*d ≤ n) (hs : 3*s ≤ 8*d) (hs' : n ≤ 5*s)
    (hc : a+d ≤ s+1) (hcard : s+p+q = n)
    (hlo : n^2 + 24*d ≤ 17 + 4*m + 2*d*n + 7*d^2)
    (hhi : m ≤ e+p*q+s*a)
    (hpad : 4*e+n*a ≤ 5*s*a) : False := by
  have hpq : 4*p*q + 2*n*s ≤ n^2+s^2 := by
    subst n
    rcases le_total p q with h|h <;> linarith only [cross h h]
  have h₁ : 24*d+2*n*s+n*a ≤ 17+2*d*n+7*d^2+s^2+9*s*a := by
    linarith only [hlo,hhi,hpad,hpq]
  have h₂ : 24*d+3*n*s+9*s*d+n ≤ 17+3*d*n+7*d^2+10*s^2+9*s := by
    linarith only [h₁,cross hc (show n ≤ 9*s by omega)]
  have h₃ : 11*d+42*s*d ≤ 17+40*d^2+10*s^2 := by
    linarith only [h₂,cross hn (show d ≤ s by omega),hn,hs]
  have h₄ : 40*d^2+10*s^2 ≤ 42*s*d := by
    linarith only [cross hs (show 2*d ≤ s by omega),Nat.mul_le_mul_right d hs,
      Nat.zero_le (d^2)]
  omega


private theorem padded_cost {V : Type} [Fintype V] {p q : ℕ} (hr : 3 ≤ r)
    (F : SimpleGraph V) (ht : F.CliqueFree 3)
    (hc : ¬ F.chromaticNumber ≤ ↑(r - 2 : ℕ))
    (A : Finset V) (hA : Stable F A) (hn : Fintype.card V + p + q = n)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 3 * Fintype.card V ≤ n)
    (he : ∀ U : SimpleGraph (Fin n), U.CliqueFree 3 → r ≤ U.chromaticNumber →
      U.edgeSet.ncard ≤ F.edgeSet.ncard+p*q+Fintype.card V*A.card) :
    n ≤ 5 * Fintype.card V ∧ 4 * F.edgeSet.ncard + n*A.card ≤ 5 * Fintype.card V*A.card := by
  constructor
  · by_contra! h
    obtain ⟨U,htU,hcU,heU⟩ := too_many_colours hr F ht hc A hA hn hp hq h.le
    exact heU.not_ge (he U htU hcU)
  have hchi : ↑(r - 1 : ℕ) ≤ F.chromaticNumber := by
    refine le_chromaticNumber_iff_colorable.mpr ?_
    intro m hm
    by_contra! h
    exact hc (hm.mono (show m ≤ r - 2 by omega)).chromaticNumber_le
  let a := max p q
  let b := min p q
  let t := a - Fintype.card V
  have ha : Fintype.card V + t = a := by omega
  have hb : 1 ≤ b := by omega
  have hn' : Fintype.card V + (Fintype.card V + t) + b = n := by omega
  obtain ⟨U,htU,hcU,heU⟩ := padded_mycielski F ht hchi A hA hb hn'
  have hab : a * b = p * q := by
    rcases le_total p q with h|h
    · rw [show a = q from max_eq_right h, show b = p from min_eq_left h, Nat.mul_comm]
    · rw [show a = p from max_eq_left h, show b = q from min_eq_right h]
  rw [ha,hab] at heU
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hcU
  have hb' : n ≤ 3 * Fintype.card V + 2*t := by omega
  linarith only [heU.trans (he U htU hcU),Nat.mul_le_mul_right A.card hb']

private theorem small_order {s d n m : ℕ} (hn : 11*d ≤ n) (hp : 0 < n)
    (hlo : n^2 ≤ 4*m + 2*d*n + 7*d^2) (hhi : 4*m+n*s ≤ n^2) :
    3*s ≤ 8*d := by
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [hlo,hhi,Nat.mul_le_mul_right d hn,Nat.zero_le (d^2)]

/-- At sufficiently large orders, *every* maximum induced bipartite
subgraph with two nonempty sides of *every* edge maximizer leaves a
core of chromatic number exactly two less than the threshold. -/
theorem minimum_core_eleven (hr : 3 ≤ r)
    (W : SimpleGraph (Fin h)) (htW : W.CliqueFree 3)
    (hcW : ↑(r-2 : ℕ) ≤ W.chromaticNumber) (hn : 11*(h+1) ≤ n)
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
    n*S.card ≤ 2*(h+1)*n + 7*(h+1)^2 ∧ 3*S.card ≤ 8*(h+1) := by
  obtain ⟨hx,hy,hcard,hD⟩ :=
    split_estimates hr H ht hc S P Q hsp hsq hpq hcov hl hr' hnl hnr hmax
  obtain ⟨U,htU,hcU,heU⟩ := double_comparison hr W htW hcW (show 5*h+3 ≤ n by omega)
  have he' := he U htU hcU
  have bound : n*S.card ≤ 2*(h+1)*n + 7*(h+1)^2 := by omega
  have small : 3*S.card ≤ 8*(h+1) :=
    small_order hn (show 0 < n by omega) (by omega) hD
  refine ⟨le_antisymm ?_ (core_chi_lower H hc _ _ _ hcov hl hr'),bound,small⟩
  by_contra hm
  obtain ⟨A,hA,hE⟩ := bound_edges H ht S P Q hsp hsq hpq hcov hl hr' hx hy
  have htF : (H.induce (↑S : Set (Fin n))).CliqueFree 3 :=
    ht.comap (Embedding.induce _).isContained
  have hs' : Fintype.card ↥(↑S : Set (Fin n)) = S.card := Fintype.card_coe S
  obtain ⟨g,J,htJ,hcJ,hg,hgh,hgA⟩ := shortened_witness hr W htW hcW _ htF hm A hA
  have hng : 11*(g+1) ≤ n := by omega
  obtain ⟨K,htK,hcK,heK⟩ := exact_double_comparison hr J htJ hcJ (show 5*g+3 ≤ n by omega)
  have heK' := he K htK hcK
  have small' : 3*S.card ≤ 8*(g+1) :=
    small_order hng (show 0 < n by omega) (by omega) hD
  obtain ⟨hs,hpad⟩ := padded_cost hr _ htF hm A hA
    (show Fintype.card ↥(↑S : Set (Fin n)) + P.card + Q.card = n by rwa [hs'])
    (card_pos.mpr hnl) (card_pos.mpr hnr) (by omega) (by
      intro L htL hcL
      rw [hs']
      exact (he L htL hcL).trans hE)
  rw [hs'] at hs hpad
  exact impossible_order (by omega : 2 ≤ g+1) hng small' hs (by omega : A.card+(g+1) ≤ S.card+1)
    hcard (by omega) hE hpad

end CoreBound

/-- Uniformly in the order, a witness two colours lower suffices. Both
the relative and the absolute order bounds hold for the same core. -/
theorem partition_seven {n r h : ℕ} (hr : 3 ≤ r)
    (W : SimpleGraph (Fin h)) (htW : W.CliqueFree 3)
    (hcW : ↑(r-2 : ℕ) ≤ W.chromaticNumber)
    (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber) :
    ∃ (H : SimpleGraph (Fin n)) (S L R : Finset (Fin n)),
    H.CliqueFree 3 ∧ r ≤ H.chromaticNumber ∧ G.edgeSet.ncard ≤ H.edgeSet.ncard ∧
    Disjoint S L ∧ Disjoint S R ∧ Disjoint L R ∧ S ∪ L ∪ R = Finset.univ ∧
    L.Nonempty ∧ R.Nonempty ∧ (∀ x ∈ L, ∀ y ∈ L, ¬ H.Adj x y) ∧
    (∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y) ∧
    (H.induce (↑S : Set (Fin n))).chromaticNumber = ↑(r-2 : ℕ) ∧
    r * S.card ≤ (r-2)*n ∧ S.card ≤ 7*(h+1) := by
  by_cases hn : n ≤ 7*(h+1)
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
  by_cases hlarge : 11*(h+1) ≤ n
  · obtain ⟨hchi',_,hs⟩ := minimum_core_eleven hr W htW hcW hlarge H z.free z.chi he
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
