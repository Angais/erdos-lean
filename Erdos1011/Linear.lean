import Erdos1011.Coefficients

/-!
# Empty padding already suffices above a linear cutoff

Among all edge maximizers, maximize the total coverage by two disjoint
independent sets. If a pair of padding labels improves either gain, the
gain neighborhoods, enlarged with the new vertices, give a strictly
larger coverage at no edge cost. This argument works at the query order,
without a stabilization hypothesis or a restriction to two core sizes.
-/

namespace Erdos1011
open Finset SimpleGraph

variable {V : Type} [Fintype V] {n r e z m : ℕ}

def Capacity (n r e z : ℕ) : Prop :=
  ∀ (J : SimpleGraph (Fin n)) (L R : Finset (Fin n)),
    CoreBound.Eligible r e J L R → L.card + R.card ≤ z

omit [Fintype V] in
private theorem split_one (G : SimpleGraph V) (L : Finset V) (hl : Stable G L)
    (ht : 2 ≤ L.card) :
    ∃ P Q, Stable G P ∧ Stable G Q ∧ Disjoint P Q ∧ P.Nonempty ∧ Q.Nonempty ∧
      P.card + Q.card = L.card := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < L.card)
  have he := card_erase_of_mem hx
  refine ⟨{x},L.erase x,by simp [Stable],?_,?_,singleton_nonempty _,card_pos.mp (by omega),?_⟩
  · exact fun a ha b hb => hl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  · simp
  · rw [card_singleton]
    omega

omit [Fintype V] in
private theorem both_sides (G : SimpleGraph V) (L R : Finset V)
    (hl : Stable G L) (hr : Stable G R) (hd : Disjoint L R)
    (ht : 2 ≤ L.card + R.card) :
    ∃ P Q, Stable G P ∧ Stable G Q ∧ Disjoint P Q ∧ P.Nonempty ∧ Q.Nonempty ∧
      P.card + Q.card = L.card + R.card := by
  by_cases hx : L.Nonempty
  · by_cases hy : R.Nonempty
    · exact ⟨L,R,hl,hr,hd,hx,hy,rfl⟩
    · rw [not_nonempty_iff_eq_empty.mp hy,card_empty,add_zero] at ht ⊢
      exact split_one G L hl ht
  · rw [not_nonempty_iff_eq_empty.mp hx,card_empty,zero_add] at ht ⊢
    exact split_one G R hr ht

theorem Capacity.bound (cap : Capacity n r e z) (hz : 2 ≤ z)
    (G : SimpleGraph V) (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber)
    (he : e ≤ G.edgeSet.ncard) (hn : Fintype.card V = n)
    (L R : Finset V) (hl : Stable G L) (hr : Stable G R) (hd : Disjoint L R) :
    L.card + R.card ≤ z := by
  classical
  by_contra! h
  obtain ⟨P,Q,hp,hq,hdis,hne,hne',hs⟩ := both_sides G L R hl hr hd (by omega)
  let f : V ≃ Fin n := Fintype.equivOfCardEq (by simpa using hn)
  let J := G.comap f.symm
  let iso : J ≃g G := Iso.comap f.symm G
  have hp' (A : Finset V) (ha : Stable G A) : CoreBound.Stable J (A.image f) := by
    intro x hx y hy hed
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    apply ha a ha' b hb'
    change G.Adj (f.symm (f a)) (f.symm (f b)) at hed
    simpa using hed
  have hJ : CoreBound.Eligible r e J (P.image f) (Q.image f) :=
    ⟨ht.comap iso.isContained,hc.trans_eq (chromaticNumber_congr iso).symm,
      he.trans_eq (ncard_iso iso).symm,hp' P hp,hp' Q hq,
      (disjoint_image f.injective).mpr hdis,hne.image _,hne'.image _⟩
  have ht' := cap J _ _ hJ
  rw [card_image_of_injective _ f.injective,card_image_of_injective _ f.injective] at ht'
  omega

theorem Capacity.pad (cap : Capacity n r e z) (hz : 2 ≤ z)
    (G : SimpleGraph V) (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber)
    (P Q : Finset V) (hp : Stable G P) (hq : Stable G Q) (hd : Disjoint P Q)
    (hn : Fintype.card V ≤ n)
    (he : e ≤ G.edgeSet.ncard + peak P.card Q.card 1 (n-Fintype.card V)) :
    P.card + Q.card + (n-Fintype.card V) ≤ z := by
  classical
  obtain ⟨x,y,hxy,hpk⟩ := peak_attained P.card Q.card 1 (n-Fintype.card V) le_rfl
  let l := fun _ : Fin x => P
  let q := fun _ : Fin y => Q
  let H := completed G l q
  have htH : H.CliqueFree 3 := completed_free ht (fun _ => hp) (fun _ => hq)
  let f : G →g H := ⟨Sum.inl,fun {_ _} a => a⟩
  have hcH := hc.trans (chromaticNumber_mono_of_hom f)
  have heH : H.edgeSet.ncard = G.edgeSet.ncard + peak P.card Q.card 1 (n-Fintype.card V) := by
    unfold H
    rw [count_completed,total,← hpk]
    simp [q,l,flag,hd]
    ring
  have hh : Fintype.card (V ⊕ Fin x ⊕ Fin y) = n := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨L,R,hL,hR,hlr,hl',hr'⟩ := extend_split G P Q hp hq hd x y
  have h := cap.bound hz H htH hcH (he.trans_eq heH.symm) hh L R hL hR hlr
  omega

theorem Capacity.clear (cap : Capacity n r e z) (hr : 3 ≤ r) (hz : 2 ≤ z)
    (hs : m + z = n) (R : Row m) (h : R.valid r) (hw : R.width ≤ n)
    (he : e ≤ R.value n) : e ≤ R.clear.value n := by
  classical
  obtain ⟨hp,hq,hd⟩ := R.split h
  have hc := R.base_color (by omega : 0 < r) h
  have ht : R.base.CliqueFree 3 := by
    obtain ⟨ht,_,_,_,_,_,_,hl,hq,_⟩ := h
    exact completed_free ht (fun i => hl _ i.property) (fun j => hq _ j.property)
  have hcard : Fintype.card R.Domain = R.width := by
    simp [Row.Domain,Row.width,add_assoc]
  have hub := cap.pad hz R.base ht hc R.P R.Q hp hq hd (hcard.le.trans hw)
    (by rwa [R.base_edges,R.first_size,R.second_size,hcard])
  rw [hcard,R.first_size,R.second_size] at hub
  have hl := h.2.2.2.2.2.1
  have hq' := h.2.2.2.2.2.2.1
  unfold Row.width at hub hw
  have hu : gainL R.a R.right = R.right.card := by omega
  have hv : gainR R.left R.b = R.left.card := by omega
  simpa only [Row.clear,Row.value,Row.width,hu,hv,left_empty,right_empty] using he

/-- Only the core and the two minimal families need be specified. -/
def simpleTable (r b : ℕ) : Finset Entry :=
  (range (b+1)).biUnion fun i =>
    letI := Code.test (m := i) r
    ((univ : Finset (Seed i)).filter fun X => (Code.row (Seed.code X)).valid r).image
      (fun X => Code.toEntry (Seed.code X))

theorem mem_simpleTable {E : Entry} {b : ℕ} : E ∈ simpleTable r b ↔
    ∃ i ≤ b, ∃ X : Seed i, (Code.row (Seed.code X)).valid r ∧ Code.toEntry (Seed.code X) = E := by
  simp [simpleTable]

theorem simple_subset (r b : ℕ) : simpleTable r b ⊆ catalog r b := by
  intro E he
  obtain ⟨i,hi,X,hx,rfl⟩ := mem_simpleTable.mp he
  exact catalog_mem.mpr ⟨i,hi,Seed.code X,hx,rfl⟩

theorem Row.clear_simple {b : ℕ} (R : Row m) (h : R.valid r) (hm : m ≤ b)
    (ha : r*m ≤ (r-2)*n) (hw : R.width ≤ n) :
    R.clear.value n + 1 ≤ query (simpleTable r b) r n := by
  obtain ⟨x,hx⟩ := Code.onto R
  let X : Seed m := (x.1,x.2.1,x.2.2.1)
  have he : Code.row (Seed.code X) = R.clear := by rw [← hx]; rfl
  have hh : Code.toEntry (Seed.code X) ∈ simpleTable r b := mem_simpleTable.mpr
    ⟨m,hm,X,he.symm ▸ R.clear_valid h,rfl⟩
  have hu := Finset.le_sup (f := fun E => E.eval r n) hh
  rw [Code.eval_eq,he,ite_eq_left ⟨ha,show R.clear.width ≤ n from hw⟩] at hu
  exact hu

/-- Necessary inequalities for the size of a minimum deletion at the query order. -/
def useSize (r n i : ℕ) : Prop :=
  height (r-2) ≤ i ∧ 3*i ≤ 8*d r ∧
  n*i + 24*d r ≤ 17 + 2*d r*n + 7*(d r)^2 ∧
  2*n*i + 24*d r ≤ 17 + 2*d r*n + 7*(d r)^2 + 5*i^2

instance (r n i : ℕ) : Decidable (useSize r n i) := by
  unfold useSize
  infer_instance

/-- An empty-padding table at every surviving size. -/
def linearTable (r n : ℕ) : Finset Entry :=
  ((range (8*d r/3+1)).filter (useSize r n)).biUnion fun i =>
    letI := Code.test (m := i) r
    ((univ : Finset (Seed i)).filter fun X => (Code.row (Seed.code X)).valid r).image
      (fun X => Code.toEntry (Seed.code X))

theorem mem_linear {E : Entry} : E ∈ linearTable r n ↔
    ∃ i, useSize r n i ∧ ∃ X : Seed i, (Code.row (Seed.code X)).valid r ∧
      Code.toEntry (Seed.code X) = E := by
  unfold linearTable
  simp only [mem_biUnion,mem_filter,mem_range,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,⟨_,hi⟩,hx⟩
    exact ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    have := hi.2.1
    exact ⟨i,⟨by omega,hi⟩,hx⟩

theorem linear_subset (r n : ℕ) : linearTable r n ⊆ simpleTable r (8*d r/3) := by
  intro E he
  obtain ⟨i,hi,hx⟩ := mem_linear.mp he
  have := hi.2.1
  exact mem_simpleTable.mpr ⟨i,by omega,hx⟩

theorem Row.clear_linear (R : Row m) (h : R.valid r) (hm : useSize r n m)
    (ha : r*m ≤ (r-2)*n) (hw : R.width ≤ n) :
    R.clear.value n + 1 ≤ query (linearTable r n) r n := by
  obtain ⟨x,hx⟩ := Code.onto R
  let X : Seed m := (x.1,x.2.1,x.2.2.1)
  have he : Code.row (Seed.code X) = R.clear := by rw [← hx]; rfl
  have hh : Code.toEntry (Seed.code X) ∈ linearTable r n := mem_linear.mpr
    ⟨m,hm,X,he.symm ▸ R.clear_valid h,rfl⟩
  have hu := Finset.le_sup (f := fun E => E.eval r n) hh
  rw [Code.eval_eq,he,ite_eq_left ⟨ha,show R.clear.width ≤ n from hw⟩] at hu
  exact hu

private theorem meets_tests {s p q : ℕ}
    (h0 : height (r-2) ≤ s) (h1 : 3*s ≤ 8*d r) (hs : s+p+q=n)
    (hlo : n^2+24*d r ≤ 17+4*e+2*d r*n+7*(d r)^2)
    (hd : 4*e+n*s ≤ n^2) (hed : e ≤ p*q+s^2) : useSize r n s := by
  refine ⟨h0,h1,by omega,?_⟩
  have hm : 4*e+2*n*s ≤ n^2+5*s^2 := by
    rw [← hs]
    nlinarith [sq_nonneg ((p : ℤ) - q)]
  omega

theorem threshold_linear (hr : 3 ≤ r) (hn : 11*d r ≤ n) :
    IsLeast (thresholds r n) (query (linearTable r n) r n) := by
  classical
  have sub : linearTable r n ⊆ catalog r (cutoff r) := by
    intro E hE
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_linear.mp hE
    have := hi.2.1
    exact catalog_mem.mpr ⟨i,by unfold d at this; unfold cutoff; omega,Seed.code x,hx,rfl⟩
  refine ⟨?_,fun p hp => (Finset.sup_mono sub).trans ((query_threshold hr n).2 hp)⟩
  intro G hm hc ht
  obtain ⟨W,htW,hcW⟩ := height_spec (r-2)
  obtain ⟨K,htK,hchi,hbest⟩ := extremal_exact_color hr G ht hc
  obtain ⟨H,P,Q,z,_,hmax⟩ := CoreBound.largest_split hr K htK hchi.ge
  have he (U : SimpleGraph (Fin n)) (htU : U.CliqueFree 3) (hcU : r ≤ U.chromaticNumber) :
      U.edgeSet.ncard ≤ H.edgeSet.ncard := (hbest U htU hcU).trans z.edges
  let S := (univ : Finset (Fin n)) \ (P ∪ Q)
  have hsp : Disjoint S P := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_left _ h')
  have hsq : Disjoint S Q := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_right _ h')
  have hcov : S ∪ P ∪ Q = univ := by rw [union_assoc]; exact sdiff_union_of_subset (subset_univ _)
  have hfix (L R : Finset (Fin n)) (hl : Stable H L) (hr : Stable H R) (hd : Disjoint L R)
      (hnl : L.Nonempty) (hnr : R.Nonempty) : L.card + R.card ≤ P.card + Q.card :=
    hmax H L R ⟨z.free,z.chi,le_rfl,hl,hr,hd,hnl,hnr⟩
  obtain ⟨hchi',_,hs⟩ := CoreBound.minimum_core_eleven hr W htW hcW hn H z.free z.chi he
    S P Q hsp hsq z.disj hcov z.left z.right z.lpos z.rpos hfix
  obtain ⟨hx,hy,hcard,hD⟩ := CoreBound.split_estimates hr H z.free z.chi S P Q hsp hsq
    z.disj hcov z.left z.right z.lpos z.rpos hfix
  have hed := CoreBound.split_upper H z.free S P Q hsp hsq z.disj hcov z.left z.right hx hy
  obtain ⟨U,htU,hcU,hu⟩ := CoreBound.exact_double_comparison hr W htW hcW
    (show 5*height (r-2)+3 ≤ n by unfold d at hn; omega)
  have hhi := he U htU hcU
  obtain ⟨R,hR,hw,hu'⟩ := partition_to_row (by omega : 0 < r) H S P Q z.free z.chi
    hsp hsq z.disj hcov z.lpos z.rpos z.left z.right hchi'
  have hsize : r*S.card ≤ (r-2)*n := by
    change 3*S.card ≤ 8*d r at hs
    have h : (r - 2) * S.card + 2 * S.card = r * S.card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hnn : S.card + 2*S.card ≤ n := by omega
    have hi := Nat.mul_le_mul_left (r-2) hnn
    rw [Nat.mul_add] at hi
    have hp := Nat.mul_le_mul_right (2*S.card) (show 1 ≤ r-2 by omega)
    rw [one_mul] at hp
    omega
  have h0 := height_min (show Feasible (r-2) S.card from ⟨R.core,hR.1,hR.2.1.ge⟩)
  have hh := meets_tests h0 hs hcard (by unfold d; omega) hD hed
  have cap : Capacity n r H.edgeSet.ncard (P.card + Q.card) := hmax
  have hP := card_pos.mpr z.lpos
  have hQ := card_pos.mpr z.rpos
  have hc' := cap.clear hr (by omega) (by omega : S.card + (P.card + Q.card) = n) R hR hw hu'
  have hlt := (Nat.add_le_add_right ((he G ht hc).trans hc') 1).trans
    (R.clear_linear hR hh hsize hw)
  omega

theorem answer_linear (hr : 3 ≤ r) (hn : 11*d r ≤ n) :
    erdos_1011.answer r n = query (linearTable r n) r n :=
  (erdos_1011 r n).unique (threshold_linear hr hn)

end Erdos1011
