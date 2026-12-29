import Erdos1011.Recenter

namespace Erdos1011
open Finset SimpleGraph Sum

variable {V : Type} [Fintype V] {x y n r : ℕ}

omit [Fintype V] in
theorem extend_split (H : SimpleGraph V) (P Q : Finset V)
    (hp : Stable H P) (hq : Stable H Q) (hd : Disjoint P Q) (x y : ℕ) :
    let G := completed H (fun _ : Fin x => P) (fun _ : Fin y => Q)
    ∃ L R, Stable G L ∧ Stable G R ∧ Disjoint L R ∧
      L.card = P.card + y ∧ R.card = Q.card + x := by
  classical
  intro G
  let e : V → V ⊕ Fin x ⊕ Fin y := inl
  let l : Fin x → V ⊕ Fin x ⊕ Fin y := fun i => inr (inl i)
  let q : Fin y → V ⊕ Fin x ⊕ Fin y := fun i => inr (inr i)
  let L := P.image e ∪ univ.image q
  let R := Q.image e ∪ univ.image l
  have he : Function.Injective e := Sum.inl_injective
  have hl : Function.Injective l := by intro i j h; exact inl.inj (inr.inj h)
  have hq' : Function.Injective q := by intro i j h; exact inr.inj (inr.inj h)
  have eL : Disjoint (P.image e) (univ.image q) := by
    refine disjoint_left.mpr ?_
    intro z h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,hj⟩ := mem_image.mp k
    contradiction
  have eR : Disjoint (Q.image e) (univ.image l) := by
    refine disjoint_left.mpr ?_
    intro z h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,hj⟩ := mem_image.mp k
    contradiction
  have ml {z} (h : z ∈ L) : (∃ i ∈ P, e i = z) ∨ ∃ j, q j = z := by
    simpa [L] using h
  have mr {z} (h : z ∈ R) : (∃ i ∈ Q, e i = z) ∨ ∃ j, l j = z := by
    simpa [R] using h
  refine ⟨L,R,?_,?_,?_,?_,?_⟩
  · intro a ha b hb
    rcases ml ha with ⟨u,hu,rfl⟩|⟨u,rfl⟩ <;> rcases ml hb with ⟨v,hv,rfl⟩|⟨v,rfl⟩
    · exact hp _ hu _ hv
    · exact fun h => disjoint_left.mp hd hu h
    · exact fun h => disjoint_left.mp hd hv h
    · exact not_false
  · intro a ha b hb
    rcases mr ha with ⟨u,hu,rfl⟩|⟨u,rfl⟩ <;> rcases mr hb with ⟨v,hv,rfl⟩|⟨v,rfl⟩
    · exact hq _ hu _ hv
    · exact fun h => disjoint_left.mp hd h hu
    · exact fun h => disjoint_left.mp hd h hv
    · exact not_false
  · refine disjoint_left.mpr ?_
    intro a ha hb
    rcases ml ha with ⟨u,hu,rfl⟩|⟨u,rfl⟩ <;> rcases mr hb with ⟨v,hv,h⟩|⟨v,h⟩
    · exact disjoint_left.mp hd hu (he h ▸ hv)
    · contradiction
    · contradiction
    · simp [l,q] at h
  · unfold L
    rw [card_union_of_disjoint eL,card_image_of_injective _ he,
      card_image_of_injective _ hq',card_univ,Fintype.card_fin]
  · unfold R
    rw [card_union_of_disjoint eR,card_image_of_injective _ he,
      card_image_of_injective _ hl,card_univ,Fintype.card_fin]

theorem recenter_split (hr : 3 ≤ r) (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber)
    (P Q : Finset V) (hp : Stable G P) (hq : Stable G Q) (hd : Disjoint P Q)
    (hs : height (r-2)+P.card+Q.card=Fintype.card V) (hn : Fintype.card V ≤ n) :
    ∃ m, m = height (r-2) ∧ ∃ R : Row m, R.valid r ∧ R.width ≤ n ∧
      G.edgeSet.ncard + peak P.card Q.card 1 (n-Fintype.card V) ≤ R.value n := by
  classical
  obtain ⟨x,y,hxy,hpk⟩ := peak_attained P.card Q.card 1 (n-Fintype.card V) le_rfl
  let l := fun _ : Fin x => P
  let q := fun _ : Fin y => Q
  let H := completed G l q
  have htH : H.CliqueFree 3 := completed_free ht (fun _ => hp) (fun _ => hq)
  let f : G →g H := ⟨Sum.inl,fun {_ _} he => he⟩
  have hcH := hc.trans (chromaticNumber_mono_of_hom f)
  have he : H.edgeSet.ncard = G.edgeSet.ncard + peak P.card Q.card 1 (n-Fintype.card V) := by
    unfold H
    rw [count_completed,total,← hpk]
    simp [q,l,flag,hd]
    ring
  have hh : Fintype.card (V ⊕ Fin x ⊕ Fin y) = n := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨L,R,hL,hR,hlr,hl',hr'⟩ := extend_split G P Q hp hq hd x y
  rw [← he]
  exact smallest_core hr hh H htH hcH L R hL hR hlr (by omega)

end Erdos1011
