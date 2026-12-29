import Erdos1011.Main

/-!
# Unrestricted meaning of the eventual coefficients

A split consists of two disjoint independent sets P,Q in any admissible
graph. Its deficit is the number of remaining vertices. Its signed
correction is the number of edges less the product of the side sizes.
The minimum deficit and the greatest correction at this deficit can be
read from the leading row, without any restriction on the order of the
graphs in the definition of the two extrema.
-/

namespace Erdos1011

open Finset SimpleGraph Sum

def Profile (r s : ℕ) (c : ℤ) : Prop :=
  ∃ (V : Type) (I : Fintype V) (G : SimpleGraph V) (P Q : Finset V),
    G.CliqueFree 3 ∧ ↑r ≤ G.chromaticNumber ∧ Stable G P ∧ Stable G Q ∧
    Disjoint P Q ∧ s + P.card + Q.card = @Fintype.card V I ∧
    c = (G.edgeSet.ncard : ℤ) - ↑(P.card * Q.card)

variable {r s n : ℕ} {c : ℤ} {D E : Entry}

theorem threshold_lower {V : Type} [Fintype V] {G : SimpleGraph V}
    (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber) (hn : Fintype.card V = n) :
    G.edgeSet.ncard + 1 ≤ erdos_1011.answer r n := by
  obtain ⟨H,htH,hcH,he⟩ := realise_on_fin G ht hc le_rfl hn
  by_contra! h
  exact (erdos_1011 r n).1 H ((Nat.le_of_lt_succ h).trans he) hcH htH

theorem Profile.lower (p : Profile r s c) :
    ∃ b, ∀ n ≥ b, (T (n-s) : ℤ) + c + 1 ≤ erdos_1011.answer r n := by
  classical
  obtain ⟨V,I,G,P,Q,ht,hc,hP,hQ,hd,hsize,rfl⟩ := p
  let w := Fintype.card V
  change s + P.card + Q.card = w at hsize
  refine ⟨2*w,?_⟩
  intro n hn
  obtain ⟨x,y,hxy,hpk⟩ := peak_attained P.card Q.card 1 (n-w) le_rfl
  let l := fun _ : Fin x => P
  let q := fun _ : Fin y => Q
  let H := completed G l q
  have htH : H.CliqueFree 3 := completed_free ht (fun _ => hP) (fun _ => hQ)
  let f : G →g H := ⟨Sum.inl,fun {_ _} he => he⟩
  have hcH := hc.trans (chromaticNumber_mono_of_hom f)
  have he : H.edgeSet.ncard = G.edgeSet.ncard + peak P.card Q.card 1 (n-w) := by
    unfold H
    rw [count_completed, total, ← hpk]
    simp [q,l,flag,hd]
    ring
  have hh : Fintype.card (V ⊕ Fin x ⊕ Fin y) = n := by
    simp only [Fintype.card_sum,Fintype.card_fin,show Fintype.card V = w from rfl]
    omega
  have hlow := threshold_lower htH hcH hh
  have eq := peak_curve P.card Q.card (n-w)
  rw [show max (P.card-Q.card) (Q.card-P.card) - (n-w) = 0 by omega,show T 0=0 by decide,
    show P.card + Q.card + (n-w) = n-s by omega] at eq
  omega

theorem answer_after (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hn : tailBound (catalog r (cutoff r)) D r ≤ n) :
    (erdos_1011.answer r n : ℤ) = D.finalValue n := by
  rw [answer_eq_query hr]
  exact lead_after hr hd hn

theorem Leads.optimal (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (p : Profile r s c) :
    D.shift ≤ s ∧ (s = D.shift → c ≤ D.correction) := by
  obtain ⟨b,hb⟩ := p.lower
  let n := b + tailBound (catalog r (cutoff r)) D r +
    s + D.shift + 2*((D.correction-c).toNat+1)
  have hn : D.shift + s + 2*((D.correction-c).toNat+1) ≤ n := by unfold n; omega
  have h := hb n (by unfold n; omega)
  rw [answer_after hr hd (by unfold n; omega),Entry.finalValue] at h
  constructor
  · by_contra! hlt
    have hu := T_mono (show n-D.shift ≤ n-s-1 by omega)
    have hv := T_add_one (n-s-1)
    rw [show n-s-1+1 = n-s by omega] at hv
    omega
  · intro hs
    rw [hs] at h
    omega

end Erdos1011
