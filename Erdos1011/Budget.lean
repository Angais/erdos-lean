import Erdos1011.Short

/-!
# A quadratic bound for the number of changes

The shift is either h or d=h+1. In the latter case the monotone excess
has a bounded integer range. The number of strict increases can be small
even when the last one happens very late.
-/

namespace Erdos1011
open Finset SimpleGraph

variable {r n s : ℕ} {D : Entry}

theorem Leads.correction_upper (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D) :
    D.correction ≤ (D.shift : ℤ)^2 := by
  classical
  have hp := catalog_profile (by omega) hd.mem
  obtain ⟨V,I,G,P,Q,ht,hc,hP,hQ,hdj,hsize,he⟩ := hp
  have hmax (L R : Finset V) (hl : Stable G L) (hq : Stable G R) (h : Disjoint L R) :
      L.card+R.card ≤ P.card+Q.card := by
    have hu : L.card + R.card ≤ Fintype.card V := by
      rw [← card_union_of_disjoint h]
      exact card_le_univ _
    have hprof : Profile r (Fintype.card V - (L.card+R.card))
        ((G.edgeSet.ncard : ℤ) - ↑(L.card * R.card)) :=
      ⟨V,I,G,L,R,ht,hc,hl,hq,h,by omega,rfl⟩
    have := (hd.optimal hr hprof).1
    omega
  let S := (univ : Finset V) \ (P ∪ Q)
  have hsp : Disjoint S P := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_left _ h')
  have hsq : Disjoint S Q := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_right _ h')
  have hcov : S ∪ P ∪ Q = univ := by rw [union_assoc]; exact sdiff_union_of_subset (subset_univ _)
  have hs : S.card = D.shift := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hdj,card_univ]
    omega
  have hx := CoreBound.expands_of_maximal G S P Q hsp hsq hdj hP (by
    intro L hL h
    have := hmax L Q hL hQ h
    omega)
  have hy := CoreBound.expands_of_maximal G S Q P hsq hsp hdj.symm hQ (by
    intro R hR h
    have := hmax P R hP hR h.symm
    omega)
  have hb := CoreBound.split_upper G ht S P Q hsp hsq hdj hcov hP hQ hx hy
  rw [hs] at hb
  rw [← Nat.cast_pow]
  omega

/-- A lower bound for the excess using the double Mycielski example. -/
def allowance (r : ℕ) := 2*(d r-1)*(d r-2)

theorem excess_lower (hr : 3 ≤ r) (hn : phase r ≤ n) :
    -(allowance r : ℤ) ≤ excess r n := by
  have hD := two_le_d hr
  have h0 := phase_large hr hn
  obtain ⟨W,ht,hc⟩ := height_spec (r-2)
  obtain ⟨G,htG,hcG,he⟩ := CoreBound.exact_double_comparison hr W ht hc
    (show 5*height (r-2)+3 ≤ n by unfold d at h0; omega)
  change n^2+24*d r ≤ 17+4*G.edgeSet.ncard+2*d r*n+7*d r^2 at he
  have h := threshold_lower htG hcG (Fintype.card_fin n)
  have h1 : (n-d r)^2 + 2*d r*n = n^2+d r^2 := by
    have := Nat.sub_add_cancel (by omega : d r ≤ n)
    nlinarith
  have h2 : 4*allowance r + 24*d r = 8*d r^2 + 16 := by
    have h3 := Nat.sub_add_cancel (show 1 ≤ d r by omega)
    have h4 := Nat.sub_add_cancel hD
    unfold allowance
    rw [show d r-1 = d r-2+1 by omega]
    nlinarith
  unfold excess T
  omega

theorem Leads.excess_upper (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hs : D.shift = d r) (hn : phase r ≤ n) : excess r n ≤ (d r : ℤ)^2 := by
  let j := n + tailBound (catalog r (cutoff r)) D r
  have hm := excess_mono hr hn (by unfold j; omega : n ≤ j)
  have ht := answer_after hr hd (show tailBound (catalog r (cutoff r)) D r ≤ j by
    unfold j; omega)
  have hu := hd.correction_upper hr
  rw [Entry.finalValue,hs] at ht
  rw [hs] at hu
  unfold excess at *
  omega

end Erdos1011
