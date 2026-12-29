import Erdos1011.Attainment

/-!
# The two possible shifts

The interval is due to Cinna Davis and OpenAI Codex. Here we read it
directly from the leading numerical row by comparing its large-order
value with a double Mycielski construction.
-/

namespace Erdos1011

open Finset SimpleGraph

variable {r s : ℕ} {c : ℤ} {D : Entry}

theorem Profile.height_le (hp : Profile r s c) : height (r-2) ≤ s := by
  classical
  obtain ⟨V,I,G,P,Q,ht,hc,hP,hQ,hd,hsize,_⟩ := hp
  let S := (univ : Finset V) \ (P ∪ Q)
  have he : S ∪ P ∪ Q = univ := by rw [union_assoc]; exact sdiff_union_of_subset (subset_univ _)
  have hs : Fintype.card ↥(↑S : Set V) = s := by
    rw [show Fintype.card ↥(↑S : Set V) = S.card from Fintype.card_coe S]
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hd,card_univ]
    omega
  have htF : (G.induce (↑S : Set V)).CliqueFree 3 := ht.comap (Embedding.induce _).isContained
  obtain ⟨W,htW,hcW,_⟩ :=
    realise_on_fin _ htF (core_chi_lower G hc S P Q he hP hQ) le_rfl hs
  exact height_min ⟨W,htW,hcW⟩

private theorem compare_shift {d g n e z : ℕ} (h : g ≤ n)
    (he : n^2 ≤ 4*e + 2*d*n + 7*d^2) (hu : e ≤ T (n-g) + z)
    (hn : 7*d^2 + 4*z + g^2 < 2*n) : g ≤ d := by
  by_contra! hlt
  have h0 : 4*T (n-g) ≤ (n-g)^2 := by unfold T; omega
  have hg := Nat.mul_le_mul_right n (show d+1 ≤ g by omega)
  have heq : n^2 + g^2 = (n-g)^2 + 2*g*n := by
    have := Nat.sub_add_cancel h
    nlinarith
  linarith

theorem Leads.interval (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D) :
    height (r-2) ≤ D.shift ∧ D.shift ≤ height (r-2)+1 := by
  refine ⟨(catalog_profile (by omega) hd.mem).height_le,?_⟩
  let h := height (r-2)
  let d := h + 1
  let z := D.correction.toNat
  let n := tailBound (catalog r (cutoff r)) D r + D.shift + 5*h + 3 +
    7*d^2 + 4*z + D.shift^2
  obtain ⟨W,ht,hc⟩ := height_spec (r-2)
  obtain ⟨G,htG,hcG,heG⟩ := CoreBound.double_comparison hr W ht hc
    (show 5*h+3 ≤ n by unfold n; omega)
  have hu := threshold_lower htG hcG (Fintype.card_fin n)
  have ht' := answer_after hr hd
    (show tailBound (catalog r (cutoff r)) D r ≤ n by unfold n; omega)
  unfold Entry.finalValue at ht'
  have hu' : G.edgeSet.ncard ≤ T (n-D.shift) + z := by unfold z; omega
  exact compare_shift (by unfold n; omega : D.shift ≤ n) heG hu' (by unfold n d h; omega)

end Erdos1011
