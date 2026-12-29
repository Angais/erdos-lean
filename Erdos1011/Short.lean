import Erdos1011.Phase

/-!
# A uniform two-order formula and a monotone correction

Above the polynomial cutoff one can discard every core except those on
h and h+1 points. No stabilization assumption is needed. The excess over
the quadratic with the larger shift is then nondecreasing.
-/

namespace Erdos1011
open SimpleGraph Finset
variable {r n j : ℕ} {D E : Entry}

theorem threshold_short (hr : 3 ≤ r) (hn : phase r ≤ n) :
    IsLeast (thresholds r n) (envelope r n (d r)) := by
  classical
  refine ⟨?_,fun _ h => envelope_le (by omega) h⟩
  intro G hm hc ht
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
  obtain ⟨hchi',hs,_,_⟩ := CoreBound.minimum_phase hr hn H z.free z.chi he
    S P Q hsp hsq z.disj hcov z.left z.right z.lpos z.rpos hfix
  obtain ⟨R,hR,hw,hu⟩ := partition_to_row (by omega : 0 < r) H S P Q z.free z.chi
    hsp hsq z.disj hcov z.lpos z.rpos z.left z.right hchi'
  have hsize : r*S.card ≤ (r-2)*n := by
    have hd := two_le_d hr
    have := phase_large hr hn
    have h : (r - 2) * S.card + 2 * S.card = r * S.card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hi := Nat.mul_le_mul_right (n-S.card) (show 1 ≤ r-2 by omega)
    rw [one_mul, Nat.mul_sub] at hi
    omega
  have hz : R.value n+1 ∈ scores r n (d r) := ⟨_,hs,hsize,R,hR,hw,rfl⟩
  have hh := (le_csSup (scores_bounded (by omega : 0 < r) n (d r)) hz).trans hm
  exact Nat.not_succ_le_self _ (hh.trans ((he G ht hc).trans hu))

theorem query_short (hr : 3 ≤ r) (hn : phase r ≤ n) :
    erdos_1011.answer r n = query (catalog r (d r)) r n := by
  rw [query_eq (by omega)]
  exact (erdos_1011 r n).unique (threshold_short hr hn)

theorem short_orders (hr : 3 ≤ r) (h : E ∈ catalog r (d r)) :
    (E.m = height (r-2) ∨ E.m = d r) ∧ (E.shift = height (r-2) ∨ E.shift = d r) := by
  obtain ⟨_,hs,hm,_⟩ := catalog_bounds h
  have := (catalog_profile (by omega) h).height_le
  unfold d at *
  omega

theorem answer_pos_phase (hr : 3 ≤ r) (hn : phase r ≤ n) :
    0 < erdos_1011.answer r n := by
  obtain ⟨W,ht,hc⟩ := height_spec (r-2)
  have hh := phase_large hr hn
  unfold d at hh
  obtain ⟨G,htG,hcG,_⟩ := CoreBound.double_comparison hr W ht hc
    (show 5*height (r-2)+3 ≤ n by omega)
  exact (answer_pos_iff _ _).mpr ⟨G,htG,hcG⟩

theorem winner_short (hr : 3 ≤ r) (hn : phase r ≤ n) :
    ∃ E ∈ catalog r (d r), E.active r n ∧ erdos_1011.answer r n = E.eval r n := by
  have hp := answer_pos_phase hr hn
  rw [query_short hr hn] at hp ⊢
  have h : (catalog r (d r)).Nonempty := by
    by_contra ht
    rw [query,not_nonempty_iff_eq_empty.mp ht] at hp
    simp at hp
  obtain ⟨E,hE,he⟩ := exists_mem_eq_sup _ h (fun E => E.eval r n)
  refine ⟨E,hE,?_,he⟩
  by_contra ha
  change ¬(r*E.m ≤ (r-2)*n ∧ E.width ≤ n) at ha
  have hq : query (catalog r (d r)) r n = E.eval r n := he
  rw [hq,Entry.eval,ite_eq_right ha] at hp
  omega

def excess (r n : ℕ) : ℤ := (erdos_1011.answer r n : ℤ) - ↑(T (n-d r)) - 1

theorem excess_step (hr : 3 ≤ r) (hn : phase r ≤ n) : excess r n ≤ excess r (n+1) := by
  obtain ⟨E,hE,ha,he⟩ := winner_short hr hn
  obtain ⟨hw,hs,hm,_⟩ := catalog_bounds hE
  have hm' := hs.trans hm
  have h0 := phase_large hr hn
  have hq : E.eval r (n+1) ≤ query (catalog r (d r)) r (n+1) :=
    Finset.le_sup (f := fun E => E.eval r (n+1)) hE
  rw [← query_short hr (show phase r ≤ n+1 by omega), Entry.increment ha hw] at hq
  unfold excess
  rw [he,show n+1-d r = n-d r+1 by omega,T_add_one]
  omega

theorem excess_mono (hr : 3 ≤ r) (hn : phase r ≤ n) (hj : n ≤ j) :
    excess r n ≤ excess r j := by
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (excess_step hr (hn.trans hj))

end Erdos1011
