import Erdos1011.Vital

/-!
# A bound on the correction plus the larger side

The private neighbor count trades the number of indispensable labels
against the cost in missing edges. It also bounds the length of the
list of first orders in the case of the smaller shift.
-/

namespace Erdos1011
open Finset SimpleGraph CoreBound
variable {r n : ℕ} {D E : Entry}

def budgetAt (s r : ℕ) := s^2 + s + signatures s (r-1)

theorem side_cost {V : Type} [Fintype V] (G : SimpleGraph V) (P Q : Finset V)
    (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber)
    (hP : Erdos1011.Stable G P) (hQ : Erdos1011.Stable G Q) (hdj : Disjoint P Q)
    (hr : 3 ≤ r) (ep : Essential G P (r-1)) (eq : Essential G Q (r-1))
    (hmax : ∀ L R : Finset V, Erdos1011.Stable G L → Erdos1011.Stable G R →
      Disjoint L R → P.card ≤ L.card → Q.card ≤ R.card → L.card+R.card ≤ P.card+Q.card)
    (hsize : n + P.card + Q.card = Fintype.card V) :
    G.edgeSet.ncard + max P.card Q.card ≤ P.card*Q.card + budgetAt n r := by
  classical
  let S := (univ : Finset V) \ (P ∪ Q)
  have hsp : Disjoint S P := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_left _ h')
  have hsq : Disjoint S Q := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_right _ h')
  have hcov : S ∪ P ∪ Q = univ := by rw [union_assoc]; exact sdiff_union_of_subset (subset_univ _)
  have hs : S.card = n := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hdj,card_univ]
    omega
  have hx := CoreBound.expands_of_maximal G S P Q hsp hsq hdj hP (by
    intro L hL h
    by_cases bigger : P.card ≤ L.card
    · have := hmax L Q hL hQ h bigger le_rfl
      omega
    · omega)
  have hy := CoreBound.expands_of_maximal G S Q P hsq hsp hdj.symm hQ (by
    intro R hR h
    by_cases bigger : Q.card ≤ R.card
    · have := hmax P R hP hR h.symm le_rfl bigger
      omega
    · omega)
  have hn := (color_threshold (show 0 < r by omega)).mp hc
  have hp := essential_bound ht hn ep hsp hsq hdj hcov hP hQ hx hy
  have hu : S ∪ Q ∪ P = univ := by rw [union_right_comm]; exact hcov
  have hq := essential_bound ht hn eq hsq hsp hdj.symm hu hQ hP hy hx
  rw [hs] at hp hq
  rw [Nat.mul_comm Q.card P.card] at hq
  unfold budgetAt
  omega

theorem plain_cost_at_minimum (hr : 3 ≤ r) (he : E ∈ plain r)
    (hmin : ∀ s c, Profile r s c → E.m ≤ s) :
    E.correction + (max E.a E.b : ℕ) ≤ (budgetAt E.m r : ℤ) := by
  classical
  have hw := plain_width he
  obtain ⟨m,_,x,hx,rfl⟩ := mem_plain.mp he
  let R := Code.row (Seed.code x)
  have ha : (Code.toEntry (Seed.code x)).a = R.P.card := by
    rw [Row.first_size]
    simp only [Code.toEntry,R,Code.row,gainL,Code.indicator_eq]
  have hb : (Code.toEntry (Seed.code x)).b = R.Q.card := by
    rw [Row.second_size]
    simp only [Code.toEntry,R,Code.row,gainR,Code.indicator_eq]
  have he : (Code.toEntry (Seed.code x)).base = R.base.edgeSet.ncard := by
    rw [Row.base_edges]
    simp only [Code.toEntry,R,Code.row,baseCount,Code.indicator_eq,Code.edges_eq]
  have hn : Fintype.card R.Domain = (Code.toEntry (Seed.code x)).width := by
    change Fintype.card (Fin m ⊕ ↥R.left ⊕ ↥R.right) = m + R.left.card + R.right.card
    simp [add_assoc]
  obtain ⟨hp,hq,hdj⟩ := R.split hx
  obtain ⟨eq,ep⟩ := R.essential_families hr hx rfl rfl
  have ht : R.base.CliqueFree 3 := by
    obtain ⟨ht,_,_,_,_,_,_,hl,hq,_⟩ := hx
    exact completed_free ht (fun i => hl _ i.property) (fun j => hq _ j.property)
  have hc := R.base_color (by omega : 0 < r) hx
  rw [ha,hb] at hw
  have hmax (L M : Finset R.Domain) (hl : Erdos1011.Stable R.base L)
      (hm : Erdos1011.Stable R.base M) (h : Disjoint L M) :
      L.card+M.card ≤ R.P.card+R.Q.card := by
    have hu : L.card + M.card ≤ Fintype.card R.Domain := by
      rw [← card_union_of_disjoint h]
      exact card_le_univ _
    have hprof : Profile r (Fintype.card R.Domain - (L.card+M.card))
        ((R.base.edgeSet.ncard : ℤ) - ↑(L.card * M.card)) :=
      ⟨R.Domain,inferInstance,R.base,L,M,ht,hc,hl,hm,h,by omega,rfl⟩
    have := hmin _ _ hprof
    omega
  have hub := side_cost R.base R.P R.Q ht hc hp hq hdj hr ep eq (fun _ _ hl hq hd _ _ => hmax _ _ hl hq hd) (hw.symm.trans hn.symm)
  rw [Entry.correction,he,ha,hb]
  omega

theorem Leads.side_cost (hr : 3 ≤ r) (hd : Leads (plain r) D) :
    D.correction + (max D.a D.b : ℕ) ≤ (budgetAt D.m r : ℤ) := by
  apply plain_cost_at_minimum hr hd.mem
  intro s c h
  rw [← plain_shift hd.mem]
  exact ((hd.plain_full hr).optimal hr h).1

theorem capLevel_signatures (hr : 3 ≤ r) (hd : Leads (plain r) D) :
    capLevel r D ≤ (d r)^2 + (if D.m = d r then 0 else
        signatures (height (r-2)) (r-1)) := by
  unfold capLevel
  split
  · omega
  rename_i h
  have hm := (short_orders hr (plain_sub r hd.mem)).1.resolve_right h
  have ht := hd.side_cost hr
  rw [budgetAt,hm] at ht
  have hw : (d r)^2 = (height (r-2))^2 + 2 * height (r-2) + 1 := by unfold d; ring
  omega

theorem time_count (hr : 4 ≤ r) :
    (describe r).times.size ≤ allowance r + (d r)^2 + 1 +
      (if (describe r).row.m = d r then 0 else
        min (2^height (r-2)) (signatures (height (r-2)) (r-1))) := by
  have hr' : 3 ≤ r := by omega
  have hd := canonical_leads hr'
  have hu := capLevel_signatures hr' hd
  have hv := capLevel_upper hr' hd
  simp only [describe,ite_eq_right (show ¬r ≤ 3 by omega),levelsTo_size]
  by_cases hm : (chooseBest (plain r)).m = d r <;>
    simp only [hm, ite_true, ite_false] at hu hv ⊢ <;> omega

end Erdos1011
