import Erdos1011.Plain

namespace Erdos1011
open Finset SimpleGraph

variable {r n : ℕ} {E : Entry}

/-- A dominated row can have the smaller shift while coming from the
larger core. Relabel the base and apply the reduction a second time. -/
theorem short_dominated (hr : 3 ≤ r) (he : E ∈ catalog r (d r)) (n : ℕ) :
    E.eval r n ≤ query (plain r) r n := by
  obtain ⟨hm,hs⟩ := short_orders hr he
  obtain ⟨hub,hsm,_⟩ := catalog_bounds he
  obtain ⟨m,_,x,hx,rfl⟩ := catalog_mem.mp he
  let R := Code.row x
  have ha : (Code.toEntry x).a = R.P.card := by
    rw [Row.first_size]
    simp only [Code.toEntry,R,Code.row,gainL,Code.indicator_eq]
  have hb : (Code.toEntry x).b = R.Q.card := by
    rw [Row.second_size]
    simp only [Code.toEntry,R,Code.row,gainR,Code.indicator_eq]
  have hw : (Code.toEntry x).width = R.width := rfl
  change m = height (r-2) ∨ m = d r at hm
  change (Code.toEntry x).shift ≤ m at hsm
  have hd := two_le_d hr
  have hpos : 0 < height (r-2) := by unfold d at hd; omega
  rw [Code.eval_eq]
  split
  case isFalse => exact Nat.zero_le _
  rename_i h
  obtain ⟨hrel,hwidth⟩ := h
  change R.width ≤ n at hwidth
  change R.value n + 1 ≤ _
  by_cases heq : (Code.toEntry x).shift = m
  · have hb' : R.width - (R.P.card+R.Q.card) = m := by
      rwa [Entry.shift,hw,ha,hb] at heq
    rw [← R.clear_value hx hb' (by omega)]
    exact R.clear_le_query hx hm hrel hwidth
  · have hsmall : height (r-2) + R.P.card + R.Q.card = R.width := by
      rw [Entry.shift,hw,ha,hb] at hsm heq hs
      rw [ha,hb,hw] at hub
      unfold d at hm hs
      omega
    obtain ⟨hp,hq,hdj⟩ := R.split hx
    have hc := R.base_color (by omega : 0 < r) hx
    have ht : R.base.CliqueFree 3 := by
      obtain ⟨ht,_,_,_,_,_,_,hl,hq,_⟩ := hx
      exact completed_free ht (fun i => hl _ i.property) (fun j => hq _ j.property)
    have hcard : Fintype.card R.Domain = R.width := by
      simp [Row.Domain,Row.width,add_assoc]
    obtain ⟨l,hmin,F,hF,hw',hval⟩ := recenter_split hr R.base ht hc R.P R.Q hp hq hdj
      (hsmall.trans hcard.symm) (hcard.le.trans hwidth)
    rw [R.base_edges,R.first_size,R.second_size,hcard] at hval
    change R.value n ≤ F.value n at hval
    have hl : l ≤ m := by unfold d at hm; omega
    have hf := F.balanced_smallest hr hF hmin
    have hv := F.clear_le_query hF (.inl hmin) ((Nat.mul_le_mul_left r hl).trans hrel) hw'
    rw [F.clear_value hF hf (by omega)] at hv
    exact (Nat.add_le_add_right hval 1).trans hv

theorem plain_eq_short (hr : 3 ≤ r) (n : ℕ) :
    query (plain r) r n = query (catalog r (d r)) r n := by
  exact le_antisymm (Finset.sup_mono (plain_sub r))
    (Finset.sup_le_iff.mpr fun _ h => short_dominated hr h n)

/-- At and beyond the stated polynomial cutoff, generate only minimal
transversals of cores on h and h+1 points, with empty padding labels. -/
theorem two_sizes (hr : 3 ≤ r) (hn : phase r ≤ n) :
    IsLeast (thresholds r n) (query (plain r) r n) := by
  rw [plain_eq_short hr,query_eq (by omega)]
  exact threshold_short hr hn

theorem answer_two_sizes (hr : 3 ≤ r) (hn : phase r ≤ n) :
    erdos_1011.answer r n = query (plain r) r n :=
  (erdos_1011 r n).unique (two_sizes hr hn)

end Erdos1011
