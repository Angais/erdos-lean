import Erdos1011.Compact

/-!
# An effective last order for the integer data

One explicit horizon bounds every stored first order. From that horizon
on, the leading row alone gives the final quadratic. For the upper
shift use only the private-set count and the double Mycielski bound.
The potentially more expensive rainbow loss occurs only at the lower
shift.
-/

namespace Erdos1011
open Finset
variable {r n : ℕ} {D E : Entry}

def horizon (r s : ℕ) :=
  max (phase r) (s + 2 * (if s = d r then budgetAt s r + allowance r
      else max (lowerPool r) ((d r)^2 + rainbowLoss s (r-2))))

theorem Leads.horizon_spec (hr : 3 ≤ r) (hd : Leads (plain r) D) (hn : horizon r D.m ≤ n) :
    phase r ≤ n ∧ D.bend ≤ n ∧
      (D.m ≠ d r → (capLevel r D : ℤ) ≤ D.correction + ↑((n-D.m)/2)) := by
  obtain ⟨hl,hu⟩ := max_le_iff.mp hn
  refine ⟨hl,?_⟩
  rw [plain_bend hd.mem]
  by_cases hm : D.m = d r
  · rw [ite_eq_left hm] at hu
    have hc := upper_floor hr hd hm
    have hs := hd.side_cost hr
    exact ⟨by omega,fun he => (he hm).elim⟩
  · rw [ite_eq_right hm] at hu
    have he := (short_orders hr (plain_sub r hd.mem)).1.resolve_right hm
    obtain ⟨hc,hs⟩ := lower_record hr hd he
    rw [← he] at hc
    rw [capLevel,ite_eq_right hm]
    exact ⟨by omega,fun _ => by omega⟩

theorem upper_excess (hr : 3 ≤ r) (hd : Leads (plain r) D) (hm : D.m = d r)
    (hn : phase r ≤ n) : excess r n ≤ D.correction := by
  obtain ⟨E,he,ha,hh⟩ := plain_winner hr hn
  have hs := hd.small E he
  have hi := (catalog_bounds (plain_sub r he)).2.2.1
  have hs' : E.shift = D.shift := by
    rw [plain_shift hd.mem,hm] at hs ⊢
    rw [plain_shift he] at hs ⊢
    omega
  have hv := Entry.eval_le_final ha (catalog_bounds (plain_sub r he)).1
  have hu := hd.best E he hs'
  rw [Entry.finalValue,hs',plain_shift hd.mem,hm] at hv
  rw [excess,hh]
  omega

theorem final_by_horizon (hr : 3 ≤ r) (hd : Leads (plain r) D) (hn : horizon r D.m ≤ n) :
    (erdos_1011.answer r n : ℤ) = D.finalValue n := by
  obtain ⟨hl,hz,hu⟩ := hd.horizon_spec hr hn
  have hs := plain_shift hd.mem
  have hw : D.width ≤ D.bend := Nat.le_add_right _ _
  have ha := (plain_active hr hl hd.mem).mpr (hw.trans hz)
  have he := Entry.curve ha (catalog_bounds (plain_sub r hd.mem)).1
  rw [Nat.sub_eq_zero_of_le hz,show T 0=0 by decide] at he
  have hle : D.eval r n ≤ erdos_1011.answer r n := by
    rw [answer_two_sizes hr hl]
    exact Finset.le_sup (f := fun E => E.eval r n) hd.mem
  rw [Entry.finalValue]
  by_cases hm : D.m = d r
  · have hh := upper_excess hr hd hm hl
    unfold excess at hh
    rw [hs,hm] at he ⊢
    omega
  have hd' := cap_ge r D
  have hcap := hu hm
  have hd1 := (short_orders hr (plain_sub r hd.mem)).1.resolve_right hm
  have hlarge := phase_large hr hl
  have hdiff : n-D.shift = n-d r+1 := by unfold d at *; omega
  have ht := T_add_one (n-d r)
  have hupper : excess r n ≤ D.correction + ↑((n-D.shift)/2) := by
    rcases excess_cases hr hl (hd.plain_full hr) with h | h
    · rw [← Nat.cast_pow] at h
      rw [hs]
      omega
    · exact h.2
  rw [← hdiff] at ht
  unfold excess at hupper
  omega

theorem start_by_horizon (hr : 3 ≤ r) (hd : Leads (plain r) D) (v : ℤ)
    (hv : v ≤ (capLevel r D : ℤ)) : start r v ≤ horizon r D.m := by
  let j := horizon r D.m
  by_cases hp : 0 < start r v
  · obtain ⟨hl,_,hu⟩ := hd.horizon_spec hr (le_refl j)
    have he := final_by_horizon hr hd (le_refl j)
    rw [Entry.finalValue,plain_shift hd.mem] at he
    refine ((start_iff (n := j) (v := v) hr).mpr ⟨hl,?_⟩).2
    by_cases hm : D.m = d r
    · obtain ⟨hi,hv'⟩ := (start_iff hr).mp ⟨hp,le_rfl⟩
      have hh := (hv'.trans (upper_excess hr hd hm hi))
      rw [hm] at he
      unfold excess
      omega
    have hd1 := (short_orders hr (plain_sub r hd.mem)).1.resolve_right hm
    have hlarge := phase_large hr hl
    have hdiff : j-D.m = j-d r+1 := by unfold d at *; omega
    have ht := T_add_one (j-d r)
    rw [← hdiff] at ht
    have hv' := hv.trans (hu hm)
    unfold excess
    omega
  · omega

theorem compact_time_limit (hr : 4 ≤ r) (i : ℕ) (hi : i < (compact r).times.size) :
    (compact r).times[i]! ≤ horizon r (compact r).row.m := by
  have hr' : 3 ≤ r := by omega
  simp only [compact,ite_eq_right (show ¬r ≤ 3 by omega),timesIn_correct hr'] at hi ⊢
  rw [levelsTo_size] at hi
  rw [levelsTo_eq (by omega)]
  exact start_by_horizon hr' (screened_leads hr') _ (by omega)

theorem compact_final (hr : 4 ≤ r) (hn : horizon r (compact r).row.m ≤ n) :
    ((compact r).read n : ℤ) = (compact r).row.finalValue n := by
  rw [compact_eq]
  simp only [compact,ite_eq_right (show ¬r ≤ 3 by omega)] at hn ⊢
  exact final_by_horizon (by omega) (screened_leads (by omega)) hn

end Erdos1011
