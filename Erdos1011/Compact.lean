import Erdos1011.Screen

/-!
# The two-array formula with size limits before enumeration

The initial orders use the relative or linear bounds. For all remaining
orders, build one screened table once, then use it to obtain a leading
row and invert every required level. Only the resulting integers are
needed to answer subsequent queries.
-/

namespace Erdos1011
open Finset
variable {r n : ℕ} {v : ℤ}

def firstIn (L : Finset Entry) (r : ℕ) (v : ℤ) : ℕ :=
  let Z := (L.filter (fun E => E.reaches r v)).image fun E => E.first r v
  if h : Z.Nonempty then Z.min' h else 0

theorem pruned_winner (hr : 3 ≤ r) (hn : phase r ≤ n) :
    ∃ E ∈ pruned r, E.active r n ∧ erdos_1011.answer r n = E.eval r n := by
  have hp := answer_pos_phase hr hn
  rw [← pruned_eq hr hn] at hp ⊢
  have h : (pruned r).Nonempty := ⟨_,(canonical_leads hr).survives hr⟩
  obtain ⟨E,hE,he⟩ := exists_mem_eq_sup _ h (fun E => E.eval r n)
  refine ⟨E,hE,?_,he⟩
  by_contra ha
  change ¬(r*E.m ≤ (r-2)*n ∧ E.width ≤ n) at ha
  have hq : query (pruned r) r n = E.eval r n := he
  rw [hq,Entry.eval,ite_eq_right ha] at hp
  omega

theorem firstIn_correct (hr : 3 ≤ r) (v : ℤ) : firstIn (screened r) r v = start r v := by
  rw [screened_eq hr]
  let Z := ((pruned r).filter (fun E => E.reaches r v)).image fun E => E.first r v
  have hs : Z ⊆ candidates r v := by
    intro i hi
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hi
    obtain ⟨he,hv⟩ := mem_filter.mp hE
    exact mem_image.mpr ⟨E,mem_filter.mpr ⟨(mem_pruned.mp he).1,hv⟩,rfl⟩
  change (if h : Z.Nonempty then Z.min' h else 0) = _
  rw [start]
  by_cases hc : (candidates r v).Nonempty
  · let a := (candidates r v).min' hc
    have ha : a ∈ candidates r v := min'_mem _ hc
    obtain ⟨hn,hv⟩ := (candidate_iff hr).mp ⟨a,ha,le_rfl⟩
    obtain ⟨E,he,hact,hh⟩ := pruned_winner hr hn
    rw [excess,hh] at hv
    obtain ⟨hm,hk⟩ := (Entry.first_iff hr (mem_pruned.mp he).1).mpr ⟨hn,hact,hv⟩
    have hi : E.first r v ∈ Z := mem_image.mpr ⟨E,mem_filter.mpr ⟨he,hm⟩,rfl⟩
    have hz : Z.Nonempty := ⟨_,hi⟩
    rw [dite_eq_left hz,dite_eq_left hc]
    exact le_antisymm ((Finset.min'_le _ _ hi).trans hk)
      (Finset.min'_le _ _ (hs (min'_mem _ hz)))
  · have hz : ¬ Z.Nonempty := fun h => hc (h.mono hs)
    rw [dite_eq_right hz,dite_eq_right hc]

def timesIn (L : Finset Entry) (r b : ℕ) : Array ℕ :=
  ((List.range (b+allowance r+1)).map fun i : ℕ =>
    firstIn L r ((i : ℤ) - allowance r)).toArray

theorem timesIn_correct (hr : 3 ≤ r) (b : ℕ) :
    timesIn (screened r) r b = levelsTo r b := by
  simp only [timesIn,levelsTo,firstIn_correct hr]

def compact (r : ℕ) : Description :=
  if r ≤ 3 then ⟨r,0,0,decode 0,#[],#[]⟩
  else
    let L := screened r
    let D := chooseBest L
    let pre := ((List.range (phase r)).map (prefixAt r)).toArray
    ⟨r,d r,allowance r,D,pre,timesIn L r (capLevel r D)⟩

theorem compact_eq (r n : ℕ) : (compact r).read n = erdos_1011.answer r n := by
  by_cases hr : r ≤ 3
  · simpa only [compact,describe,ite_eq_left hr] using describe_eq r n
  have hr' : 3 ≤ r := by omega
  have hc : (compact r).colors = r := by simp [compact,hr]
  rw [Description.read,hc]
  by_cases hn : n < r
  · rw [ite_eq_left hn,erdos_1011.answer,ite_eq_left hn]
  rw [ite_eq_right hn,ite_eq_right (show ¬r ≤ 2 by omega),
    ite_eq_right (show ¬r = 3 by omega)]
  have he : (compact r).prefixValues.size = phase r := by simp [compact,hr]
  split
  next h => simp [compact,hr,prefixAt_eq hr']
  next h =>
    have h' := one_row_formula hr' (by omega : phase r ≤ n) (screened_leads hr')
    simpa only [compact,ite_eq_right hr,timesIn_correct hr'] using h'.symm

/-- An exact value for every input, with caps on both families at both orders. -/
theorem compact_threshold (r n : ℕ) :
    IsLeast (thresholds r n) ((compact r).read n) := by
  rw [compact_eq]
  exact erdos_1011 r n

theorem compact_time_count (hr : 4 ≤ r) :
    (compact r).times.size ≤ allowance r + (d r)^2 + 1 +
      (if (compact r).row.m = d r then 0 else
        min (2^height (r-2)) (CoreBound.signatures (height (r-2)) (r-1))) := by
  have hr' : 3 ≤ r := by omega
  have hd := screened_leads hr'
  have hu := capLevel_signatures hr' hd
  have hv := capLevel_upper hr' hd
  simp only [compact,ite_eq_right (show ¬r ≤ 3 by omega),timesIn_correct hr',levelsTo_size]
  by_cases hm : (chooseBest (screened r)).m = d r <;>
    simp only [hm,ite_true,ite_false] at hu hv ⊢ <;> omega

theorem compact_time_bits (hr : 4 ≤ r) (i : ℕ) (hi : i < (compact r).times.size) :
    (compact r).times[i]! < 2^(2*d r + 4) := by
  have hr' : 3 ≤ r := by omega
  simp only [compact,ite_eq_right (show ¬r ≤ 3 by omega),timesIn_correct hr'] at hi ⊢
  exact level_bits hr' (screened_leads hr') hi

end Erdos1011
