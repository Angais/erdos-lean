import Erdos1011.Budget

/-!
# Compressed evaluation in the upper-shift case

The record at the polynomial cutoff plus the strict increases of the
excess suffice for every later order. The cardinality bound is independent
of both the stabilization order and the number of minimal transversals.
-/

namespace Erdos1011
open Finset

variable {r i j n : ℕ} {D : Entry}

def level (r n : ℕ) := (excess r n + allowance r).toNat

def jumps (r : ℕ) (D : Entry) : Finset ℕ :=
  (range (tailBound (catalog r (cutoff r)) D r)).filter fun i =>
    phase r ≤ i ∧ excess r i < excess r (i+1)

def schedule (r : ℕ) (D : Entry) : Finset (ℕ × ℕ) :=
  insert (phase r, level r (phase r)) ((jumps r D).image fun i => (i+1,level r (i+1)))

def readSchedule (L : Finset (ℕ × ℕ)) (n : ℕ) :=
  L.sup fun v => if v.1 ≤ n then v.2 else 0

def budget (r : ℕ) := (d r)^2 + allowance r

theorem mem_jumps (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hs : D.shift = d r) :
    i ∈ jumps r D ↔ phase r ≤ i ∧ excess r i < excess r (i+1) := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
    by_contra! hle
    have e₁ := answer_after hr hd hle
    have e₂ := answer_after hr hd
      (show tailBound (catalog r (cutoff r)) D r ≤ i+1 by omega)
    rw [Entry.finalValue,hs] at e₁ e₂
    unfold excess at h
    omega

theorem jumps_bound (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hs : D.shift = d r) : (jumps r D).card ≤ budget r := by
  have ord (x y : ℕ) (hx : x ∈ jumps r D) (hxy : x < y) : level r x < level r y := by
    obtain ⟨ha,hb⟩ := (mem_jumps hr hd hs).mp hx
    have h := excess_mono hr (show phase r ≤ x+1 by omega) (show x+1 ≤ y by omega)
    have h0 := excess_lower hr ha
    unfold level
    omega
  suffices (jumps r D).card ≤ (range (budget r)).card by simpa using this
  apply card_le_card_of_injOn (level r)
  · intro i hi
    obtain ⟨ha,hb⟩ := (mem_jumps hr hd hs).mp hi
    have hu := hd.excess_upper hr hs (show phase r ≤ i+1 by omega)
    have hl := excess_lower hr ha
    rw [← Nat.cast_pow] at hu
    apply mem_range.mpr
    unfold level budget
    omega
  · intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((ord i j hi h).ne he)
    · exact h
    · exact False.elim ((ord j i hj h).ne he.symm)

theorem schedule_card (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hs : D.shift = d r) : (schedule r D).card ≤ budget r + 1 := by
  unfold schedule
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans (jumps_bound hr hd hs)) _

theorem level_at (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hs : D.shift = d r) (hn : phase r ≤ n) :
    readSchedule (schedule r D) n = level r n := by
  have active (k : ℕ) (hk : phase r ≤ k) :
      ∃ i ≤ k, (i,level r k) ∈ schedule r D := by
    induction k,hk using Nat.le_induction with
    | base => exact ⟨_,le_rfl,mem_insert_self _ _⟩
    | succ k hk ih =>
      by_cases h : excess r k < excess r (k+1)
      · have hm := (mem_jumps hr hd hs).mpr ⟨hk,h⟩
        exact ⟨k+1,le_rfl,mem_insert_of_mem (mem_image.mpr ⟨k,hm,rfl⟩)⟩
      · have he := (excess_step hr hk).antisymm (not_lt.mp h)
        obtain ⟨i,hi,hu⟩ := ih
        refine ⟨i,by omega,?_⟩
        rw [show level r (k+1) = level r k by unfold level; rw [he]]
        exact hu
  have hm (i) (hi : phase r ≤ i) :
      (if i ≤ n then level r i else 0) ≤ level r n := by
    split
    · rename_i h
      have := excess_mono hr hi h
      unfold level
      omega
    · exact Nat.zero_le _
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact hm _ le_rfl
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact hm _ ((mem_jumps hr hd hs).mp hi).1.step
  · obtain ⟨i,hi,hu⟩ := active n hn
    have := Finset.le_sup (f := fun v : ℕ × ℕ => if v.1 ≤ n then v.2 else 0) hu
    simpa [hi,readSchedule] using this

theorem compressed_formula (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hs : D.shift = d r) (hn : phase r ≤ n) :
    erdos_1011.answer r n =
      T (n - d r) + 1 + readSchedule (schedule r D) n - allowance r := by
  rw [level_at hr hd hs hn]
  have h := excess_lower hr hn
  unfold level excess at *
  omega

end Erdos1011
