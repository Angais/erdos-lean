import Erdos1011.Crossing

/-!
# An effective last quadratic and an exact test of the onset

Choose a row of least shift and, among those, of greatest correction.
Only that row has to be active and balanced in the bound below. A
competitor of greater shift loses at least one full Turán increment.
The least permanent starting order is a bounded maximum of exceptions.
-/

namespace Erdos1011

open Finset SimpleGraph

structure Leads (L : Finset Entry) (D : Entry) : Prop where
  mem : D ∈ L
  small : ∀ E ∈ L, D.shift ≤ E.shift
  best : ∀ E ∈ L, E.shift = D.shift → E.correction ≤ D.correction

variable {L : Finset Entry} {D E : Entry} {r n limit : ℕ}

theorem leader_exists (hl : L.Nonempty) : ∃ D, Leads L D := by
  obtain ⟨A,ha,hmin⟩ := exists_min_image L Entry.shift hl
  let L' := L.filter (fun E => E.shift = A.shift)
  have he : A ∈ L' := mem_filter.mpr ⟨ha,rfl⟩
  obtain ⟨D,hd,hmax⟩ := exists_max_image L' Entry.correction ⟨A,he⟩
  obtain ⟨hD,hg⟩ := mem_filter.mp hd
  refine ⟨D,hD,?_,?_⟩
  · intro E hE
    rw [hg]
    exact hmin E hE
  · exact fun E hE hx => hmax E (mem_filter.mpr ⟨hE,hx.trans hg⟩)

/-- The integer expression is meaningful even before the final regime,
when the correction could make it negative. -/
def Entry.finalValue (D : Entry) (n : ℕ) : ℤ :=
  (T (n-D.shift) : ℤ) + D.correction + 1

def Entry.ready (D : Entry) (r : ℕ) : ℕ :=
  max D.bend ((r*D.m+(r-2)-1)/(r-2))

theorem Entry.ready_le_iff (hr : 3 ≤ r) :
    D.ready r ≤ n ↔ D.active r n ∧ D.bend ≤ n := by
  have hw : D.width ≤ D.bend := Nat.le_add_right _ _
  rw [Entry.ready, max_le_iff, Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r-2)]
  unfold Entry.active
  omega

def tailBound (L : Finset Entry) (D : Entry) (r : ℕ) : ℕ :=
  max (D.ready r)
    (D.shift + 2 * L.sup (fun E => (E.correction - D.correction).toNat))

theorem Entry.eval_le_final (h : E.active r n) (hw : E.a+E.b ≤ E.width) :
    (E.eval r n : ℤ) ≤ E.finalValue n := by
  rw [Entry.curve h hw,Entry.finalValue]
  omega

theorem Entry.eval_eq_final (hr : 3 ≤ r) (hw : E.a+E.b ≤ E.width) (hn : E.ready r ≤ n) :
    (E.eval r n : ℤ) = E.finalValue n := by
  obtain ⟨ha,hb⟩ := (Entry.ready_le_iff hr).mp hn
  rw [Entry.curve ha hw,Entry.finalValue, Nat.sub_eq_zero_of_le hb,show T 0=0 by decide]
  simp

theorem lead_after (hr : 3 ≤ r) (hd : Leads (catalog r limit) D)
    (hn : tailBound (catalog r limit) D r ≤ n) :
    (query (catalog r limit) r n : ℤ) = D.finalValue n := by
  let L := catalog r limit
  have hready : D.ready r ≤ n := (max_le_iff.mp hn).1
  have hD := Entry.eval_eq_final hr (catalog_bounds hd.mem).1 hready
  have hdom (E : Entry) (hE : E ∈ L) : E.eval r n ≤ D.eval r n := by
    by_cases h : E.active r n
    · have hle := Entry.eval_le_final h (catalog_bounds hE).1
      have h0 := hd.small E hE
      have h1 : E.finalValue n ≤ D.finalValue n := by
        unfold Entry.finalValue
        rcases h0.eq_or_lt with he|hlt
        · have := hd.best _ hE he.symm
          rw [he]
          omega
        · have hs : (E.correction - D.correction).toNat ≤
              L.sup (fun F => (F.correction - D.correction).toNat) :=
            Finset.le_sup (f := fun F => (F.correction - D.correction).toNat) hE
          have hdif : D.shift + 2 * (E.correction-D.correction).toNat ≤ n :=
            (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hs) D.shift).trans (max_le_iff.mp hn).2
          have hew := E.shift_le_width.trans h.2
          have ht : T (n-E.shift) ≤ T (n-D.shift-1) := T_mono (by omega)
          have hu := T_add_one (n-D.shift-1)
          rw [show n-D.shift-1+1 = n-D.shift by omega] at hu
          omega
      omega
    · unfold Entry.active at h
      rw [Entry.eval,ite_eq_right h]
      exact Nat.zero_le _
  have hx : query L r n = D.eval r n :=
    le_antisymm (Finset.sup_le_iff.mpr hdom) (Finset.le_sup (f := fun E => E.eval r n) hd.mem)
  exact (congrArg (fun z : ℕ => (z : ℤ)) hx).trans hD

/-- Only use this with a leading row. Checks the exact last failure,
including negative values of the eventual expression at small orders. -/
def onset (L : Finset Entry) (D : Entry) (r : ℕ) : ℕ :=
  ((range (tailBound L D r)).filter fun n =>
    (query L r n : ℤ) ≠ D.finalValue n).sup (fun n => n+1)

theorem onset_iff (hr : 3 ≤ r) (hd : Leads (catalog r limit) D) (p : ℕ) :
    onset (catalog r limit) D r ≤ p ↔
      ∀ n ≥ p, (query (catalog r limit) r n : ℤ) = D.finalValue n := by
  rw [onset,Finset.sup_le_iff]
  constructor
  · intro h n hn
    by_cases ht : tailBound (catalog r limit) D r ≤ n
    · exact lead_after hr hd ht
    · by_contra he
      have := h n (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩)
      omega
  · intro h n hn
    obtain ⟨_,he⟩ := mem_filter.mp hn
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun hp => he (h n hp)))

end Erdos1011
