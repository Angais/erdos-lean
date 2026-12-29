import Erdos1011.Tail
import Erdos1011.Height
import Erdos1011.Three

/-!
# The threshold for every pair of natural numbers

The statement uses the `thresholds` convention of Formal Conjectures.
The main expression is a finite numerical maximum. Its inputs are
constructed once for each color parameter. The cost of this construction
can be very large even if the order is small.
-/

namespace Erdos1011

/-- An arithmetic query on a finite table determined by the color number.
The first branches handle the vacuous case and the classical formulas. -/
def erdos_1011.answer (r n : ℕ) : ℕ :=
  if n < r then 0
  else if r ≤ 2 then n^2/4 + 1
  else if r = 3 then (if n < 5 then 0 else (n-1)^2/4 + 2)
  else query (catalog r (cutoff r)) r n

/-- The least number of edges that forces a triangle under a
chromatic-number lower bound, including orders at which no triangle-free
graph can meet that lower bound. -/
theorem erdos_1011 (r n : ℕ) : IsLeast (thresholds r n) (erdos_1011.answer r n) := by
  unfold erdos_1011.answer
  split
  · exact threshold_of_lt ‹_›
  split
  · exact small_colors ‹_› (by omega)
  split
  · subst r
    exact threshold_three n
  rw [query_eq (by omega)]
  exact threshold_envelope (by omega) n

theorem query_threshold {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    IsLeast (thresholds r n) (query (catalog r (cutoff r)) r n) := by
  rw [query_eq (by omega)]
  exact threshold_envelope hr n

theorem answer_eq_query {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    erdos_1011.answer r n = query (catalog r (cutoff r)) r n :=
  (erdos_1011 r n).unique (query_threshold hr n)

/-- In particular the least order used in the formula is itself the first
positive term of the sequence two colors lower. -/
theorem answer_pos_iff (r n : ℕ) :
    0 < erdos_1011.answer r n ↔ Feasible r n := by
  constructor
  · intro h
    by_contra hx
    have hz : 0 ∈ thresholds r n := fun G _ hc ht => hx ⟨G,ht,hc⟩
    exact h.not_ge ((erdos_1011 r n).2 hz)
  · rintro ⟨G,ht,hc⟩
    have := (erdos_1011 r n).1 G
    exact Nat.lt_of_le_of_lt (Nat.zero_le _)
      (lt_of_not_ge (fun he => this he hc ht))

theorem first_positive (r : ℕ) :
    IsLeast {n | 0 < erdos_1011.answer r n} (height r) :=
  ⟨(answer_pos_iff _ _).mpr (height_spec _), fun _ h => height_min ((answer_pos_iff _ _).mp h)⟩

theorem catalog_nonempty {r : ℕ} (hr : 3 ≤ r) : (catalog r (cutoff r)).Nonempty := by
  by_contra hn
  have ht := (answer_pos_iff _ _).mpr (height_spec r)
  rw [answer_eq_query hr,query,Finset.not_nonempty_iff_eq_empty.mp hn] at ht
  simp at ht

/-- All orders, the eventual quadratic, and the least order from which it
holds are computed from the same finite table. -/
theorem exact_stabilization {r : ℕ} (hr : 3 ≤ r) :
    ∃ D, Leads (catalog r (cutoff r)) D ∧ D.shift ≤ cutoff r ∧
      ∀ p : ℕ, onset (catalog r (cutoff r)) D r ≤ p ↔
        ∀ n ≥ p, (erdos_1011.answer r n : ℤ) = D.finalValue n := by
  obtain ⟨D,hD⟩ := leader_exists (catalog_nonempty hr)
  obtain ⟨_,hs,hm,_⟩ := catalog_bounds hD.mem
  refine ⟨D,hD,hs.trans hm,fun p => ?_⟩
  simp only [answer_eq_query hr]
  exact onset_iff hr hD p

end Erdos1011
