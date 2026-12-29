import Erdos1011.Curve

/-!
# Changes of the winning row

After activation a row has a constant increment until the two sides can
balance. It then follows the increments of a shifted Turán function. On
the common domain of two rows, the row of greater shift can beat the
other only on an interval. This is a discrete statement, with no parity
restriction and no continuous approximation.
-/

namespace Erdos1011.Entry

variable {E F : Entry} {r i j k n : ℕ}

theorem active.mono (h : E.active r i) (hij : i ≤ j) : E.active r j :=
  ⟨le_trans h.1 (Nat.mul_le_mul_left _ hij),le_trans h.2 hij⟩

theorem shift_le_width (E : Entry) : E.shift ≤ E.width := Nat.sub_le _ _

theorem bend_eq (h : E.a + E.b ≤ E.width) :
    E.bend = E.shift + 2 * max E.a E.b := by
  unfold bend shift
  omega

theorem increment (h : E.active r n) (hw : E.a + E.b ≤ E.width) :
    E.eval r (n+1) = E.eval r n + max (max E.a E.b) ((n+1-E.shift)/2) := by
  have hn := E.shift_le_width.trans h.2
  have e0 := curve h hw
  have e1 := curve (h.mono (show n ≤ n+1 by omega)) hw
  have hd := bend_eq hw
  rw [show n+1-E.shift = n-E.shift+1 by omega, T_add_one] at e1
  by_cases hx : E.bend ≤ n
  · rw [show E.bend - (n+1) = E.bend - n by omega] at e1
    omega
  · rw [show E.bend - n = E.bend - (n+1) + 1 by omega,T_add_one] at e0
    omega

/-- Where F has at least as large a shift as E, the difference F minus E
cannot have a strict valley, even at consecutive integers. -/
theorem no_valley (hE : E.a + E.b ≤ E.width) (hF : F.a + F.b ≤ F.width)
    (hs : E.shift ≤ F.shift) (he : E.active r i) (hf : F.active r i)
    (hij : i ≤ j) (hjk : j ≤ k) :
    min ((F.eval r i : ℤ) - E.eval r i) ((F.eval r k : ℤ) - E.eval r k)
      ≤ (F.eval r j : ℤ) - E.eval r j := by
  by_cases h : max E.a E.b ≤ max F.a F.b ∧ (j-E.shift)/2 ≤ max F.a F.b
  · apply le_trans (min_le_left _ _)
    have hm (n : ℕ) (hin : i ≤ n) (hnj : n < j) : (F.eval r n : ℤ) - E.eval r n ≤
        (F.eval r (n+1) : ℤ) - E.eval r (n+1) := by
      rw [increment (he.mono hin) hE,increment (hf.mono hin) hF]
      omega
    suffices ∀ n, i ≤ n → n ≤ j → (F.eval r i : ℤ) - E.eval r i ≤
        (F.eval r n : ℤ) - E.eval r n from this _ hij le_rfl
    intro n hin
    induction n,hin using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n hn ih => exact fun hnj => (ih (by omega)).trans (hm n hn hnj)
  · apply le_trans (min_le_right _ _)
    induction k,hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rw [increment (he.mono (hij.trans hk)) hE,increment (hf.mono (hij.trans hk)) hF]
      omega

/-- On the common active domain even a strict win set is an interval. -/
theorem winning_interval (hE : E.a + E.b ≤ E.width) (hF : F.a + F.b ≤ F.width)
    (hs : E.shift ≤ F.shift) (he : E.active r i) (hf : F.active r i)
    (hij : i ≤ j) (hjk : j ≤ k)
    (hi : E.eval r i < F.eval r i) (hk : E.eval r k < F.eval r k) :
    E.eval r j < F.eval r j := by
  have := no_valley hE hF hs he hf hij hjk
  omega

end Erdos1011.Entry
