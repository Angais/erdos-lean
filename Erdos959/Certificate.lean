import Erdos959.Geometry
import Erdos959.Frequency

/-!
# A finite certificate for a family of distance configurations

Entry i of row j describes the unordered pair i < j. The checker needs
no separate assumptions on the shape of the data. A missing pair receives
the label zero and fails the positivity test.
-/

set_option autoImplicit false

namespace Erdos959.Algebraic

structure Data where
  root : Poly
  den : ℤ
  pts : List Point
  entries : List (List Entry)

def Data.point (c : Data) (i : ℕ) : Point :=
  c.pts[i]?.getD ([], [])

def Data.pair (c : Data) (i j : ℕ) : Entry :=
  (c.entries[j]?.getD [])[i]?.getD (0, [])

def Data.label (c : Data) (n : ℕ) (i j : Fin n) : ℕ :=
  (c.pair i.val j.val).1

def Data.checkRow (c : Data) (j : ℕ) : Bool :=
  (List.range j).all fun i =>
    testPair c.root c.den (c.point i) (c.point j) (c.pair i j)

def Data.check (c : Data) (m : ℕ) : Bool :=
  decide (atZero c.root ≤ 0) && decide (0 ≤ atOne c.root) &&
  decide (0 < c.den) && (List.range m).all c.checkRow

theorem Data.config (c : Data) {m : ℕ} (hc : c.check m = true) (n : ℕ) (hn : n ≤ m) :
    ∃ X Y : Fin n → ℝ,
      (∀ i j, i < j → Q X Y i j ≠ 0) ∧
      (∀ i j, i < j → c.label n i j = resolution → Q X Y i j = 1) ∧
      (∀ i j k l, i < j → k < l → Q X Y i j = Q X Y k l →
        c.label n i j = c.label n k l) := by
  simp only [Data.check, Data.checkRow, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨h0,h1⟩,hd⟩,hall⟩ := hc
  obtain ⟨t,ht,hr⟩ := has_root h0 h1
  let X := fun i : Fin n => x t c.den (c.point i.val)
  let Y := fun i : Fin n => y t c.den (c.point i.val)
  have good : ∀ i j : Fin n, i < j → Good (Q X Y i j) (c.label n i j) := by
    intro i j hij
    exact testPair_sound ht hr hd (hall j.val (lt_of_lt_of_le j.isLt hn) i.val hij)
  refine ⟨X,Y,fun i j h => (good i j h).ne_zero,fun i j h => (good i j h).2.1,?_⟩
  intro i j k l h h' eq
  have g := good i j h
  rw [eq] at g
  exact g.unique (good k l h')

theorem Data.gap (c : Data) {m n E M : ℕ} (hc : c.check m = true) (hn : n ≤ m)
    (hg : grain (c.label n) resolution E M = true) : E - M ≤ extremalGap n :=
  gap_of_labels _ (c.config hc n hn) hg

end Erdos959.Algebraic
