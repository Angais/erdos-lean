import Std

/-!
A finite obstruction to a separating nine-subset, for Erdős problem 789.

This file contains the Boolean evaluator and a splitting lemma. Every branch
uses only natural-number kernel primitives. In particular no native evaluator
is needed. The validity theorem in Soundness.lean gives the mathematics.
-/

set_option autoImplicit false

namespace Erdos789
noncomputable section

/-- Each signed sum occupies position (9 + imbalance) * w + v + sum.
Fold sixteen blocks with imbalances -7 to 0 and 2 to 9, skipping 1
(equal size) and -8 (an empty sum against all nine entries). -/
def forbidden (w d : Nat) : Nat :=
  let e := Nat.lor (Nat.shiftRight d (Nat.mul 2 w)) (Nat.shiftRight d (Nat.mul 11 w))
  let a := Nat.lor e (Nat.shiftRight e w)
  let b := Nat.lor a (Nat.shiftRight a (Nat.mul 2 w))
  Nat.lor b (Nat.shiftRight b (Nat.mul 4 w))

/-- Adding an element allows signs 0, +1 and -1. -/
def grow (q d : Nat) : Nat :=
  Nat.lor d (Nat.lor (Nat.mul d q) (Nat.div d q))

/-- Toggle off every candidate found in the forbidden mask. -/
def trim (w c d : Nat) : Nat := Nat.xor c (Nat.land c (forbidden w d))

/-- Remove the least candidate. -/
def dropLow (c : Nat) : Nat := Nat.land c (Nat.sub c 1)

/-- The factor 2^(w+x) associated to the least candidate x. -/
def factor (w v c : Nat) : Nat := Nat.shiftLeft (Nat.sub c (dropLow c)) (Nat.sub w v)

/-- Clear the lowest set bit n times. -/
def clear (n c : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) c (fun _ z => Nat.land z (Nat.sub z 1)) n

/-- The state holds the number of elements still needed, the candidate
mask, and the mask of signed differences of the chosen elements. Fuel
bounds the recursion independently of the contents of either mask. -/
def scan (w v fuel : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => false)
    (fun _ rec l c d =>
      let r := dropLow c
      let g := grow (factor w v c) d
      let t := trim w r g
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (rec l r d) (rec (Nat.sub l 1) t g))
          true (Nat.beq (clear (Nat.sub l 1) c) 0))
        (Nat.beq c 0) (Nat.beq l 1)) fuel

structure Job where
  fuel : Nat
  need : Nat
  cand : Nat
  diff : Nat

def Job.left (s : Job) (w v : Nat) : Job :=
  let g := grow (factor w v s.cand) s.diff
  ⟨s.fuel - 1, s.need - 1, trim w (dropLow s.cand) g, g⟩

def Job.right (s : Job) : Job :=
  ⟨s.fuel - 1, s.need, dropLow s.cand, s.diff⟩

def Job.done (s : Job) (w v : Nat) : Bool := scan w v s.fuel s.need s.cand s.diff

theorem fork (w v : Nat) (s : Job) (hf : s.fuel ≠ 0) (hl : s.need ≠ 1)
    (left : (s.left w v).done w v = true) (right : s.right.done w v = true) :
    s.done w v = true := by
  rcases s with ⟨_ | f, l, c, d⟩
  · exact False.elim (hf rfl)
  change l ≠ 1 at hl
  change scan w v (f+1) l c d = true
  let r := dropLow c
  let g := grow (factor w v c) d
  change scan w v f (Nat.sub l 1) (trim w r g) g = true at left
  change scan w v f l r d = true at right
  change Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (scan w v f l r d)
        (scan w v f (Nat.sub l 1) (trim w r g) g))
      true (Nat.beq (clear (Nat.sub l 1) c) 0))
    (Nat.beq c 0) (Nat.beq l 1) = true
  have hn : Nat.beq l 1 = false := by change (l == 1) = false; simp [hl]
  rw [hn, left, right]
  cases Nat.beq (clear (Nat.sub l 1) c) 0 <;> rfl

end
end Erdos789
