import ErdosNotes.P789.Core

/-!
The 43-element obstruction to a separating seven-subset.
This is the previously known finite upper bound h(43) ≤ 6.
For the prior result, see the Erdős Problem a Day write-up of 13 October 2026
https://erdosproblemaday.com/day/789-h28-h29-equal-5.
The argument below gives a Lean verification of the finite obstruction.

The filter is the variant of the nine-subset scan with two groups of six
offsets. The rest of the bit operations are shared with the larger scan.
-/

set_option autoImplicit false

namespace Erdos789.Small
noncomputable section

/-- Each signed sum occupies position (7 + imbalance) * w + v + sum.
Fold twelve blocks with imbalances -5 to 0 and 2 to 7, skipping 1
(equal size) and -6 (an empty sum against all seven entries). -/
def forbidden (w d : Nat) : Nat :=
  let e := Nat.lor (Nat.shiftRight d (Nat.mul 2 w)) (Nat.shiftRight d (Nat.mul 9 w))
  let a := Nat.lor e (Nat.shiftRight e w)
  let b := Nat.lor a (Nat.shiftRight a (Nat.mul 2 w))
  Nat.lor b (Nat.shiftRight a (Nat.mul 4 w))

/-- Remove each candidate that would violate separation. -/
def trim (w c d : Nat) : Nat := Nat.xor c (Nat.land c (forbidden w d))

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

def includeJob (s : Job) (w v : Nat) : Job :=
  let g := grow (factor w v s.cand) s.diff
  ⟨s.fuel - 1, s.need - 1, trim w (dropLow s.cand) g, g⟩

def finishJob (s : Job) (w v : Nat) : Bool := scan w v s.fuel s.need s.cand s.diff

theorem fork (w v : Nat) (s : Job) (hf : s.fuel ≠ 0) (hl : s.need ≠ 1)
    (left : finishJob (includeJob s w v) w v = true) (right : finishJob s.right w v = true) :
    finishJob s w v = true := by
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

def host : List Int := [-28, -27, -25, -21, -20, -18, -16, -15, -14, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 25, 27, 28]

def root : Job := ⟨43, 7, 118041369066304907, 1 <<< (7*197 + 28)⟩

/-- The root has index 1. Appending a binary zero selects the include branch,
and appending a binary one selects the exclude branch. -/
def job (depth : Nat) : Nat → Job :=
  Nat.rec (motive := fun _ => Nat → Job) (fun _ => root)
    (fun _ rec p =>
      let parent := rec (Nat.shiftRight p 1)
      bif Nat.beq (Nat.land p 1) 0 then includeJob parent 197 28 else parent.right) depth

def checked (depth p : Nat) : Bool := finishJob (job depth p) 197 28

theorem join (depth p : Nat) (hs : (job depth p).fuel ≠ 0 ∧ (job depth p).need ≠ 1)
    (hl : checked (depth+1) (2*p) = true) (hr : checked (depth+1) (2*p+1) = true) :
    checked depth p = true := by
  apply fork _ _ _ hs.1 hs.2
  · have eq : job (depth+1) (2*p) = includeJob (job depth p) 197 28 := by
      change (bif (2*p &&& 1 == 0) then includeJob (job depth ((2*p) >>> 1)) 197 28
        else (job depth ((2*p) >>> 1)).right) = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      simp
    unfold checked at hl
    rwa [eq] at hl
  · have eq : job (depth+1) (2*p+1) = (job depth p).right := by
      change (bif ((2*p+1) &&& 1 == 0) then includeJob (job depth ((2*p+1) >>> 1)) 197 28
        else (job depth ((2*p+1) >>> 1)).right) = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, show (2*p+1) / 2^1 = p by omega,
        show (2*p+1) % 2 = 1 by omega]
      rfl
    unfold checked at hr
    rwa [eq] at hr

end
end Erdos789.Small
