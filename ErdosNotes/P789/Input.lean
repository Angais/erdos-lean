import ErdosNotes.P789.Core

/-!
Input parameters for a nine-subset obstruction. The least significant bit
of the path number chooses the last edge of a search path. A zero chooses
the include branch and a one chooses the exclude branch. At depth zero
the root has index 1. The proof of join checks both children.
-/

set_option autoImplicit false

namespace Erdos789
noncomputable section

def host : List Int := [-70, -63, -60, -54, -46, -45, -44, -42, -36, -35, -34, -33, -30, -28, -27, -23, -22, -21, -20, -19, -18, -17, -16, -15, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 27, 28, 30, 32, 33, 35, 36, 40, 42, 45, 49, 50, 52, 56, 60, 70]

def root : Job := ⟨78, 9, 1395250133889024099358792480153788529837185, 1 <<< (9*631 + 70)⟩

def job (depth : Nat) : Nat → Job :=
  Nat.rec (motive := fun _ => Nat → Job) (fun _ => root)
    (fun _ rec p =>
      let parent := rec (Nat.shiftRight p 1)
      bif Nat.beq (Nat.land p 1) 0 then parent.left 631 70 else parent.right) depth

def checked (depth p : Nat) : Bool := (job depth p).done 631 70

theorem join (depth p : Nat) (hs : (job depth p).fuel ≠ 0 ∧ (job depth p).need ≠ 1)
    (hl : checked (depth+1) (2*p) = true) (hr : checked (depth+1) (2*p+1) = true) :
    checked depth p = true := by
  apply fork _ _ _ hs.1 hs.2
  · have eq : job (depth+1) (2*p) = (job depth p).left 631 70 := by
      change (bif (2*p &&& 1 == 0) then (job depth ((2*p) >>> 1)).left 631 70
        else (job depth ((2*p) >>> 1)).right) = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      simp
    unfold checked at hl
    rwa [eq] at hl
  · have eq : job (depth+1) (2*p+1) = (job depth p).right := by
      change (bif ((2*p+1) &&& 1 == 0) then (job depth ((2*p+1) >>> 1)).left 631 70
        else (job depth ((2*p+1) >>> 1)).right) = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, show (2*p+1) / 2^1 = p by omega,
        show (2*p+1) % 2 = 1 by omega]
      rfl
    unfold checked at hr
    rwa [eq] at hr

end
end Erdos789
