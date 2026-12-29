import Erdos1183.CertCore

/-!
For the mask 311, with allowed ranks 0, 1, 2, 4, 5 and 8, the three
elementary rank-word constructions can certify seven members. A recipe
using the extra set at a join certifies eight on that same mask.

This comparison uses the lower bounds computed by `sizeN`. It makes
no assertion of optimality among all sublattices with these allowed ranks.
-/
namespace Erdos1183.Separation

/-- Only the original chain, join and double rules are used. -/
def Elementary : Recipe → Prop
  | .portal .. => False
  | .chain => True
  | .join _ l r => Elementary l ∧ Elementary r
  | .double _ b => Elementary b

/-- A finite collection of masks closed under all subproblems on 311. -/
private def masks : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 19, 23, 27, 38, 55, 77, 155, 311]

private def bound : Nat → Nat
  | 0 => 0
  | 1 | 2 | 4 => 1
  | 3 | 5 | 6 | 9 => 2
  | 11 | 13 | 19 | 38 => 3
  | 7 | 27 | 77 => 4
  | 23 => 5
  | 55 | 155 => 6
  | 311 => 7
  | _ => 0

/-- Check the table entries for the original recipes, including all
nontrivial cuts and widths. -/
private theorem entries (z : Nat) (hz : z ∈ masks) :
    z < 2 ^ 9 ∧ popc z ≤ bound z ∧
    ∀ j ∈ List.range 9,
      (z &&& lowMask j) ∈ masks ∧ (z >>> j) ∈ masks ∧ (z &&& (z >>> j)) ∈ masks ∧
      bound (z &&& lowMask j) + (bound (z >>> j) - 1) ≤ bound z ∧
      (if j = 0 then 1 else 2) * bound (z &&& (z >>> j)) ≤ bound z := by
  have check : masks.all (fun m => decide (m < 2^9 ∧ popc m ≤ bound m) &&
      (List.range 9).all (fun i => decide (
        (m &&& lowMask i) ∈ masks ∧ (m >>> i) ∈ masks ∧ (m &&& (m >>> i)) ∈ masks ∧
        bound (m &&& lowMask i) + (bound (m >>> i) - 1) ≤ bound m ∧
        (if i = 0 then 1 else 2) * bound (m &&& (m >>> i)) ≤ bound m))) = true := by
    decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at check
  exact ⟨(check z hz).1.1, (check z hz).1.2, (check z hz).2⟩

private theorem elementary_bound (r : Recipe) (hr : Elementary r) (z : Nat) (hz : z ∈ masks) :
    sizeN r z ≤ bound z := by
  induction r generalizing z with
  | portal => exact False.elim hr
  | chain => exact (entries z hz).2.1
  | join j l r ihl ihr =>
    obtain ⟨hl, hr⟩ := hr
    rw [sizeN]
    by_cases hj : j < 9
    · obtain ⟨h₁, h₂, _, h, _⟩ := (entries z hz).2.2 _ (List.mem_range.mpr hj)
      exact Nat.le_trans (Nat.add_le_add (ihl hl _ h₁) (Nat.sub_le_sub_right (ihr hr _ h₂) 1)) h
    · have h : z < 2 ^ j :=
        Nat.lt_of_lt_of_le (entries z hz).1 (Nat.pow_le_pow_right (by decide) (by omega))
      have h' : z < 2 ^ (j + 1) :=
        Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
      have hlow : z &&& lowMask j = z := Nat.and_two_pow_sub_one_of_lt_two_pow h'
      rw [hlow, Nat.shiftRight_eq_zero z j h]
      have hzero : sizeN r 0 ≤ 0 := ihr hr 0 (by decide)
      have := ihl hl z hz
      omega
  | double d b ih =>
    rw [sizeN]
    by_cases hd : d < 9
    · obtain ⟨_, _, h₁, _, h⟩ := (entries z hz).2.2 _ (List.mem_range.mpr hd)
      have hb := ih hr _ h₁
      split
      · rename_i hzero
        rw [ite_eq_left hzero, Nat.one_mul] at h
        exact Nat.le_trans hb h
      · rename_i hpos
        rw [ite_eq_right hpos] at h
        exact Nat.le_trans (Nat.mul_le_mul_left 2 hb) h
    · have h : z < 2 ^ d :=
        Nat.lt_of_lt_of_le (entries z hz).1 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.shiftRight_eq_zero z d h, Nat.and_zero]
      have hzero : sizeN b 0 ≤ 0 := ih hr 0 (by decide)
      split <;> omega

theorem elementary_max (r : Recipe) (hr : Elementary r) : sizeN r 311 ≤ 7 :=
  elementary_bound r hr 311 (by decide)

theorem elementary_attains :
    ∃ r : Recipe, Elementary r ∧ sizeN r 311 = 7 :=
  ⟨.join 1 .chain (.double 3 .chain), by simp [Elementary], by decide +kernel⟩

/-- The four edge widths are 1, 1, 3 and 3. Each join inserts one set. -/
def crossed : Recipe :=
  .portal 0 (.join true (.join true (.join true (.edge 0) (.edge 0)) (.edge 2)) (.edge 2))

theorem crossed_attains : sizeN crossed 311 = 8 := by decide +kernel

#print axioms Erdos1183.Separation.elementary_max
#print axioms Erdos1183.Separation.crossed_attains
end Erdos1183.Separation
