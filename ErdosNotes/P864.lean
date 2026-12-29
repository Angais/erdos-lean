import Init

/-!
# Finite lower bounds for Erdős problem 864

A datum is a list of distinct integers in [1, N]. If two different pairs
(a, b) with a ≤ b have the same sum, it must be the nominated exception.
The case a = b is included.

A natural number represents a finite set by its bits. The proof below
shows that success of the Boolean checker implies the mathematical
statement. Each numerical certificate is reduced by the Lean kernel.
-/

set_option autoImplicit false

namespace Erdos864

def UniqueOutside (e : Nat) (A : List Nat) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≤ b → c ≤ d → a + b = c + d → a + b ≠ e → a = c ∧ b = d

def LowerBound (N k : Nat) : Prop :=
  ∃ A : List Nat, A.Nodup ∧ A.length = k ∧
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ ∃ e : Nat, UniqueOutside e A

def mask : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| mask xs

/-- All sums involving the head, including twice the head. -/
def row (x : Nat) (xs : List Nat) : Nat := mask (x :: xs) <<< x

def sums : List Nat → Nat
  | [] => 0
  | x :: xs => row x xs ||| sums xs

/-- The sums in the new row and in all later rows may intersect only at e. -/
def check (N e : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    decide (1 ≤ x) && decide (x ≤ N) && !(mask xs).testBit x &&
    (((row x xs &&& sums xs) ||| (1 <<< e)) == (1 <<< e)) && check N e xs

private theorem bit_mem {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    (mask xs).testBit x = true := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h'
    · left
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    · exact Or.inr (ih h')

private theorem bit_row {x b : Nat} {xs : List Nat} (h : b ∈ x :: xs) :
    (row x xs).testBit (x + b) = true := by
  unfold row
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), by rw [Nat.add_sub_cancel_left]; exact bit_mem h⟩

private theorem bit_sum {a b : Nat} {xs : List Nat} (ha : a ∈ xs) (hb : b ∈ xs) :
    (sums xs).testBit (a + b) = true := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [sums, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Or.inl (bit_row hb)
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [Nat.add_comm]
      exact Or.inl (bit_row ha)
    · exact Or.inr (ih ha' hb')

private theorem overlap {x e : Nat} {xs : List Nat}
    (h : (row x xs &&& sums xs) ||| (1 <<< e) = 1 <<< e)
    {a b c d : Nat} (ha : a ∈ x :: xs) (hb : b ∈ x :: xs)
    (hx : a = x ∨ b = x) (hc : c ∈ xs) (hd : d ∈ xs)
    (hs : a + b = c + d) : a + b = e := by
  have hr : (row x xs).testBit (a + b) = true := by
    rcases hx with rfl | rfl
    · exact bit_row hb
    · rw [Nat.add_comm]
      exact bit_row ha
  have ht : (sums xs).testBit (a + b) = true := hs.symm ▸ bit_sum hc hd
  have he := congrArg (fun z : Nat => z.testBit (a + b)) h
  simp only [Nat.testBit_or, Nat.testBit_and, hr, ht, Bool.true_and, Bool.true_or] at he
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at he
  exact (of_decide_eq_true he.symm).symm

theorem sound {N e : Nat} {A : List Nat} (h : check N e A = true) :
    A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ UniqueOutside e A := by
  induction A with
  | nil => simp [UniqueOutside]
  | cons x xs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Nat.beq_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hx1, hxN⟩, hx⟩, hinter⟩, htail⟩ := h
    obtain ⟨hdist, hbound, hu⟩ := ih htail
    refine ⟨List.nodup_cons.mpr ⟨?_, hdist⟩, ?_, ?_⟩
    · intro hm
      rw [bit_mem hm] at hx
      contradiction
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨hx1, hxN⟩
      · exact hbound a ha'
    · intro a ha b hb c hc d hd hab hcd hs hne
      by_cases h₁ : a = x ∨ b = x
      · by_cases h₂ : c = x ∨ d = x
        · omega
        · have hc' := (List.mem_cons.mp hc).resolve_left (fun h => h₂ (Or.inl h))
          have hd' := (List.mem_cons.mp hd).resolve_left (fun h => h₂ (Or.inr h))
          exact False.elim (hne (overlap hinter ha hb h₁ hc' hd' hs))
      · have ha' := (List.mem_cons.mp ha).resolve_left (fun h => h₁ (Or.inl h))
        have hb' := (List.mem_cons.mp hb).resolve_left (fun h => h₁ (Or.inr h))
        by_cases h₂ : c = x ∨ d = x
        · exact False.elim (hne (hs.trans (overlap hinter hc hd h₂ ha' hb' hs.symm)))
        · have hc' := (List.mem_cons.mp hc).resolve_left (fun h => h₂ (Or.inl h))
          have hd' := (List.mem_cons.mp hd).resolve_left (fun h => h₂ (Or.inr h))
          exact hu a ha' b hb' c hc' d hd' hab hcd hs hne

theorem certify (N k e : Nat) (A : List Nat)
    (h : check N e A = true) (len : A.length = k) : LowerBound N k := by
  obtain ⟨hd, hb, hu⟩ := sound h
  exact ⟨A, hd, len, hb, e, hu⟩

-- Controls. The diagonal 2 + 2 collides with 1 + 3 at 4.
example : check 3 4 [1, 2, 3] = true := by decide +kernel
example : check 3 5 [1, 2, 3] = false := by decide +kernel
-- A second repeated value, a duplicate term, a zero, and an out-of-range term.
example : check 4 4 [1, 2, 3, 4] = false := by decide +kernel
example : check 1 2 [1, 1] = false := by decide +kernel
example : check 3 4 [0, 3] = false := by decide +kernel
example : check 3 4 [1, 2, 4] = false := by decide +kernel

def marks_313_27 : List Nat :=
    [1, 3, 11, 12, 16, 33, 45, 51, 70, 96, 116, 119, 143, 157, 171, 195, 198, 218, 244, 263,
     269, 281, 298, 302, 303, 311, 313]

theorem checked_313_27 : check 313 314 marks_313_27 = true := by decide +kernel

theorem bound_313_27 : LowerBound 313 27 :=
  certify 313 27 314 marks_313_27 checked_313_27 rfl

#print axioms bound_313_27

def marks_410_30 : List Nat :=
    [1, 5, 7, 15, 24, 27, 60, 65, 90, 97, 108, 121, 136, 137, 188, 223, 274, 275, 290, 303,
     314, 321, 346, 351, 384, 387, 396, 404, 406, 410]

theorem checked_410_30 : check 410 411 marks_410_30 = true := by decide +kernel

theorem bound_410_30 : LowerBound 410 30 :=
  certify 410 30 411 marks_410_30 checked_410_30 rfl

#print axioms bound_410_30

end Erdos864
