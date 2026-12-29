import ErdosNotes.P789.Filter
import ErdosNotes.P789.LowBit
import ErdosNotes.P789.Clear

/-!
The recursive search is exhaustive. A hypothetical separating nine-set
would follow one branch at every step and could never reach an accepting
base case. The induction parameter is just the evaluator's fuel.
-/

set_option autoImplicit false

namespace Erdos789

private theorem clear_step (n c : ℕ) : clear (n+1) c = clear n (dropLow c) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg dropLow ih

private theorem enough {R : Finset ℤ} {c : ℕ} (h : Covers c R) {n : ℕ}
    (hn : n < R.card) : clear n c ≠ 0 := by
  induction n generalizing R c with
  | zero =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hn
    obtain ⟨i, hi, _⟩ := h x hx
    change c ≠ 0
    intro he
    simp [he] at hi
  | succ n ih =>
    obtain ⟨T, ht, ht'⟩ := clear_card (v := 70) h (by omega)
    rw [clear_step]
    exact ih (R := T) ht' (by omega)

/-- If enough candidates remain, a success needs both children.
When exactly one entry is still needed, any surviving candidate
already prevents the scan from returning true. -/
private theorem branches {f l c d : ℕ} (ok : scan 631 70 (f+1) l c d = true)
    (guard : clear (l-1) c ≠ 0) :
    l ≠ 1 ∧
    scan 631 70 f (l-1) (trim 631 (dropLow c) (grow (factor 631 70 c) d))
      (grow (factor 631 70 c) d) = true ∧
    scan 631 70 f l (dropLow c) d = true := by
  have hn : l ≠ 1 := by
    intro he
    subst l
    change c ≠ 0 at guard
    change (c == 0) = true at ok
    exact guard (by simpa using ok)
  refine ⟨hn, ?_⟩
  let r := dropLow c
  let g := grow (factor 631 70 c) d
  change Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (scan 631 70 f l r d)
        (scan 631 70 f (l-1) (trim 631 r g) g))
      true (Nat.beq (clear (l-1) c) 0))
    (Nat.beq c 0) (Nat.beq l 1) = true at ok
  have h1 : Nat.beq l 1 = false := by change (l == 1) = false; simp [hn]
  have h2 : Nat.beq (clear (l-1) c) 0 = false := by
    change (clear (l-1) c == 0) = false
    simp [guard]
  rw [h1, h2] at ok
  change Bool.rec (motive := fun _ => Bool) false (scan 631 70 f l r d)
    (scan 631 70 f (l-1) (trim 631 r g) g) = true at ok
  cases h : scan 631 70 f (l-1) (trim 631 r g) g with
  | false => rw [h] at ok; contradiction
  | true => rw [h] at ok; exact ⟨rfl, ok⟩

theorem scan_sound {B : Finset ℤ} (hsep : Separating B) (hsize : B.card = 9)
    (hb : ∀ x ∈ B, -70 ≤ x ∧ x ≤ 70) {f l c d : ℕ}
    (ok : scan 631 70 f l c d = true)
    {P : Finset ℤ} (hs : P ⊆ B) (hp : P.card + l = 9) (hl : 0 < l)
    (hd : Valid P d) (hc : Covers c (B \ P)) : False := by
  induction f generalizing l c d P with
  | zero => contradiction
  | succ f ih =>
    have hcard : (B \ P).card = l := by rw [Finset.card_sdiff_of_subset hs]; omega
    obtain ⟨hl1, left, right⟩ := branches ok (enough hc (by omega))
    have hc0 : c ≠ 0 := enough (n := 0) hc (by omega)
    obtain ⟨i, hi, hrest⟩ := low_bit hc0
    let x := (i:ℤ) - 70
    have hdrop : ∀ y ∈ B \ P, y ≠ x → ∃ j : ℕ,
        (dropLow c).testBit j = true ∧ y = (j:ℤ) - 70 := by
      intro y hy hn
      obtain ⟨j, hj, hjy⟩ := hc y hy
      exact ⟨j, hrest j hj (by intro h; exact hn (hjy.trans (by rw [h]))), hjy⟩
    by_cases hx : x ∈ B \ P
    · obtain ⟨hxB, hxP⟩ := Finset.mem_sdiff.mp hx
      have hs' := Finset.insert_subset_iff.mpr ⟨hxB, hs⟩
      have hd' := valid_grow hxP (hb _ hxB) (show x = (i:ℤ) - 70 from rfl) hi hd
      have hc' : Covers (dropLow c) (B \ insert x P) := by
        intro y hy
        obtain ⟨hyB, hyP⟩ := Finset.mem_sdiff.mp hy
        simp only [Finset.mem_insert, not_or] at hyP
        exact hdrop y (Finset.mem_sdiff.mpr ⟨hyB, hyP.2⟩) hyP.1
      refine ih left hs' ?_ (by omega) hd' (trim_preserves hsep hsize hb hs' hd' hc')
      rw [Finset.card_insert_of_notMem hxP]
      omega
    · exact ih right hs hp hl hd (fun y hy => hdrop y hy (by rintro rfl; contradiction))

end Erdos789
