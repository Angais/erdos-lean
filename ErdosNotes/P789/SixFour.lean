import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-!
# Four separating elements among six positive integers

Keep the two largest elements e < f. Of the remaining four choose
three different from f − e. Their three pair sums cannot all belong to
{e, f − e, f}, because the largest pair sum is strictly less than the sum
of the other two. A pair whose sum misses all three values completes the
desired subset.
-/

set_option autoImplicit false

namespace Erdos789

/-- Subsets of different sizes have different sums, including the empty subset. -/
def Strong (B : Finset ℤ) : Prop :=
  ∀ T ⊆ B, ∀ S ⊆ B, ∑ x ∈ T, x = ∑ x ∈ S, x → T.card = S.card

/-- Removing the same candidate from both subsets changes the difference
of their sums by zero, the candidate, or its negative. -/
theorem remove_one {T S A : Finset ℤ} {x : ℤ}
    (hT : T ⊆ insert x A) (hS : S ⊆ insert x A) :
    ∃ U ⊆ A, ∃ V ⊆ A,
      let d := (∑ i ∈ T, i) - (∑ i ∈ S, i)
      let d' := (∑ i ∈ U, i) - (∑ i ∈ V, i)
      (d = d' ∧ T.card + V.card = S.card + U.card) ∨
      (d = d' + x ∧ T.card + V.card = S.card + U.card + 1) ∨
      (d + x = d' ∧ T.card + V.card + 1 = S.card + U.card) := by
  refine ⟨T.erase x, Finset.subset_insert_iff.mp hT, S.erase x,
    Finset.subset_insert_iff.mp hS, ?_⟩
  have step (R : Finset ℤ) :
      ((∑ i ∈ R, i) = ∑ i ∈ R.erase x, i ∧ R.card = (R.erase x).card) ∨
      ((∑ i ∈ R, i) = x + ∑ i ∈ R.erase x, i ∧ R.card = (R.erase x).card + 1) := by
    by_cases h : x ∈ R
    · exact .inr ⟨(Finset.add_sum_erase R (fun i => i) h).symm,
        (Finset.card_erase_add_one h).symm⟩
    · exact .inl (by rw [Finset.erase_eq_of_notMem h]; exact ⟨rfl, rfl⟩)
  have hstepT := step T
  have hstepS := step S
  dsimp only
  omega

/-- For four strictly increasing positive integers the only possible
obstructions are a pair or a triple summing to a larger element. -/
private theorem strong_four {x y e f : ℤ} (hx : 0 < x) (hxy : x < y)
    (hye : y < e) (hef : e < f) (hxgap : x ≠ f - e) (hygap : y ≠ f - e)
    (he : x + y ≠ e) (hf : x + y ≠ f) (hd : x + y ≠ f - e) :
    Strong {x, y, e, f} := by
  intro T ht S hs hsum
  obtain ⟨T₁, ht₁, S₁, hs₁, h₁⟩ := remove_one ht hs
  obtain ⟨T₂, ht₂, S₂, hs₂, h₂⟩ := remove_one ht₁ hs₁
  obtain ⟨T₃, ht₃, S₃, hs₃, h₃⟩ := remove_one ht₂ hs₂
  obtain ⟨T₄, ht₄, S₄, hs₄, h₄⟩ := remove_one (A := ∅) (x := f) ht₃ hs₃
  rw [Finset.subset_empty] at ht₄ hs₄
  subst T₄ S₄
  simp only [Finset.sum_empty, Finset.card_empty] at h₄
  omega

/-- A failure on four positive elements forces one of five additive relations. -/
theorem four_positive {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hbad : ¬Strong {a, b, c, d}) :
    a+b=c ∨ a+b=d ∨ a+c=d ∨ b+c=d ∨ a+b+c=d := by
  by_contra h
  exact hbad (strong_four ha hab hbc hcd (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Peel off a largest element, leaving at least k smaller elements. -/
theorem top_element (A : Finset ℤ) (k : ℕ) (hk : k + 1 ≤ A.card) :
    ∃ m ∈ A, ∃ U ⊆ A, k ≤ U.card ∧ ∀ x ∈ U, x < m := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let m := A.max' hA
  have hm : m ∈ A := A.max'_mem hA
  refine ⟨m, hm, A.erase m, Finset.erase_subset _ _, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hm]
    omega
  · intro x hx
    obtain ⟨hxm, hxA⟩ := Finset.mem_erase.mp hx
    exact lt_of_le_of_ne (A.le_max' x hxA) hxm

/-- Every set of at least six positive integers contains four whose
subset sums determine the number of summands. -/
theorem six_four (A : Finset ℤ) (hpos : ∀ x ∈ A, 0 < x) (hcard : 6 ≤ A.card) :
    ∃ B ⊆ A, B.card = 4 ∧ Strong B := by
  obtain ⟨f, hf, U, hu, hu5, huf⟩ := top_element A 5 hcard
  obtain ⟨e, he, V, hv, hv4, hve⟩ := top_element U 4 hu5
  have hef := huf e he
  let W := V.erase (f - e)
  have hw3 : 3 ≤ W.card := by
    unfold W
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  obtain ⟨z, hz, Z, hzW, hz2, hzlt⟩ := top_element W 2 hw3
  obtain ⟨y, hy, Y, hyZ, hy1, hylt⟩ := top_element Z 1 hz2
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hy1
  have hxy := hylt x hx
  have hyz := hzlt y hy
  have hxW := hzW (hyZ hx)
  have hyW := hzW hy
  have hx0 := hpos x (hu (hv (Finset.mem_erase.mp hxW).2))
  have make (a b : ℤ) (ha : a ∈ W) (hb : b ∈ W) (hab : a < b)
      (hpair : a + b ≠ e ∧ a + b ≠ f ∧ a + b ≠ f - e) :
      ∃ B ⊆ A, B.card = 4 ∧ Strong B := by
    obtain ⟨ha', haV⟩ := Finset.mem_erase.mp ha
    obtain ⟨hb', hbV⟩ := Finset.mem_erase.mp hb
    have haA := hu (hv haV)
    have hbA := hu (hv hbV)
    have hbe := hve b hbV
    refine ⟨{a,b,e,f}, ?_, ?_, strong_four (hpos a haA) hab hbe hef ha' hb'
      hpair.1 hpair.2.1 hpair.2.2⟩
    · simp [Finset.insert_subset_iff, haA, hbA, hu he, hf]
    · have hnot : a ∉ ({b,e,f} : Finset ℤ) := by simp; omega
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_triple_eq_three_iff.mpr ⟨hbe.ne, (hbe.trans hef).ne, hef.ne⟩]
  have avoid :
      (x + y ≠ e ∧ x + y ≠ f ∧ x + y ≠ f - e) ∨
      (x + z ≠ e ∧ x + z ≠ f ∧ x + z ≠ f - e) ∨
      (y + z ≠ e ∧ y + z ≠ f ∧ y + z ≠ f - e) := by omega
  rcases avoid with h | h | h
  · exact make x y hxW hyW hxy h
  · exact make x z hxW hz (hxy.trans hyz) h
  · exact make y z hyW hz hyz h

#print axioms six_four
end Erdos789
