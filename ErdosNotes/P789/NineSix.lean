import ErdosNotes.P789.Residues

/-!
# Six strongly separating elements in one odd class modulo four

Split the class modulo eight. Six elements in a single class work immediately.
In the remaining case take five elements A in one class and four elements B
in the other. We select four from A and two from B. Any collision would
force the sum of three of the chosen A elements and one of the chosen B
elements to vanish.

Write t = min(A) + max(A) − sum(A). If we omit the minimum, every
forbidden B value is at most t. If we omit the maximum, every forbidden B
value is at least t. Since at least two elements of B lie strictly on
one side of t, one of these choices works.
-/

set_option autoImplicit false

namespace Erdos789
open Finset

private theorem residue_eight {A : Finset ℤ} {u : ℤ}
    (hu : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7)
    (ha : ∀ x ∈ A, x % 8 = u) :
    (∑ z ∈ A, z) % 8 = ((A.card : ℤ) * u) % 8 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx]
    have h1 := ha x (mem_insert_self x A)
    have h2 := ih (fun y hy => ha y (mem_insert_of_mem hy))
    rw [Int.add_emod, h1, h2]
    rcases hu with rfl | rfl | rfl | rfl <;> omega

/-- Either end of A can be discarded. One choice leaves at least two
elements of B avoiding the negatives of all remaining triple sums. -/
private theorem avoid_triples (A B : Finset ℤ) (ha : A.card = 5) (hb : 4 ≤ B.card) :
    ∃ U ⊆ A, ∃ V ⊆ B, U.card = 4 ∧ V.card = 2 ∧
      ∀ x ∈ U, ∀ y ∈ V, y ≠ x - ∑ z ∈ U, z := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  let a := A.min' hn
  let e := A.max' hn
  have haA : a ∈ A := A.min'_mem hn
  have heA : e ∈ A := A.max'_mem hn
  let t := a + e - ∑ z ∈ A, z
  let P := B.filter (fun y => t < y)
  let Q := B.filter (fun y => y < t)
  have hc : 2 ≤ P.card ∨ 2 ≤ Q.card := by
    have hs : B ⊆ insert t (P ∪ Q) := by
      intro y hy
      rcases lt_trichotomy y t with h | h | h
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hy, h⟩))
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hy, h⟩))
    have h1 := card_le_card hs
    have h2 := card_insert_le t (P ∪ Q)
    have h3 := card_union_le P Q
    omega
  rcases hc with h | h
  · obtain ⟨V, hV, h2⟩ := exists_subset_card_eq h
    refine ⟨A.erase a, erase_subset _ _, V, hV.trans (filter_subset _ _),
      by rw [card_erase_of_mem haA, ha], h2, ?_⟩
    intro x hx y hy
    have hxe : x ≤ e := A.le_max' x (mem_of_mem_erase hx)
    have hyt : t < y := (mem_filter.mp (hV hy)).2
    have hsum := add_sum_erase A (fun z => z) haA
    dsimp [t] at hyt
    omega
  · obtain ⟨V, hV, h2⟩ := exists_subset_card_eq h
    refine ⟨A.erase e, erase_subset _ _, V, hV.trans (filter_subset _ _),
      by rw [card_erase_of_mem heA, ha], h2, ?_⟩
    intro x hx y hy
    have hax : a ≤ x := A.min'_le x (mem_of_mem_erase hx)
    have hyt : y < t := (mem_filter.mp (hV hy)).2
    have hsum := add_sum_erase A (fun z => z) heA
    dsimp [t] at hyt
    omega

private theorem mixed_six {U V : Finset ℤ} (h4 : U.card = 4) (h2 : V.card = 2)
    {r u v : ℤ} (hr : r = 1 ∨ r = 3) (hu : u = r ∨ u = r + 4)
    (hv : v = r ∨ v = r + 4) (hne : u ≠ v)
    (hU : ∀ x ∈ U, x % 8 = u) (hV : ∀ y ∈ V, y % 8 = v)
    (hsafe : ∀ x ∈ U, ∀ y ∈ V, y ≠ x - ∑ z ∈ U, z) :
    (U ∪ V).card = 6 ∧ Strong (U ∪ V) := by
  have hd : Disjoint U V := disjoint_left.mpr fun {x} hx hy =>
    hne ((hU _ hx).symm.trans (hV _ hy))
  have h6 : (U ∪ V).card = 6 := by rw [card_union_of_disjoint hd, h4, h2]
  have ha : ∀ x ∈ U ∪ V, x % 4 = r := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · have := hU _ hx
      omega
    · have := hV _ hx
      omega
  have hsumU := residue_eight (by omega) hU
  have hsumV := residue_eight (by omega) hV
  rw [h4] at hsumU
  rw [h2] at hsumV
  have cross (x : ℤ) (hx : x ∈ U) (y : ℤ) (hy : y ∈ V) :
      (∑ z ∈ U, z) + (∑ z ∈ V, z) ≠ x + y := by
    have hc : (V.erase y).card = 1 := by rw [card_erase_of_mem hy, h2]
    obtain ⟨w, hw⟩ := card_eq_one.mp hc
    have hwV : w ∈ V := mem_of_mem_erase (by rw [hw]; exact mem_singleton_self w)
    have hsum := add_sum_erase V (fun z => z) hy
    rw [hw, sum_singleton] at hsum
    intro he
    exact hsafe x hx w hwV (by omega)
  refine ⟨h6, ?_⟩
  by_contra hn
  obtain ⟨x, hx, y, hy, he⟩ := six_collision h6 hr ha hn
  rw [sum_union hd] at he
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · have hx' := hU x hx
    have hy' := hU y hy
    omega
  · exact cross x hx y hy he
  · exact cross y hy x hx (he.trans (Int.add_comm _ _))
  · have hx' := hV x hx
    have hy' := hV y hy
    omega

/-- Nine distinct integers in one odd class modulo four contain six whose
subset sums determine their cardinalities, including the empty subset. -/
theorem nine_six (A : Finset ℤ) (hc : 9 ≤ A.card)
    (r : ℤ) (hr : r = 1 ∨ r = 3) (ha : ∀ x ∈ A, x % 4 = r) :
    ∃ B ⊆ A, B.card = 6 ∧ Strong B := by
  have choose (X Y : Finset ℤ) (hX : X ⊆ A) (hY : Y ⊆ A)
      (u v : ℤ) (hu : u = r ∨ u = r + 4) (hv : v = r ∨ v = r + 4)
      (hne : u ≠ v) (hx : ∀ x ∈ X, x % 8 = u) (hy : ∀ y ∈ Y, y % 8 = v)
      (hle : Y.card ≤ X.card) (h9 : 9 ≤ X.card + Y.card) :
      ∃ B ⊆ A, B.card = 6 ∧ Strong B := by
    by_cases h6 : 6 ≤ X.card
    · obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq h6
      have hb := hB.trans hX
      have hm (x : ℤ) (h : x ∈ B) := hx x (hB h)
      refine ⟨B, hb, hcard, ?_⟩
      by_contra hn
      obtain ⟨x, h1, y, h2, he⟩ := six_collision hcard hr (fun z hz => ha z (hb hz)) hn
      have hsum := residue_eight (by omega) hm
      rw [hcard] at hsum
      have hx' := hm x h1
      have hy' := hm y h2
      omega
    · obtain ⟨U, hU, V, hV, h4, h2, hsafe⟩ := avoid_triples X Y (by omega) (by omega)
      exact ⟨U ∪ V, union_subset (hU.trans hX) (hV.trans hY),
        mixed_six h4 h2 hr hu hv hne (fun x h => hx x (hU h))
          (fun y h => hy y (hV h)) hsafe⟩
  let X := A.filter (fun x => x % 8 = r)
  let Y := A.filter (fun y => y % 8 = r + 4)
  have hX : X ⊆ A := filter_subset _ _
  have hY : Y ⊆ A := filter_subset _ _
  have hxy : A ⊆ X ∪ Y := by
    intro x hx
    have := ha x hx
    simp only [X, Y, mem_union, mem_filter, hx, true_and]
    omega
  have h9 := (hc.trans (card_le_card hxy)).trans (card_union_le X Y)
  have hx (x : ℤ) (h : x ∈ X) := (mem_filter.mp h).2
  have hy (y : ℤ) (h : y ∈ Y) := (mem_filter.mp h).2
  rcases le_total Y.card X.card with h | h
  · exact choose X Y hX hY r (r + 4) (.inl rfl) (.inr rfl) (by omega) hx hy h h9
  · exact choose Y X hY hX (r + 4) r (.inr rfl) (.inl rfl) (by omega) hy hx h (by omega)

#print axioms nine_six

end Erdos789
