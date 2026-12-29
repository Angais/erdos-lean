import ErdosNotes.P789.SixFour
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Collisions in one odd residue class modulo four

In a set of size five or six, equal sums of different cardinalities
must differ in cardinality by four. Replacing the larger subset by its
complement gives a representation of the total by one or two terms.
-/

set_option autoImplicit false

namespace Erdos789
open Finset

theorem residue_four {A : Finset ℤ} {r : ℤ} (hr : r = 1 ∨ r = 3)
    (ha : ∀ x ∈ A, x % 4 = r) :
    (∑ z ∈ A, z) % 4 = ((A.card : ℤ) * r) % 4 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx]
    have h1 := ha x (mem_insert_self x A)
    have h2 := ih (fun y hy => ha y (mem_insert_of_mem hy))
    rw [Int.add_emod, h1, h2]
    rcases hr with rfl | rfl <;> omega

private theorem small_collision {B : Finset ℤ} (hc : B.card ≤ 6) {r : ℤ}
    (hr : r = 1 ∨ r = 3) (ha : ∀ x ∈ B, x % 4 = r) (h : ¬Strong B) :
    ∃ U ⊆ B, ∃ V ⊆ B, U.card + V.card + 4 = B.card ∧
      ∑ z ∈ B, z = (∑ z ∈ U, z) + ∑ z ∈ V, z := by
  unfold Strong at h
  push Not at h
  obtain ⟨T, ht, S, hs, he, hne⟩ := h
  have htb := card_le_card ht
  have hsb := card_le_card hs
  have ht' := (card_le_card ht).trans hc
  have hs' := (card_le_card hs).trans hc
  have hT := residue_four hr (fun x hx => ha x (ht hx))
  have hS := residue_four hr (fun x hx => ha x (hs hx))
  rw [he] at hT
  have hd : T.card = S.card + 4 ∨ S.card = T.card + 4 := by
    rcases hr with rfl | rfl <;> omega
  rcases hd with hd | hd
  · refine ⟨B \ T, sdiff_subset, S, hs, ?_, ?_⟩
    · rw [card_sdiff_of_subset ht]
      omega
    · rw [← he]
      exact (sum_sdiff ht).symm
  · refine ⟨B \ S, sdiff_subset, T, ht, ?_, ?_⟩
    · rw [card_sdiff_of_subset hs]
      omega
    · rw [he]
      exact (sum_sdiff hs).symm

private theorem one_term {B U : Finset ℤ} (hu : U ⊆ B) (hc : U.card = 1) :
    ∃ x ∈ B, ∑ z ∈ U, z = x := by
  obtain ⟨x, rfl⟩ := card_eq_one.mp hc
  exact ⟨x, hu (mem_singleton_self x), sum_singleton _ _⟩

private theorem two_terms {B U : Finset ℤ} (hu : U ⊆ B) (hc : U.card = 2) :
    ∃ x ∈ B, ∃ y ∈ B, ∑ z ∈ U, z = x + y := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hc
  exact ⟨x, hu (by simp), y, hu (by simp), by simp [hxy]⟩

theorem six_collision {B : Finset ℤ} (hc : B.card = 6) {r : ℤ}
    (hr : r = 1 ∨ r = 3) (ha : ∀ x ∈ B, x % 4 = r) (h : ¬Strong B) :
    ∃ x ∈ B, ∃ y ∈ B, ∑ z ∈ B, z = x + y := by
  obtain ⟨U, hu, V, hv, hc', he⟩ := small_collision hc.le hr ha h
  have ht : U.card = 0 ∨ V.card = 0 ∨ (U.card = 1 ∧ V.card = 1) := by omega
  rcases ht with ht | ht | ⟨htu, htv⟩
  · obtain ⟨x, hx, y, hy, hv'⟩ := two_terms hv (by omega)
    rw [card_eq_zero.mp ht, sum_empty, zero_add, hv'] at he
    exact ⟨x, hx, y, hy, he⟩
  · obtain ⟨x, hx, y, hy, hu'⟩ := two_terms hu (by omega)
    rw [card_eq_zero.mp ht, sum_empty, add_zero, hu'] at he
    exact ⟨x, hx, y, hy, he⟩
  · obtain ⟨x, hx, hu'⟩ := one_term hu htu
    obtain ⟨y, hy, hv'⟩ := one_term hv htv
    exact ⟨x, hx, y, hy, by rw [he, hu', hv']⟩

private theorem five_collision {B : Finset ℤ} (hc : B.card = 5) {r : ℤ}
    (hr : r = 1 ∨ r = 3) (ha : ∀ x ∈ B, x % 4 = r) (h : ¬Strong B) :
    ∃ x ∈ B, ∑ z ∈ B, z = x := by
  obtain ⟨U, hu, V, hv, hc', he⟩ := small_collision (by omega) hr ha h
  have ht : U.card = 0 ∨ V.card = 0 := by omega
  rcases ht with ht | ht
  · obtain ⟨x, hx, hv'⟩ := one_term hv (by omega)
    rw [card_eq_zero.mp ht, sum_empty, zero_add, hv'] at he
    exact ⟨x, hx, he⟩
  · obtain ⟨x, hx, hu'⟩ := one_term hu (by omega)
    rw [card_eq_zero.mp ht, sum_empty, add_zero, hu'] at he
    exact ⟨x, hx, he⟩

/-- Among six integers in one odd class modulo four some five are strong.
Otherwise reflection in half the total permutes the six elements. Summing
that permutation forces total zero, excluded by the residues. -/
theorem six_five (A : Finset ℤ) (hc : 6 ≤ A.card)
    (r : ℤ) (hr : r = 1 ∨ r = 3) (ha : ∀ x ∈ A, x % 4 = r) :
    ∃ B ⊆ A, B.card = 5 ∧ Strong B := by
  obtain ⟨P, hp, hpc⟩ := exists_subset_card_eq hc
  by_contra h
  let T := ∑ x ∈ P, x
  let f := fun x => T - x
  have hf : Function.Injective f := by
    intro x y he
    dsimp [f] at he
    omega
  have hsub : P.image f ⊆ P := by
    refine image_subset_iff.mpr ?_
    intro x hx
    have hu : P.erase x ⊆ A := (erase_subset _ _).trans hp
    have hc' : (P.erase x).card = 5 := by rw [card_erase_of_mem hx, hpc]
    have hn : ¬ Strong (P.erase x) := fun hs => h ⟨_, hu, hc', hs⟩
    obtain ⟨y, hy, he⟩ := five_collision hc' hr (fun z hz => ha z (hu hz)) hn
    have hsum : (∑ z ∈ P.erase x, z) + x = T := sum_erase_add P (fun z => z) hx
    have hxy : f x = y := by dsimp [f]; omega
    exact hxy.symm ▸ mem_of_mem_erase hy
  have him : P.image f = P := eq_of_subset_of_card_le hsub
    (card_image_of_injective _ hf).ge
  have hsum : (∑ z ∈ P.image f, z) = T := by rw [him]
  rw [sum_image hf.injOn] at hsum
  dsimp [f] at hsum
  rw [sum_sub_distrib, sum_const, hpc, nsmul_eq_mul] at hsum
  have hmul : (∑ z ∈ P, z) = T := rfl
  have hm := residue_four (A := P) hr (fun z hz => ha z (hp hz))
  rw [hpc, hmul] at hm
  rcases hr with rfl | rfl <;> omega

end Erdos789
