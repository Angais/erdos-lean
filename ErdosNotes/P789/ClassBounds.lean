import ErdosNotes.P789.SixFour
import Mathlib.Data.List.Sublists

/-!
In a single odd class modulo four, six, nine and twelve terms are
optimal for guaranteeing strong subsets of sizes five, six and seven
respectively. The checks use ordinary kernel reduction.
-/

set_option autoImplicit false

namespace Erdos789.Linear
open Finset

def eleven : List ℤ := [-27, -23, -19, -11, -3, 1, 5, 9, 13, 17, 25]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def bad (B : List ℤ) : Prop :=
  (∃ U ∈ B.sublistsLen 4, U.sum = 0) ∨
    (∃ U ∈ B.sublistsLen 6, ∃ x ∈ U, U.sum = x + x)

private instance (B : List ℤ) : Decidable (bad B) := by unfold bad; infer_instance

private theorem join_check (T : List (List ℤ))
    (h : ∀ B ∈ T.take 15, bad B) (h' : ∀ B ∈ T.drop 15, bad B) :
    ∀ B ∈ T, bad B := by
  intro B hB
  rw [← List.take_append_drop 15 T, List.mem_append] at hB
  exact hB.elim (h B) (h' B)

private def selections := eleven.sublistsLen 7

private theorem part0 : ∀ B ∈ (selections.drop 0).take 15, bad B := by decide +kernel
private theorem part1 : ∀ B ∈ (selections.drop 15).take 15, bad B := by decide +kernel
private theorem part2 : ∀ B ∈ (selections.drop 30).take 15, bad B := by decide +kernel
private theorem part3 : ∀ B ∈ (selections.drop 45).take 15, bad B := by decide +kernel
private theorem part4 : ∀ B ∈ (selections.drop 60).take 15, bad B := by decide +kernel
private theorem part5 : ∀ B ∈ (selections.drop 75).take 15, bad B := by decide +kernel
private theorem part6 : ∀ B ∈ (selections.drop 90).take 15, bad B := by decide +kernel
private theorem part7 : ∀ B ∈ (selections.drop 105).take 15, bad B := by decide +kernel
private theorem part8 : ∀ B ∈ (selections.drop 120).take 15, bad B := by decide +kernel
private theorem part9 : ∀ B ∈ (selections.drop 135).take 15, bad B := by decide +kernel
private theorem part10 : ∀ B ∈ (selections.drop 150).take 15, bad B := by decide +kernel
private theorem part11 : ∀ B ∈ (selections.drop 165).take 15, bad B := by decide +kernel
private theorem part12 : ∀ B ∈ (selections.drop 180).take 15, bad B := by decide +kernel
private theorem part13 : ∀ B ∈ (selections.drop 195).take 15, bad B := by decide +kernel
private theorem part14 : ∀ B ∈ (selections.drop 210).take 15, bad B := by decide +kernel
private theorem part15 : ∀ B ∈ (selections.drop 225).take 15, bad B := by decide +kernel
private theorem part16 : ∀ B ∈ (selections.drop 240).take 15, bad B := by decide +kernel
private theorem part17 : ∀ B ∈ (selections.drop 255).take 15, bad B := by decide +kernel
private theorem part18 : ∀ B ∈ (selections.drop 270).take 15, bad B := by decide +kernel
private theorem part19 : ∀ B ∈ (selections.drop 285).take 15, bad B := by decide +kernel
private theorem part20 : ∀ B ∈ (selections.drop 300).take 15, bad B := by decide +kernel
private theorem part21 : ∀ B ∈ (selections.drop 315).take 15, bad B := by decide +kernel

private theorem eleven_check : ∀ B ∈ eleven.sublistsLen 7, bad B := by
  change ∀ B ∈ selections.drop 0, bad B
  refine join_check _ part0 ?_
  rw [List.drop_drop]
  refine join_check _ part1 ?_
  rw [List.drop_drop]
  refine join_check _ part2 ?_
  rw [List.drop_drop]
  refine join_check _ part3 ?_
  rw [List.drop_drop]
  refine join_check _ part4 ?_
  rw [List.drop_drop]
  refine join_check _ part5 ?_
  rw [List.drop_drop]
  refine join_check _ part6 ?_
  rw [List.drop_drop]
  refine join_check _ part7 ?_
  rw [List.drop_drop]
  refine join_check _ part8 ?_
  rw [List.drop_drop]
  refine join_check _ part9 ?_
  rw [List.drop_drop]
  refine join_check _ part10 ?_
  rw [List.drop_drop]
  refine join_check _ part11 ?_
  rw [List.drop_drop]
  refine join_check _ part12 ?_
  rw [List.drop_drop]
  refine join_check _ part13 ?_
  rw [List.drop_drop]
  refine join_check _ part14 ?_
  rw [List.drop_drop]
  refine join_check _ part15 ?_
  rw [List.drop_drop]
  refine join_check _ part16 ?_
  rw [List.drop_drop]
  refine join_check _ part17 ?_
  rw [List.drop_drop]
  refine join_check _ part18 ?_
  rw [List.drop_drop]
  refine join_check _ part19 ?_
  rw [List.drop_drop]
  refine join_check _ part20 ?_
  rw [List.drop_drop]
  refine join_check _ part21 ?_
  rw [List.drop_drop]
  decide +kernel

private theorem obstructs {L₀ : List ℤ} {k : ℕ} (hn : L₀.Nodup)
    (h : ∀ B ∈ L₀.sublistsLen k, bad B) :
    ∀ B ⊆ L₀.toFinset, B.card = k → ¬Strong B := by
  intro B hB hc hstrong
  let L := L₀.filter (fun x => x ∈ B)
  have hl : L.Sublist L₀ := List.filter_sublist
  have hn' := hn.sublist hl
  have he : L.toFinset = B := by
    ext x
    simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (hB h), h⟩⟩
  have hlen : L.length = k := (List.toFinset_card_of_nodup hn').symm.trans (he ▸ hc)
  rcases h L (List.mem_sublistsLen.mpr ⟨hl, hlen⟩) with
    ⟨U, hu, hz⟩ | ⟨U, hu, x, hx, hz⟩
  · obtain ⟨hu', h4⟩ := List.mem_sublistsLen.mp hu
    have hnu := hn'.sublist hu'
    have hUB : U.toFinset ⊆ B := by
      rw [← he]
      exact fun _ h => List.mem_toFinset.mpr (hu'.subset (List.mem_toFinset.mp h))
    have hj := hstrong U.toFinset hUB ∅ (empty_subset _) (by
      rw [List.sum_toFinset _ hnu, sum_empty]
      simpa using hz)
    rw [List.toFinset_card_of_nodup hnu, h4] at hj
    contradiction
  · obtain ⟨hu', h6⟩ := List.mem_sublistsLen.mp hu
    have hnu := hn'.sublist hu'
    have hxU := List.mem_toFinset.mpr hx
    have hUB : U.toFinset ⊆ B := by
      rw [← he]
      exact fun _ h => List.mem_toFinset.mpr (hu'.subset (List.mem_toFinset.mp h))
    have hsum : ∑ z ∈ U.toFinset, z = x + x := by
      rw [List.sum_toFinset _ hnu]
      simpa using hz
    rw [← sum_erase_add _ _ hxU] at hsum
    have hi := hstrong _ ((erase_subset x _).trans hUB) {x}
      (singleton_subset_iff.mpr (hUB hxU)) (by rw [sum_singleton]; omega)
    rw [card_erase_of_mem hxU, List.toFinset_card_of_nodup hnu, h6, card_singleton] at hi
    contradiction

def fiveTerms : List ℤ := [-7, -3, 1, 5, 9]
def eightTerms : List ℤ := [-15, -11, -7, -3, 1, 5, 9, 13]

theorem five_obstruction : fiveTerms.toFinset.card = 5 ∧
    (∀ x ∈ fiveTerms.toFinset, x % 4 = 1) ∧
    ∀ B ⊆ fiveTerms.toFinset, B.card = 5 → ¬Strong B := by
  have hn : fiveTerms.Nodup := by decide +kernel
  refine ⟨(List.toFinset_card_of_nodup hn).trans rfl, ?_, obstructs hn (by decide +kernel)⟩
  intro x hx
  have hm : ∀ x ∈ fiveTerms, x % 4 = 1 := by decide +kernel
  exact hm x (List.mem_toFinset.mp hx)

theorem eight_obstruction : eightTerms.toFinset.card = 8 ∧
    (∀ x ∈ eightTerms.toFinset, x % 4 = 1) ∧
    ∀ B ⊆ eightTerms.toFinset, B.card = 6 → ¬Strong B := by
  have hn : eightTerms.Nodup := by decide +kernel
  refine ⟨(List.toFinset_card_of_nodup hn).trans rfl, ?_, obstructs hn (by decide +kernel)⟩
  intro x hx
  have hm : ∀ x ∈ eightTerms, x % 4 = 1 := by decide +kernel
  exact hm x (List.mem_toFinset.mp hx)

theorem eleven_obstruction : eleven.toFinset.card = 11 ∧
    (∀ x ∈ eleven.toFinset, x % 4 = 1) ∧
    ∀ B ⊆ eleven.toFinset, B.card = 7 → ¬Strong B := by
  have hn : eleven.Nodup := by decide +kernel
  refine ⟨(List.toFinset_card_of_nodup hn).trans rfl, ?_, obstructs hn eleven_check⟩
  intro x hx
  have hm : ∀ x ∈ eleven, x % 4 = 1 := by decide +kernel
  exact hm x (List.mem_toFinset.mp hx)

#print axioms five_obstruction
#print axioms eight_obstruction
#print axioms eleven_obstruction

end Erdos789.Linear
