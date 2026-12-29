import ErdosNotes.P789.Middle.Soundness
import ErdosNotes.P789.Middle.Certificate

/-!
A verified upper bound on the separating-subset threshold for all host
sizes up to 59. The exhibited host has a separating subset of size seven.
The host comes from the earlier work of backlands420, cited in Core.
-/

set_option autoImplicit false

namespace Erdos789.Middle

private theorem residue_sum (S : Finset ℤ) (h : ∀ x ∈ S, x % 8 = 3) :
    (∑ x ∈ S, x) % 8 = (3 * (S.card : ℤ)) % 8 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := h x (Finset.mem_insert_self x S)
    have h2 := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    rw [Int.add_emod, h1, h2]
    omega

theorem separating_residue (B : Finset ℤ) (hcard : B.card ≤ 7)
    (h : ∀ x ∈ B, x % 8 = 3) : Separating B := by
  intro T ht S hs _ _ eq
  have a := (Finset.card_le_card ht).trans hcard
  have b := (Finset.card_le_card hs).trans hcard
  have c := residue_sum T (fun x hx => h x (ht hx))
  have d := residue_sum S (fun x hx => h x (hs hx))
  rw [eq] at c
  omega

/-- This particular host contains a separating seven-set. -/
def seven : List ℤ := [-21, -13, -5, 3, 11, 35, 43]

theorem seven_separating : seven.toFinset.card = 7 ∧ Separating seven.toFinset := by
  have hcard : seven.toFinset.card = 7 :=
    (List.toFinset_card_of_nodup (show seven.Nodup by decide +kernel)).trans rfl
  refine ⟨hcard, separating_residue _ hcard.le ?_⟩
  intro x hx
  have hr : ∀ a ∈ seven, a % 8 = 3 := by decide +kernel
  exact hr _ (List.mem_toFinset.mp hx)

theorem host_seven {host : List ℤ} (h : ∀ x ∈ seven, x ∈ host) :
    ∃ B ⊆ host.toFinset, B.card = 7 ∧ Separating B :=
  ⟨seven.toFinset, fun _ hx => List.mem_toFinset.mpr (h _ (List.mem_toFinset.mp hx)),
    seven_separating⟩

theorem no_separating_eight :
    ∀ B ⊆ host.toFinset, B.card = 8 → Separating B → False :=
  root_obstruction verified

theorem sharp_for_host :
    host.toFinset.card = 59 ∧
    (∃ B ⊆ host.toFinset, B.card = 7 ∧ Separating B) ∧
    ∀ B ⊆ host.toFinset, Separating B → B.card ≤ 7 := by
  refine ⟨host_card, host_seven (by decide +kernel), ?_⟩
  intro B hB hsep
  by_contra hgt
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show 8 ≤ B.card by omega)
  exact no_separating_eight S (hS.trans hB) hcard (hsep.mono hS)

theorem bound_59 {m : ℕ} (hm : m ≤ 59) : subsetSumThreshold m ≤ 7 :=
  threshold_le_of_obstruction (A := host.toFinset)
    (by rwa [host_card]) no_separating_eight

#print axioms bound_59
#print axioms sharp_for_host

end Erdos789.Middle
