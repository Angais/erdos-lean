import ErdosNotes.P789.Small.Soundness
import ErdosNotes.P789.Small.Certificate

/-!
A verified upper bound on the separating-subset threshold for all host
sizes up to 43. The exhibited host has a separating subset of size six.
No matching lower bound on the threshold is asserted here.
-/

set_option autoImplicit false

namespace Erdos789.Small

private theorem residue_sum (S : Finset ℤ) (h : ∀ x ∈ S, x % 7 = 1) :
    (∑ x ∈ S, x) % 7 = (S.card : ℤ) % 7 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := h x (Finset.mem_insert_self x S)
    have h2 := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    rw [Int.add_emod, h1, h2]
    omega

theorem separating_residue (B : Finset ℤ) (hcard : B.card ≤ 6)
    (h : ∀ x ∈ B, x % 7 = 1) : Separating B := by
  intro T ht S hs _ _ eq
  have a := (Finset.card_le_card ht).trans hcard
  have b := (Finset.card_le_card hs).trans hcard
  have c := residue_sum T (fun x hx => h x (ht hx))
  have d := residue_sum S (fun x hx => h x (hs hx))
  rw [eq] at c
  omega

/-- This particular host contains a separating six-set. -/
def six : List ℤ := [-27, -20, -6, 1, 8, 15]

theorem six_separating : six.toFinset.card = 6 ∧ Separating six.toFinset := by
  have hcard : six.toFinset.card = 6 :=
    (List.toFinset_card_of_nodup (show six.Nodup by decide +kernel)).trans rfl
  refine ⟨hcard, separating_residue _ hcard.le ?_⟩
  intro x hx
  have hr : ∀ a ∈ six, a % 7 = 1 := by decide +kernel
  exact hr _ (List.mem_toFinset.mp hx)

theorem host_six {host : List ℤ} (h : ∀ x ∈ six, x ∈ host) :
    ∃ B ⊆ host.toFinset, B.card = 6 ∧ Separating B :=
  ⟨six.toFinset, fun _ hx => List.mem_toFinset.mpr (h _ (List.mem_toFinset.mp hx)),
    six_separating⟩

theorem no_separating_seven :
    ∀ B ⊆ host.toFinset, B.card = 7 → Separating B → False :=
  root_obstruction verified

theorem sharp_for_host :
    host.toFinset.card = 43 ∧
    (∃ B ⊆ host.toFinset, B.card = 6 ∧ Separating B) ∧
    ∀ B ⊆ host.toFinset, Separating B → B.card ≤ 6 := by
  refine ⟨host_card, host_six (by decide +kernel), ?_⟩
  intro B hB hsep
  by_contra hgt
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show 7 ≤ B.card by omega)
  exact no_separating_seven S (hS.trans hB) hcard (hsep.mono hS)

theorem bound_43 {m : ℕ} (hm : m ≤ 43) : subsetSumThreshold m ≤ 6 :=
  threshold_le_of_obstruction (A := host.toFinset)
    (by rwa [host_card]) no_separating_seven

#print axioms bound_43
#print axioms sharp_for_host

end Erdos789.Small
