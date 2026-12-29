import ErdosNotes.P789.Threshold

set_option autoImplicit false

namespace Erdos789

private theorem residue_sum (S : Finset ℤ) (h : ∀ x ∈ S, x % 9 = 1) :
    (∑ x ∈ S, x) % 9 = (S.card : ℤ) % 9 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := h x (Finset.mem_insert_self x S)
    have h2 := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    rw [Int.add_emod, h1, h2]
    omega

theorem separating_residue (B : Finset ℤ) (hcard : B.card ≤ 8)
    (h : ∀ x ∈ B, x % 9 = 1) : Separating B := by
  intro T ht S hs _ _ eq
  have a := (Finset.card_le_card ht).trans hcard
  have b := (Finset.card_le_card hs).trans hcard
  have c := residue_sum T (fun x hx => h x (ht hx))
  have d := residue_sum S (fun x hx => h x (hs hx))
  rw [eq] at c
  omega

/-- This particular host contains a separating eight-set. -/
def eight : List ℤ := [-44, -35, -17, -8, 1, 10, 19, 28]

theorem eight_separating : eight.toFinset.card = 8 ∧ Separating eight.toFinset := by
  have hcard : eight.toFinset.card = 8 :=
    (List.toFinset_card_of_nodup (show eight.Nodup by decide +kernel)).trans rfl
  refine ⟨hcard, separating_residue _ hcard.le ?_⟩
  intro x hx
  have hr : ∀ a ∈ eight, a % 9 = 1 := by decide +kernel
  exact hr _ (List.mem_toFinset.mp hx)

theorem host_eight {host : List ℤ} (h : ∀ x ∈ eight, x ∈ host) :
    ∃ B ⊆ host.toFinset, B.card = 8 ∧ Separating B :=
  ⟨eight.toFinset, fun _ hx => List.mem_toFinset.mpr (h _ (List.mem_toFinset.mp hx)),
    eight_separating⟩

end Erdos789
