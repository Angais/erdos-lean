import ErdosNotes.P1087.FiniteTable

namespace D9

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem orders_nodup : orders.Nodup := by
  apply List.Nodup.of_map (fun p : Equiv.Perm (Fin 5) =>
    (p 0).val + 5*((p 1).val + 5*((p 2).val + 5*((p 3).val + 5*(p 4).val))))
  decide +kernel

theorem orders_all : orders.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup orders_nodup, orders_len, Fintype.card_perm, Fintype.card_fin]
  rfl

private noncomputable def testTable (g : Fin 5 → Fin 5 → Bool) : ℤ :=
  (orders.map (fun p => gapG (fun i j => g (p i) (p j)))).sum

-- The empty graph is a tight case of the local inequality.
example : testTable (fun _ _ => false) = 0 := by decide +kernel

-- One edge gives strict positive slack.
example : testTable (fun i j => decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) = 27217920 := by
  decide +kernel

-- The K₅ exclusion is essential.
example : testTable (fun i j => decide (i ≠ j)) = -61440000000 := by decide +kernel

end D9
