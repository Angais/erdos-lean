import ErdosNotes.P789.Bridge
import ErdosNotes.P789.Certificate

/-!
A finite upper bound on the separating-subset threshold in Erdős problem 789.
The growth rate remains open.
-/

set_option autoImplicit false

namespace Erdos789

theorem no_separating_nine :
    ∀ B ⊆ host.toFinset, B.card = 9 → Separating B → False :=
  root_obstruction verified

theorem bound_78 {m : ℕ} (hm : m ≤ 78) : subsetSumThreshold m ≤ 8 :=
  list_threshold_le host_nodup hm no_separating_nine

theorem sharp_for_host :
    host.toFinset.card = 78 ∧
    (∃ B ⊆ host.toFinset, B.card = 8 ∧ Separating B) ∧
    ∀ B ⊆ host.toFinset, Separating B → B.card ≤ 8 := by
  refine ⟨host_card, host_control, ?_⟩
  intro B hB hsep
  by_contra hgt
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show 9 ≤ B.card by omega)
  exact no_separating_nine S (hS.trans hB) hcard (hsep.mono hS)

#print axioms bound_78
#print axioms sharp_for_host

end Erdos789
