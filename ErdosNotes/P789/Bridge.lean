import ErdosNotes.P789.Soundness
import ErdosNotes.P789.Control

/-!
Derive the bound in the language of Formal Conjectures from the root
Boolean. We also check the size of the host and a separating eight-set
inside it. This latter control pertains only to the constructed host.
-/

set_option autoImplicit false

namespace Erdos789

theorem host_nodup : host.Nodup := by decide +kernel

theorem host_card : host.toFinset.card = 78 :=
  (List.toFinset_card_of_nodup host_nodup).trans rfl

theorem host_check : ∀ x ∈ host, (-70 ≤ x ∧ x ≤ 70) ∧
    (x = 0 ∨ root.cand.testBit (x + 70).toNat = true) := by
  decide +kernel

theorem host_control : ∃ B ⊆ host.toFinset, B.card = 8 ∧ Separating B :=
  host_eight (by decide +kernel)

/-- Zero is omitted from the root candidate mask. A separating nine-set
cannot contain it, since the singleton {0} would be a proper zero sum. -/
theorem root_obstruction (h : root.done 631 70 = true) :
    ∀ B ⊆ host.toFinset, B.card = 9 → Separating B → False := by
  intro B hB hn hsep
  have hh (x : ℤ) (hx : x ∈ B) := host_check x (List.mem_toFinset.mp (hB hx))
  apply scan_sound hsep hn (fun x hx => (hh x hx).1) h (P := ∅)
    (Finset.empty_subset _) rfl (by decide) initial_valid
  intro x hx
  have hb := (Finset.mem_sdiff.mp hx).1
  obtain ⟨hl, hbit⟩ := hh _ hb
  rcases hbit with he | hbit
  · subst x
    exact False.elim (hsep.no_proper_zero (Finset.singleton_subset_iff.mpr hb)
      (Finset.singleton_nonempty _) (by simp [hn]) (by simp))
  · exact ⟨_, hbit, by omega⟩

end Erdos789
