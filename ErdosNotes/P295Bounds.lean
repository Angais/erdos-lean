import ErdosNotes.P295
import ErdosNotes.P295Height

/-!
# Unrestricted length and consequences for optimal Egyptian fractions

The existence of a witness ensures the infimum of the attainable lengths
itself has a representation. No upper bound on the denominators is assumed.
-/

namespace Erdos295

theorem attained {N m : ℕ} (h : HasExpansion N m) : HasExpansion N (k N) :=
  Nat.sInf_mem (s := {j : ℕ | HasExpansion N j}) ⟨m, h⟩

theorem bounds_100 : 173 ≤ k 100 ∧ k 100 ≤ 180 := by
  obtain ⟨n, hl, hmono, hs⟩ := attained expansion_100
  exact ⟨length_100 n hl hmono hs, k_100_le⟩

/-- An optimal list exists, and all optimal lists have a large entry. -/
theorem optimal_1000 :
    HasExpansion 1000 (k 1000) ∧ k 1000 ≤ 1777 ∧
    ∀ n : Fin (k 1000) → ℕ, (∀ i, 1000 ≤ n i) → StrictMono n →
      (∑ i, (1 / n i : ℝ)) = 1 → ∃ i, 100000000000000 < n i :=
  ⟨attained expansion_1000, k_1000_le, fun n hl hmono hs =>
    forced_height_1000 n hl hmono hs (k_1000_le.trans (by decide))⟩

#print axioms bounds_100
#print axioms optimal_1000

end Erdos295
