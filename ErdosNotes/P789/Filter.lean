import ErdosNotes.P789.Signed

/-!
Each removal by the filter would create a collision of two nonempty
subsets of different sizes. We allow a collision between the empty set
and the entire nine-set, as required by the statement.
-/

set_option autoImplicit false

namespace Erdos789

/-- In a separating set, a nonempty proper subset cannot have sum zero.
Add the same unused element on both sides to obtain two nonempty sets. -/
theorem Separating.no_proper_zero {B S : Finset ℤ} (hb : Separating B)
    (h : S ⊆ B) (hn : S.Nonempty) (lt : S.card < B.card) (hz : ∑ x ∈ S, x = 0) : False := by
  obtain ⟨x, hx, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have he := hb (insert x S) (Finset.insert_subset_iff.mpr ⟨hx, h⟩) {x}
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    (Finset.insert_nonempty _ _) (by simp [Finset.sum_insert hout, hz])
  rw [Finset.card_insert_of_notMem hout, Finset.card_singleton] at he
  have := Finset.card_pos.mpr hn
  omega

/-- A forbidden entry would contradict separation. The stride makes
congruence of the two integer sums imply actual equality. -/
theorem permitted {B P : Finset ℤ} {d i : ℕ} {x : ℤ}
    (hsep : Separating B) (hsize : B.card = 9)
    (hp : P ⊆ B) (hd : Valid P d)
    (hx : x ∈ B) (hnew : x ∉ P) (bound : -70 ≤ x ∧ x ≤ 70) (hi : x = (i:ℤ) - 70) :
    (forbidden 631 d).testBit i = false := by
  by_contra hnbit
  have hbit : (forbidden 631 d).testBit i = true := by simpa using hnbit
  obtain ⟨j, hj, hjmod, hj10, hj1⟩ := forbidden_offsets hbit
  obtain ⟨U, hU, V, hV, hrep⟩ := hd _ hj
  dsimp only at hrep
  have hcard := Finset.card_le_card (show insert x P ⊆ B from Finset.insert_subset_iff.mpr ⟨hx, hp⟩)
  rw [Finset.card_insert_of_notMem hnew] at hcard
  have hs : (∑ a ∈ U, a) = x + ∑ a ∈ V, a := by omega
  have hv : x ∉ V := fun hv => hnew (hV hv)
  have he : (∑ a ∈ U, a) = ∑ a ∈ insert x V, a := by rwa [Finset.sum_insert hv]
  have hsub : insert x V ⊆ B := Finset.insert_subset_iff.mpr ⟨hx, hV.trans hp⟩
  have hcnt := Finset.card_insert_of_notMem hv
  by_cases hn : U.Nonempty
  · have := hsep U (hU.trans hp) (insert x V) hsub (Finset.insert_nonempty _ _) hn he
    omega
  · have hu : U = ∅ := by simpa using hn
    have hu0 : U.card = 0 := by simp [hu]
    have hvle := Finset.card_le_card hsub
    apply hsep.no_proper_zero hsub (Finset.insert_nonempty _ _) (by omega)
    rw [← he, hu]
    simp

/-- All entries of R occur in the candidate bitset. -/
def Covers (c : ℕ) (R : Finset ℤ) : Prop :=
  ∀ x ∈ R, ∃ i : ℕ, c.testBit i = true ∧ x = (i:ℤ) - 70

/-- All elements of B still to be selected survive the filter. -/
theorem trim_preserves {B P : Finset ℤ} {c d : ℕ}
    (hsep : Separating B) (hsize : B.card = 9) (hb : ∀ x ∈ B, -70 ≤ x ∧ x ≤ 70)
    (hp : P ⊆ B) (hd : Valid P d) (hc : Covers c (B \ P)) :
    Covers (trim 631 c d) (B \ P) := by
  intro x hx
  obtain ⟨i, hbit, hi⟩ := hc x hx
  obtain ⟨hxB, hxP⟩ := Finset.mem_sdiff.mp hx
  have hclear := permitted hsep hsize hp hd hxB hxP (hb _ hxB) hi
  refine ⟨i, ?_, hi⟩
  change (c ^^^ (c &&& forbidden 631 d)).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_and, hbit, hclear]
  rfl

end Erdos789
