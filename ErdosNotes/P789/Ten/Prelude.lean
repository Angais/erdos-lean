import ErdosNotes.P789.TenPositive

/-!
# Constraints on a mixed counterexample

Write x 0 through x 4 for the positive even terms in increasing order
and x 5 through x 9 for the positive odd terms in increasing order.
The following are exactly the clauses used in the arithmetic proof.
-/

set_option autoImplicit false

namespace Erdos789.Ten
open Finset

theorem ordered {x : ℕ → ℤ} (h : OddEvenBad x) :
    0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3 ∧ x 3 < x 4 ∧
    0 < x 5 ∧ x 5 < x 6 ∧ x 6 < x 7 ∧ x 7 < x 8 ∧ x 8 < x 9 := by
  obtain ⟨hp, _, _, he, ho, _, _⟩ := h
  exact ⟨hp 0 (by decide), he 0 (by decide) 1 (by decide) (by decide),
    he 1 (by decide) 2 (by decide) (by decide), he 2 (by decide) 3 (by decide) (by decide),
    he 3 (by decide) 4 (by decide) (by decide), hp 5 (by decide),
    ho 5 (by decide) (by decide) 6 (by decide) (by decide),
    ho 6 (by decide) (by decide) 7 (by decide) (by decide),
    ho 7 (by decide) (by decide) 8 (by decide) (by decide),
    ho 8 (by decide) (by decide) 9 (by decide) (by decide)⟩

private theorem mem_range_image (x : ℕ → ℤ) {n i : ℕ} (h : i < n) :
    x i ∈ (range n).image x :=
  mem_image.mpr ⟨i, mem_range.mpr h, rfl⟩

theorem four_even {x : ℕ → ℤ} (h : OddEvenBad x) (a b c d : ℕ)
    (hi : a < b ∧ b < c ∧ c < d ∧ d < 5) :
    x a + x b = x c ∨ x a + x b = x d ∨ x a + x c = x d ∨
    x b + x c = x d ∨ x a + x b + x c = x d := by
  obtain ⟨hp, _, _, he, _, h4, _⟩ := h
  have hab := he a (by omega) b (by omega) (by omega)
  have hbc := he b (by omega) c (by omega) (by omega)
  have hcd := he c (by omega) d (by omega) (by omega)
  apply four_positive (hp a (by omega)) hab hbc hcd
  apply h4
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_range_image _ (by omega), mem_range_image _ (by omega),
      mem_range_image _ (by omega), mem_range_image _ (by omega)⟩
  · have hnot : x a ∉ ({x b,x c,x d} : Finset ℤ) := by simp; omega
    rw [card_insert_of_notMem hnot,
      card_triple_eq_three_iff.mpr ⟨hbc.ne, (hbc.trans hcd).ne, hcd.ne⟩]

private theorem five_card (a b c d e : ℤ)
    (hab : a < b) (hcd : c < d) (hde : d < e)
    (ha : a ≠ c ∧ a ≠ d ∧ a ≠ e) (hb : b ≠ c ∧ b ≠ d ∧ b ≠ e) :
    ({a,b,c,d,e} : Finset ℤ).card = 5 := by
  have hna : a ∉ ({b,c,d,e} : Finset ℤ) := by simp; omega
  have hnb : b ∉ ({c,d,e} : Finset ℤ) := by simp; omega
  rw [card_insert_of_notMem hna, card_insert_of_notMem hnb,
    card_triple_eq_three_iff.mpr ⟨hcd.ne, (hcd.trans hde).ne, hde.ne⟩]

theorem five_odd {x : ℕ → ℤ} (h : OddEvenBad x) :
    x 5 + x 6 + x 7 = x 8 ∨ x 5 + x 6 + x 7 = x 9 ∨ x 5 + x 6 + x 8 = x 9 ∨
    x 5 + x 7 + x 8 = x 9 ∨ x 6 + x 7 + x 8 = x 9 := by
  obtain ⟨_, _, _, _, _, hp, h56, h67, h78, h89⟩ := ordered h
  obtain ⟨_, _, ho, _, _, _, h5⟩ := h
  apply five_positive_odd hp h56 h67 h78 h89 (ho _ (by decide) (by decide))
    (ho _ (by decide) (by decide)) (ho _ (by decide) (by decide))
    (ho _ (by decide) (by decide)) (ho _ (by decide) (by decide))
  apply h5
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_range_image _ (by decide), mem_range_image _ (by decide),
      mem_range_image _ (by decide), mem_range_image _ (by decide), mem_range_image _ (by decide)⟩
  · exact five_card _ _ _ _ _ h56 h78 h89 (by omega) (by omega)

theorem mixed {x : ℕ → ℤ} (h : OddEvenBad x) (a b p q r : ℕ)
    (hi : a < b ∧ b < 5 ∧ 5 ≤ p ∧ p < q ∧ q < r ∧ r < 10) :
    x q - x p = x a ∨ x q - x p = x b ∨ x q - x p = x a + x b ∨
    x p + x q = x a ∨ x p + x q = x b ∨ x p + x q = x b - x a ∨
    x r - x p = x a ∨ x r - x p = x b ∨ x r - x p = x a + x b ∨
    x p + x r = x a ∨ x p + x r = x b ∨ x p + x r = x b - x a ∨
    x r - x q = x a ∨ x r - x q = x b ∨ x r - x q = x a + x b ∨
    x q + x r = x a ∨ x q + x r = x b ∨ x q + x r = x b - x a := by
  obtain ⟨hp, he, ho, hle, hlo, _, h5⟩ := h
  have hab := hle a (by omega) b (by omega) (by omega)
  have hpq := hlo p (by omega) (by omega) q (by omega) (by omega)
  have hqr := hlo q (by omega) (by omega) r (by omega) (by omega)
  have hea := he a (by omega)
  have heb := he b (by omega)
  have hop := ho p (by omega) (by omega)
  have hoq := ho q (by omega) (by omega)
  have hor := ho r (by omega) (by omega)
  apply mixed_two (hp a (by omega)) hab (hp p (by omega)) hpq hqr hea heb hop hoq hor
  apply h5
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_range_image _ (by omega), mem_range_image _ (by omega),
      mem_range_image _ (by omega), mem_range_image _ (by omega), mem_range_image _ (by omega)⟩
  · exact five_card _ _ _ _ _ hab hpq hqr (by omega) (by omega)

end Erdos789.Ten
