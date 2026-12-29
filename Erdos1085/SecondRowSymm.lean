import Erdos1085.SecondRowCount

/-!
# Reserving one entry in every unoccupied row

For symmetric matrices, each row not occupied by a singleton can
reserve one of its nonzero entries without leaving any doubleton
unaccounted for. This improves the row budget from L to L - 1.
-/

set_option autoImplicit false
open scoped Finset Classical
namespace Erdos1085

variable {ι : Type*} [Fintype ι]

namespace SecondRow

variable {M : Matrix ι ι ℝ} {B : Finset ι}

/-- Charge a doubleton to its unoccupied support rows. Skip the diagonal
when its other support position is unoccupied as well. -/
def charge (M : Matrix ι ι ℝ) (B : Finset ι) (i j : ι) : Prop :=
  j ∈ doubles M B ∧ i ∈ col M B j ∧
    (i = j → ∀ k ∈ col M B j, k ≠ i → k ∈ occupied M B)

lemma charge_exists (hfree : Free M B) {j : ι} (hj : j ∈ doubles M B) :
    ∃ i ∈ B \ occupied M B, charge M B i j := by
  obtain ⟨i, hi, hij⟩ := double_touch hfree hj
  by_cases h : i = j → ∀ k ∈ col M B j, k ≠ i → k ∈ occupied M B
  · exact ⟨i, hi, hj, hij, h⟩
  push Not at h
  obtain ⟨he, k, hk, hne, hko⟩ := h
  subst j
  exact ⟨k, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hk).1, hko⟩, hj, hk,
    fun h => (hne h).elim⟩

/-- If the diagonal is charged, the other entry in that column
corresponds by symmetry to an uncharged position in the row. -/
lemma spare_entry (hfree : Free M B) (hdiag : ∀ i, M i i = 1)
    (hsymm : ∀ i j, M i j = M j i) {i : ι} (hi : i ∈ B) :
    ∃ k ∈ row M i, ¬ charge M B i k := by
  by_cases hd : charge M B i i
  · have hsize := (Finset.mem_filter.mp hd.1).2
    obtain ⟨k, hk, hki⟩ := Finset.exists_mem_ne (s := col M B i) (by omega) i
    obtain ⟨hkB, hkiM⟩ := Finset.mem_filter.mp hk
    have hikM : M i k ≠ 0 := by rwa [hsymm]
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hikM⟩, ?_⟩
    intro hcharge
    have hsizek := (Finset.mem_filter.mp hcharge.1).2
    have hc : #({i,k} : Finset ι) = 2 := Finset.card_pair hki.symm
    have hci : col M B i = {i,k} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by omega)
      exact Finset.insert_subset_iff.mpr ⟨hd.2.1, Finset.singleton_subset_iff.mpr hk⟩
    have hck : col M B k = {i,k} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by omega)
      exact Finset.insert_subset_iff.mpr ⟨hcharge.2.1,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hkB, by simp [hdiag]⟩)⟩
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp (hd.2.2 rfl k hk hki)).2
    have hiu : i ≠ u := by
      intro h
      rw [h, hu, Finset.card_singleton] at hsize
      omega
    have hku : k ≠ u := by
      intro h
      rw [h, hu, Finset.card_singleton] at hsizek
      omega
    have htr : #({i,k,u} : Finset ι) = 3 :=
      Finset.card_triple_eq_three_iff.mpr ⟨hki.symm, hiu, hku⟩
    have h := support_le (X := {i,k,u}) (Y := {i,k}) hfree htr.le (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hci, hck, hu])
    omega
  · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hdiag]⟩, hd⟩

lemma double_symm {L : ℕ} (hfree : Free M B) (hdiag : ∀ i, M i i = 1)
    (hsymm : ∀ i j, M i j = M j i) (hdegree : ∀ i, #{j : ι | adjM M i j} < L) :
    #(doubles M B) ≤ (L - 1) * #(B \ occupied M B) := by
  let T := B \ occupied M B
  calc
    #(doubles M B) = ∑ j ∈ doubles M B, (1 : ℕ) := by simp
    _ ≤ ∑ j ∈ doubles M B, ∑ i ∈ T, (if charge M B i j then 1 else 0 : ℕ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨i, hi, hic⟩ := charge_exists hfree hj
      exact (show 1 ≤ (if charge M B i j then 1 else 0 : ℕ) by simp [hic]).trans
        (Finset.single_le_sum (f := fun i => if charge M B i j then 1 else 0)
          (fun _ _ => Nat.zero_le _) hi)
    _ ≤ ∑ _i ∈ T, (L - 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.card_filter]
      have hc : #(row M i) ≤ L := by rw [row_size hdiag]; have := hdegree i; omega
      obtain ⟨k, hk, hn⟩ := spare_entry hfree hdiag hsymm (Finset.mem_sdiff.mp hi).1
      have hs : (doubles M B).filter (charge M B i) ⊆ row M i := by
        intro j hj
        have h := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h.2.1).2⟩
      have ht := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
        ⟨k, hk, fun h => hn (Finset.mem_filter.mp h).2⟩)
      exact Nat.le_sub_one_of_lt (ht.trans_le hc)
    _ = _ := by simp [T, mul_comm]

lemma col_sum_bonus (hfree : Free M B) (hlarge : ∃ j, 3 ≤ #(col M B j)) :
    2 * Fintype.card ι + 1 ≤ (∑ j, #(col M B j)) + #(singles M B) := by
  have hp := col_pos hfree
  obtain ⟨k,hk⟩ := hlarge
  change 2 * Fintype.card ι < (∑ j, #(col M B j)) + #(singles M B)
  unfold singles
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    2 * Fintype.card ι = ∑ _j : ι, (2 : ℕ) := by simp [mul_comm]
    _ < _ := by
      refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ _, ?_⟩
      · intro j _
        have := hp j
        split_ifs <;> omega
      · omega

/-- The extra contribution b in the first support bound is worth
(L - 3)b in the final estimate. -/
lemma count_symm_aux {L b : ℕ} (hL : 4 ≤ L)
    (hdiag : ∀ i, M i i = 1) (hsymm : ∀ i j, M i j = M j i)
    (hdegree : ∀ i, #{j : ι | adjM M i j} < L) (hfree : Free M B)
    (hbonus : 2 * Fintype.card ι + b ≤ (∑ j, #(col M B j)) + #(singles M B)) :
    (2 * L - 3) * Fintype.card ι + (L - 2) * (∑ i ∈ B, (L - 1 - #{j : ι | adjM M i j}))
      + (L - 3) * b ≤ (L^2 - L - 1) * #B := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 4 := ⟨L - 4, by omega⟩
  have h1 := singleton_bound hfree
  have h2 := double_symm hfree hdiag hsymm hdegree
  have h4 := (col_sums hfree).2
  have h5 := sum_eq B hdiag hdegree
  have h6 := Finset.card_sdiff_add_card_eq_card
    (show occupied M B ⊆ B from Finset.filter_subset _ _)
  have ha := Nat.mul_le_mul_left (l + 3) h1
  have hb := Nat.mul_le_mul_left (l + 1) hbonus
  have hc := congrArg (fun x => (l + 2) * x) h5
  have hd := congrArg (fun x => (l + 3) * x) h6
  rw [show 2 * (l + 4) - 3 = 2 * l + 5 by omega, show l + 4 - 2 = l + 2 by omega,
    show l + 4 - 3 = l + 1 by omega,
    show (l + 4)^2 - (l + 4) - 1 = l^2 + 7*l + 11 by
      have : (l+4)^2 = l^2 + 8*l + 16 := by ring
      omega]
  rw [show l + 4 - 1 = l + 3 by omega] at h2
  linarith only [ha, hb, hc, hd, h2, h4]

end SecondRow

open SecondRow in
theorem count_global_symm {M : Matrix ι ι ℝ} (B : Finset ι) {L : ℕ} (hL : 4 ≤ L)
    (hdiag : ∀ i, M i i = 1) (hsymm : ∀ i j, M i j = M j i)
    (hdegree : ∀ i, #{j : ι | adjM M i j} < L)
    (hshort : ∀ X : Finset ι, #X ≤ 3 → ∀ x : ι → ℝ, (∀ i ∈ B, ∑ j, M i j * x j = 0) →
      (∀ j, j ∉ X → x j = 0) → x = 0) :
    (2 * L - 3) * Fintype.card ι + (L - 2) * (∑ i ∈ B, (L - 1 - #{j : ι | adjM M i j}))
      ≤ (L^2 - L - 1) * #B := by
  simpa only [mul_zero, add_zero] using count_symm_aux (B := B) (b := 0)
    hL hdiag hsymm hdegree hshort (by simpa only [add_zero] using (col_sums hshort).1)

theorem second_count_symm {M : Matrix ι ι ℝ} (B : Finset ι)
    (hdiag : ∀ i, M i i = 1) (hsymm : ∀ i j, M i j = M j i)
    (hdegree : ∀ i, #{j : ι | adjM M i j} ≤ 4)
    (hshort : ∀ X : Finset ι, #X ≤ 3 → ∀ x : ι → ℝ, (∀ i ∈ B, ∑ j, M i j * x j = 0) →
      (∀ j, j ∉ X → x j = 0) → x = 0) :
    7 * Fintype.card ι + 3 * (∑ i ∈ B, (4 - #{j : ι | adjM M i j})) ≤ 19 * #B :=
  count_global_symm B (L := 5) (by decide) hdiag hsymm (fun i => Nat.lt_succ_iff.mpr (hdegree i)) hshort

open SecondRow in
theorem second_count_large {M : Matrix ι ι ℝ} (B : Finset ι)
    (hdiag : ∀ i, M i i = 1) (hsymm : ∀ i j, M i j = M j i)
    (hdegree : ∀ i, #{j : ι | adjM M i j} ≤ 4)
    (hshort : ∀ X : Finset ι, #X ≤ 3 → ∀ x : ι → ℝ, (∀ i ∈ B, ∑ j, M i j * x j = 0) →
      (∀ j, j ∉ X → x j = 0) → x = 0)
    (hlarge : ∃ j, 3 ≤ #{i ∈ B | M i j ≠ 0}) :
    7 * Fintype.card ι + 3 * (∑ i ∈ B, (4 - #{j : ι | adjM M i j})) + 2 ≤ 19 * #B :=
  count_symm_aux (B := B) (L := 5) (b := 1) (by decide) hdiag hsymm
    (fun i => Nat.lt_succ_iff.mpr (hdegree i)) hshort (col_sum_bonus hshort hlarge)

#print axioms count_global
#print axioms second_count
#print axioms count_global_symm
#print axioms second_count_symm
#print axioms second_count_large

end Erdos1085
