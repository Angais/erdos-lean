import Erdos1085.BandCommon

/-!
# Counting short columns in a row restriction

Assume every three or fewer columns remain independent on a set B of
rows. Singleton columns occupy distinct rows. Every column with support
of size two uses at least one row not occupied by a singleton, since
otherwise three columns would be supported on just two rows.
-/

set_option autoImplicit false
open scoped Finset Classical
namespace Erdos1085

variable {ι : Type*} [Fintype ι]

namespace SecondRow

/-- Independence on the retained rows, phrased in terms of coefficients. -/
def Free (M : Matrix ι ι ℝ) (B : Finset ι) : Prop :=
  ∀ X : Finset ι, #X ≤ 3 → ∀ x : ι → ℝ, (∀ i ∈ B, ∑ j, M i j * x j = 0) →
    (∀ j, j ∉ X → x j = 0) → x = 0

/-- Support of column j on rows B. -/
noncomputable def col (M : Matrix ι ι ℝ) (B : Finset ι) (j : ι) :=
  B.filter (fun i => M i j ≠ 0)

/-- Support of row i, including the diagonal. -/
noncomputable def row (M : Matrix ι ι ℝ) (i : ι) : Finset ι :=
  {j : ι | M i j ≠ 0}

noncomputable def singles (M : Matrix ι ι ℝ) (B : Finset ι) : Finset ι :=
  {j : ι | #(col M B j) = 1}

noncomputable def doubles (M : Matrix ι ι ℝ) (B : Finset ι) : Finset ι :=
  {j : ι | #(col M B j) = 2}

/-- Rows occupied by a singleton column. -/
noncomputable def occupied (M : Matrix ι ι ℝ) (B : Finset ι) : Finset ι :=
  B.filter (fun i => ∃ j, col M B j = {i})

variable {M : Matrix ι ι ℝ} {B : Finset ι}

/-- The union of the supports of at most three columns has at least as
many elements as the number of columns. -/
lemma support_le (hfree : Free M B) {X Y : Finset ι} (hX : #X ≤ 3)
    (hs : ∀ j ∈ X, col M B j ⊆ Y) : #X ≤ #Y := by
  let embed : (X → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x j => if hj : j ∈ X then x ⟨j, hj⟩ else 0
      map_add' := by
        intro x y
        ext j
        by_cases hj : j ∈ X <;> simp [hj]
      map_smul' := by
        intro c x
        ext j
        by_cases hj : j ∈ X <;> simp [hj] }
  let ρ : (X → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun x i => M.mulVecLin (embed x) i
      map_add' := by intro x y; ext i; simp only [map_add, Pi.add_apply]
      map_smul' := by intro c x; ext i; simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hu : ∀ j ∉ X, embed x j = 0 := by
      intro j hj
      simp [embed, hj]
    have hz : embed x = 0 := by
      refine hfree X hX (embed x) ?_ hu
      intro i hi
      by_cases hy : i ∈ Y
      · exact congrFun hx ⟨i, hy⟩
      · apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j ∈ X
        · have hm : M i j = 0 := by
            by_contra hn
            exact hy (hs j hj (Finset.mem_filter.mpr ⟨hi, hn⟩))
          rw [hm, zero_mul]
        · rw [hu j hj, mul_zero]
    ext j
    simpa [embed, j.property] using congrFun hz j.val
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

lemma col_pos (hfree : Free M B) (j : ι) : 1 ≤ #(col M B j) := by
  simpa using support_le (X := {j}) (Y := col M B j) hfree (by simp) (by simp)

lemma singleton_bound (hfree : Free M B) : #(singles M B) ≤ #(occupied M B) := by
  have he : ∀ j : singles M B, ∃ i : occupied M B, col M B j = {i.val} := by
    intro j
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp j.property).2
    have hib : i ∈ B := (Finset.mem_filter.mp
      (show i ∈ col M B j from hi.symm ▸ Finset.mem_singleton_self _)).1
    exact ⟨⟨i, Finset.mem_filter.mpr ⟨hib, j.val, hi⟩⟩, hi⟩
  choose f hf using he
  apply Finset.card_le_card_of_injective (f := f)
  intro j k hjk
  apply Subtype.ext
  by_contra hne
  have hk : col M B k = {(f j).val} := by rw [hjk, hf k]
  have h := support_le (X := {j.val, k.val}) (Y := {(f j).val}) hfree
    (by rw [Finset.card_pair hne]; decide) (by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (hf j).subset
      · rw [Finset.mem_singleton.mp ha]
        exact hk.subset)
  rw [Finset.card_pair hne, Finset.card_singleton] at h
  omega

/-- Any two support positions of a doubleton include an unoccupied row. -/
lemma double_touch (hfree : Free M B) {j : ι} (hj : j ∈ doubles M B) :
    ∃ i ∈ B \ occupied M B, i ∈ col M B j := by
  have hsize := (Finset.mem_filter.mp hj).2
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hsize
  have ha : a ∈ col M B j := by simp [hs]
  have hb : b ∈ col M B j := by simp [hs]
  by_cases ha' : a ∈ occupied M B
  · by_cases hb' : b ∈ occupied M B
    · obtain ⟨u, hu⟩ := (Finset.mem_filter.mp ha').2
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hb').2
      have hju : j ≠ u := by
        intro h
        rw [h, hu, Finset.card_singleton] at hsize
        omega
      have hjv : j ≠ v := by
        intro h
        rw [h, hv, Finset.card_singleton] at hsize
        omega
      have huv : u ≠ v := by
        intro h
        rw [h, hv] at hu
        exact hab (Finset.singleton_inj.mp hu.symm)
      have hc : #({j,u,v} : Finset ι) = 3 :=
        Finset.card_triple_eq_three_iff.mpr ⟨hju, hjv, huv⟩
      have h := support_le (X := {j,u,v}) (Y := {a,b}) hfree hc.le (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [hs, hu, hv])
      rw [hc, Finset.card_pair hab] at h
      omega
    · exact ⟨b, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hb).1, hb'⟩, hb⟩
  · exact ⟨a, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ha).1, ha'⟩, ha⟩

lemma row_size (hdiag : ∀ i, M i i = 1) (i : ι) :
    #(row M i) = #{j : ι | adjM M i j} + 1 := by
  have he : row M i = insert i ({j : ι | adjM M i j} : Finset ι) := by
    ext j
    by_cases h : i = j
    · subst j
      simp [row, hdiag]
    · rw [Finset.mem_insert, or_iff_right (Ne.symm h)]
      exact ⟨fun hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h,
        (Finset.mem_filter.mp hm).2⟩,
        fun hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hm).2.2⟩⟩
  rw [he, Finset.card_insert_of_notMem]
  exact fun h => (Finset.mem_filter.mp h).2.1 rfl

lemma double_bound {L : ℕ} (hfree : Free M B) (hdiag : ∀ i, M i i = 1)
    (hdegree : ∀ i, #{j : ι | adjM M i j} < L) :
    #(doubles M B) ≤ L * #(B \ occupied M B) := by
  let T := B \ occupied M B
  calc
    #(doubles M B) = ∑ j ∈ doubles M B, (1 : ℕ) := by simp
    _ ≤ ∑ j ∈ doubles M B, ∑ i ∈ T, (if M i j ≠ 0 then 1 else 0 : ℕ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨i, hi, hic⟩ := double_touch hfree hj
      have hn := (Finset.mem_filter.mp hic).2
      exact (show 1 ≤ (if M i j ≠ 0 then 1 else 0 : ℕ) by simp [hn]).trans
        (Finset.single_le_sum (f := fun i => if M i j ≠ 0 then 1 else 0)
          (fun _ _ => Nat.zero_le _) hi)
    _ ≤ ∑ _i ∈ T, L := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      have hc : #(row M i) ≤ L := by rw [row_size hdiag]; have := hdegree i; omega
      rw [← Finset.card_filter]
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hc
    _ = _ := by simp [T, mul_comm]

lemma col_sums (hfree : Free M B) :
    2 * Fintype.card ι ≤ (∑ j, #(col M B j)) + #(singles M B) ∧
    3 * Fintype.card ι ≤ (∑ j, #(col M B j)) + 2 * #(singles M B) + #(doubles M B) := by
  have hp := col_pos hfree
  constructor
  · calc
      2 * Fintype.card ι = ∑ _j : ι, (2 : ℕ) := by simp [mul_comm]
      _ ≤ _ := by
        unfold singles
        rw [Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have := hp j
        split_ifs <;> omega
  · calc
      3 * Fintype.card ι = ∑ _j : ι, (3 : ℕ) := by simp [mul_comm]
      _ ≤ _ := by
        unfold singles doubles
        rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have := hp j
        split_ifs <;> omega

lemma sum_eq {L : ℕ} (B : Finset ι) (hdiag : ∀ i, M i i = 1)
    (hdegree : ∀ i, #{j : ι | adjM M i j} < L) :
    (∑ j, #(col M B j)) + (∑ i ∈ B, (L - 1 - #{j : ι | adjM M i j})) = L * #B := by
  have hex : (∑ j, #(col M B j)) = ∑ i ∈ B, #(row M i) := by
    simp only [col, row, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hex, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ B, L := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [row_size hdiag]
      have := hdegree i
      omega
    _ = _ := by simp [mul_comm]

end SecondRow

open SecondRow in
/-- Count singleton and doubleton columns of a row restriction preserving
independence on sets of size at most three. The weight records the unused
positions relative to the row capacity L. -/
theorem count_global {M : Matrix ι ι ℝ} (B : Finset ι) {L : ℕ} (hL : 4 ≤ L)
    (hdiag : ∀ i, M i i = 1) (hdegree : ∀ i, #{j : ι | adjM M i j} < L)
    (hshort : ∀ X : Finset ι, #X ≤ 3 → ∀ x : ι → ℝ, (∀ i ∈ B, ∑ j, M i j * x j = 0) →
      (∀ j, j ∉ X → x j = 0) → x = 0) :
    (2 * L - 1) * Fintype.card ι + (L - 1) * (∑ i ∈ B, (L - 1 - #{j : ι | adjM M i j}))
      ≤ L^2 * #B := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 4 := ⟨L - 4, by omega⟩
  have hfree : Free M B := hshort
  have h1 := singleton_bound hfree
  have h2 := double_bound hfree hdiag hdegree
  obtain ⟨h3, h4⟩ := col_sums hfree
  have h5 := sum_eq B hdiag hdegree
  have h6 := Finset.card_sdiff_add_card_eq_card
    (show occupied M B ⊆ B from Finset.filter_subset _ _)
  have ha := Nat.mul_le_mul_left (l + 4) h1
  have hb := Nat.mul_le_mul_left (l + 2) h3
  have hc := congrArg (fun x => (l + 3) * x) h5
  have hd := congrArg (fun x => (l + 4) * x) h6
  rw [show 2 * (l + 4) - 1 = 2 * l + 7 by omega]
  nth_rw 1 [show l + 4 - 1 = l + 3 by omega]
  linarith only [ha, hb, hc, hd, h2, h4]

/-- At most four neighbours per row. -/
theorem second_count {M : Matrix ι ι ℝ} (B : Finset ι)
    (hdiag : ∀ i, M i i = 1) (hdegree : ∀ i, #{j : ι | adjM M i j} ≤ 4)
    (hshort : ∀ X : Finset ι, #X ≤ 3 → ∀ x : ι → ℝ, (∀ i ∈ B, ∑ j, M i j * x j = 0) →
      (∀ j, j ∉ X → x j = 0) → x = 0) :
    9 * Fintype.card ι + 4 * (∑ i ∈ B, (4 - #{j : ι | adjM M i j})) ≤ 25 * #B :=
  count_global B (L := 5) (by decide) hdiag (fun i => Nat.lt_succ_iff.mpr (hdegree i)) hshort

end Erdos1085
