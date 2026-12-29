import Erdos1085.BandCommon

/-!
# Counting a rectangular support pattern

Take a collection of rows S and positions T. Each position occurs in at
most four rows. Suppose that any one, two or three rows together use
at least as many positions as their number.

Let P consist of the positions used by singleton rows, and put Q = T ∖ P.
Count each entry three times, each entry in Q once more, and give each
singleton row four extra units. Every row receives at least seven units:
a doubleton row must use a position in Q. The total is at most 16 |T|,
since singleton rows occupy distinct positions of P.
-/

set_option autoImplicit false
open scoped Finset Classical
namespace Erdos1085

/-- A position used by a singleton supports just one singleton. -/
private theorem singleton_prefix {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (R : ι → κ → Prop)
    (hsmall : ∀ X ⊆ S, #X ≤ 3 → ∀ Y : Finset κ,
      (∀ i ∈ X, ∀ j ∈ T, R i j → j ∈ Y) → #X ≤ #Y) :
    #{i ∈ S | #(T.filter (R i)) = 1} ≤
      #{j ∈ T | ∃ i ∈ S, T.filter (R i) = {j}} := by
  let row (i : ι) := T.filter (R i)
  let P := T.filter (fun j => ∃ i ∈ S, row i = {j})
  let J := S.filter (fun i => #(row i) = 1)
  have sm : ∀ X ⊆ S, #X ≤ 3 → ∀ Y : Finset κ, (∀ i ∈ X, row i ⊆ Y) → #X ≤ #Y :=
    fun X hs hx Y hy => hsmall X hs hx Y
      (fun i hi j hj hr => hy i hi (Finset.mem_filter.mpr ⟨hj, hr⟩))
  have hone : #J ≤ #P := by
    have hex : ∀ i : J, ∃ j : P, row i = {j.val} := by
      intro i
      obtain ⟨his, hi⟩ := Finset.mem_filter.mp i.property
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hi
      have hjT : j ∈ T := (Finset.mem_filter.mp
        (show j ∈ row i by rw [hj]; simp)).1
      exact ⟨⟨j, Finset.mem_filter.mpr ⟨hjT, i.val, his, hj⟩⟩, hj⟩
    choose f hf using hex
    apply Finset.card_le_card_of_injective (f := f)
    intro i k heq
    apply Subtype.ext
    by_contra hne
    have hk : row k = {(f i).val} := by rw [heq, hf k]
    have hiS := (Finset.mem_filter.mp i.property).1
    have hkS := (Finset.mem_filter.mp k.property).1
    have h := sm {i.val, k.val} (by simp [Finset.insert_subset_iff, hiS, hkS])
      (by rw [Finset.card_pair hne]; decide) {(f i).val} (by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact (hf i).subset
        · rw [Finset.mem_singleton.mp ha]
          exact hk.subset)
    rw [Finset.card_pair hne, Finset.card_singleton] at h
    omega
  exact hone

/-- Count singleton supports and use the column size bound for general L. -/
theorem count_prefix_global {ι κ : Type*} {L : ℕ} (_hL : 4 ≤ L)
    (S : Finset ι) (T : Finset κ) (R : ι → κ → Prop)
    (hcol : ∀ j ∈ T, #{i ∈ S | R i j} < L)
    (hsmall : ∀ X ⊆ S, #X ≤ 3 → ∀ Y : Finset κ,
      (∀ i ∈ X, ∀ j ∈ T, R i j → j ∈ Y) → #X ≤ #Y) :
    2 * #S ≤ L * #T := by
  let row (i : ι) := T.filter (R i)
  let J := S.filter (fun i => #(row i) = 1)
  have hone : #J ≤ #T := (singleton_prefix S T R hsmall).trans
    (Finset.card_le_card (Finset.filter_subset _ _))
  have hrows : 2 * #S ≤ (∑ i ∈ S, #(row i)) + #J := by
    calc
      _ = ∑ _i ∈ S, (2 : ℕ) := by simp [mul_comm]
      _ ≤ _ := by
        unfold J
        rw [Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        have h : 1 ≤ #(row i) := by
          have hp := hsmall {i} (by simp [hi]) (by simp) (row i) (by
            intro a ha j hj hr
            rw [Finset.mem_singleton.mp ha] at hr
            exact Finset.mem_filter.mpr ⟨hj, hr⟩)
          simpa using hp
        split_ifs <;> omega
  have hcols : (∑ i ∈ S, #(row i)) + #T ≤ L * #T := by
    have hc : (∑ i ∈ S, #(row i)) = ∑ j ∈ T, #{i ∈ S | R i j} := by
      simp only [row, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hc]
    calc
      _ = ∑ j ∈ T, (#{i ∈ S | R i j} + 1) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ _j ∈ T, L := Finset.sum_le_sum fun j hj => hcol j hj
      _ = _ := by simp [mul_comm]
  omega

/-- Count a family of sparse rows with the stated small-set condition. -/
theorem second_count_prefix {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (R : ι → κ → Prop)
    (hcol : ∀ j ∈ T, #{i ∈ S | R i j} ≤ 4)
    (hsmall : ∀ X ⊆ S, #X ≤ 3 → ∀ Y : Finset κ,
      (∀ i ∈ X, ∀ j ∈ T, R i j → j ∈ Y) → #X ≤ #Y) :
    7 * #S ≤ 16 * #T := by
  let row (i : ι) := T.filter (R i)
  let P := T.filter (fun j => ∃ i ∈ S, row i = {j})
  let Q := T \ P
  let J := S.filter (fun i => #(row i) = 1)
  have hsub : P ⊆ T := Finset.filter_subset _ _
  have hsize : #Q + #P = #T := Finset.card_sdiff_add_card_eq_card hsub
  have sm : ∀ X ⊆ S, #X ≤ 3 → ∀ Y : Finset κ, (∀ i ∈ X, row i ⊆ Y) → #X ≤ #Y :=
    fun X hs hx Y hy => hsmall X hs hx Y
      (fun i hi j hj hr => hy i hi (Finset.mem_filter.mpr ⟨hj, hr⟩))
  have hone : #J ≤ #P := singleton_prefix S T R hsmall
  have htwo : ∀ i ∈ S, #(row i) = 2 → 1 ≤ #(Q.filter (R i)) := by
    intro i hi hsize
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hsize
    have ha : a ∈ row i := by simp [hs]
    have hb : b ∈ row i := by simp [hs]
    have hq : ∀ x ∈ row i, x ∉ P → 1 ≤ #(Q.filter (R i)) := by
      intro x hx hn
      obtain ⟨hxt, hxr⟩ := Finset.mem_filter.mp hx
      exact Finset.card_pos.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxt, hn⟩, hxr⟩⟩
    by_cases hap : a ∈ P
    · by_cases hbp : b ∈ P
      · obtain ⟨u, huS, hu⟩ := (Finset.mem_filter.mp hap).2
        obtain ⟨v, hvS, hv⟩ := (Finset.mem_filter.mp hbp).2
        have hiu : i ≠ u := by
          intro h
          rw [h, hu, Finset.card_singleton] at hsize
          omega
        have hiv : i ≠ v := by
          intro h
          rw [h, hv, Finset.card_singleton] at hsize
          omega
        have huv : u ≠ v := by
          intro h
          rw [h, hv] at hu
          exact hab (Finset.singleton_inj.mp hu.symm)
        have hc : #({i,u,v} : Finset ι) = 3 :=
          Finset.card_triple_eq_three_iff.mpr ⟨hiu, hiv, huv⟩
        have h := sm {i,u,v} (by simp [Finset.insert_subset_iff, hi, huS, hvS]) hc.le {a,b} (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [hs, hu, hv])
        rw [hc, Finset.card_pair hab] at h
        omega
      · exact hq b hb hbp
    · exact hq a ha hap
  have hrows :
      7 * #S ≤ 3 * (∑ i ∈ S, #(row i)) + (∑ i ∈ S, #(Q.filter (R i))) + 4 * #J := by
    calc
      _ = ∑ _i ∈ S, (7 : ℕ) := by simp [mul_comm]
      _ ≤ _ := by
        unfold J
        rw [Finset.card_filter, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        have h : 1 ≤ #(row i) := by
          simpa using sm {i} (by simp [hi]) (by simp) (row i) (by simp)
        have h' := htwo i hi
        split_ifs <;> omega
  have htotal : ∀ U ⊆ T, (∑ i ∈ S, #(U.filter (R i))) ≤ 4 * #U := by
    intro U hU
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j ∈ U, (4 : ℕ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← Finset.card_filter]
        exact hcol j (hU hj)
      _ = _ := by simp [mul_comm]
  have hall : (∑ i ∈ S, #(row i)) ≤ 4 * #T := htotal T (Finset.Subset.refl _)
  have hq := htotal Q Finset.sdiff_subset
  omega

end Erdos1085
