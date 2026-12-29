import Erdos1085.HighCapDefs

/-!
# A capped degree for the sparse matrix count

A position occupied by a singleton can only be joined to positions
outside the occupied set. Each possible pair supports at most one
such doubleton, by independence of any three columns. Consequently
if any position saturates the cap, the overall number of singleton
columns must be small.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High
open Erdos1085.SecondRow

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {B : Finset ι}

theorem cap_occupied_degree (hfree : Free M B) {i : ι} (hi : i ∈ occupied M B) :
    a M B i ≤ #(B \ occupied M B) := by
  obtain ⟨hiB,j,hj⟩ := Finset.mem_filter.mp hi
  let D := (doubles M B).filter fun k => M i k ≠ 0
  let U := B \ occupied M B
  have he : ∀ k : D, ∃ l : U, col M B k ⊆ {i,l.val} := by
    intro k
    obtain ⟨hkd,hik⟩ := Finset.mem_filter.mp k.property
    obtain ⟨l,hl,hlk⟩ := double_touch hfree hkd
    have hil : i ≠ l := fun e => (Finset.mem_sdiff.mp hl).2 (e ▸ hi)
    have hsub : ({i,l} : Finset ι) ⊆ col M B k :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨hiB,hik⟩)
        (Finset.singleton_subset_iff.mpr hlk)
    exact ⟨⟨l,hl⟩,(Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_pair hil]
      exact (Finset.mem_filter.mp hkd).2.le)).symm.subset⟩
  choose f hf using he
  have hjn : ∀ k : D, j ≠ k.val := by
    intro k h
    have hk : #(col M B k) = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp k.property).1).2
    rw [← h, hj, Finset.card_singleton] at hk
    omega
  apply Finset.card_le_card_of_injective (f := f)
  intro k l heq
  apply Subtype.ext
  by_contra hne
  have hc : #({j,k.val,l.val} : Finset ι) = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨hjn k, hjn l, hne⟩
  have hs := support_le (Y := {i,(f k).val}) hfree hc.le (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hj]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    · exact hf k
    · rw [heq]
      exact hf l)
  have := Finset.card_le_two (a := i) (b := (f k).val)
  omega

/-- A singleton active at a retained row has that row as its support. -/
theorem cap_supported_here {i j : ι} (hi : i ∈ B) (hj : j ∈ singles M B)
    (hij : M i j ≠ 0) : col M B j = {i} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hi,hij⟩)
  · rw [Finset.card_singleton]
    exact (Finset.mem_filter.mp hj).2.le

/-- Two singletons with the same support would be dependent. -/
theorem cap_single_bound (hfree : Free M B) {i : ι} (hi : i ∈ B) :
    singleAt M B i ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro j hj k hk
  by_contra hne
  obtain ⟨hjs,hij⟩ := Finset.mem_filter.mp hj
  obtain ⟨hks,hik⟩ := Finset.mem_filter.mp hk
  have hc := support_le (X := {j,k}) (Y := {i}) hfree (by simp [hne]) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (cap_supported_here hi hjs hij).subset
    · rw [Finset.mem_singleton.mp hx]
      exact (cap_supported_here hi hks hik).subset)
  rw [Finset.card_pair hne, Finset.card_singleton] at hc
  omega

omit [Fintype ι] in
theorem cap_incidence_total (M : Matrix ι ι ℝ) (B J : Finset ι) (m : ℕ)
    (hs : ∀ j ∈ J, #(col M B j) = m) :
    (∑ i ∈ B, #{j ∈ J | M i j ≠ 0}) = m * #J := by
  calc
    _ = ∑ j ∈ J, #(col M B j) := by
      simp only [col, Finset.card_filter]
      rw [Finset.sum_comm]
    _ = ∑ _j ∈ J, m := Finset.sum_congr rfl hs
    _ = _ := by simp [mul_comm]

variable {L : ℕ}

/-- The two kinds of columns are disjoint, and the total number of
active columns at each row is at most L. -/
private theorem ordinary_bound (hrow : ∀ i, #(row M i) ≤ L) (B : Finset ι) (i : ι) :
    a M B i + singleAt M B i ≤ L := by
  let D := (doubles M B).filter fun j => M i j ≠ 0
  let S := (singles M B).filter fun j => M i j ≠ 0
  have hd : Disjoint D S := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj').1).2
    omega
  change #D + #S ≤ L
  rw [← Finset.card_union_of_disjoint hd]
  have hD : D ⊆ row M i := Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hS : S ⊆ row M i := Finset.filter_subset_filter _ (Finset.subset_univ _)
  exact (Finset.card_le_card (Finset.union_subset hD hS)).trans (hrow i)

/-- Capping can only occur if one occupied position sees L-1 doubletons.
At least L-1 positions are then unoccupied. -/
private theorem saturation (hfree : Free M B) (hrow : ∀ i, #(row M i) ≤ L)
    {i : ι} (hi : i ∈ B) (hs : L < a M B i + 2 * singleAt M B i) :
    L + #(singles M B) ≤ #B + 1 := by
  have h1 := cap_single_bound hfree hi
  have h2 := ordinary_bound hrow B i
  have hpos : 0 < singleAt M B i := by omega
  unfold singleAt at hpos
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨hjs,hij⟩ := Finset.mem_filter.mp hj
  have occ : i ∈ occupied M B :=
    Finset.mem_filter.mpr ⟨hi, j, cap_supported_here hi hjs hij⟩
  have ha := cap_occupied_degree hfree occ
  have hb := singleton_bound hfree
  have hc := Finset.card_sdiff_add_card_eq_card
    (show occupied M B ⊆ B from Finset.filter_subset _ _)
  omega

/-- The total capped deficit differs from the uncapped count by at most
the available slack in the singleton estimate. -/
theorem high_cap (hfree : Free M B) (hrow : ∀ i, #(row M i) ≤ L)
    (hp : 2 * #(singles M B) ≤ #B + 9) (hr : 2 * #B ≤ 3 * L + 4) :
    let p := #(singles M B)
    let q := #(doubles M B)
    let F := ∑ i ∈ B, (L - cap M B L i)
    L * #B ≤ F + 2*q + 2*p ∧ F + 2*q + 4*p ≤ L * #B + #B + 9 := by
  let p := #(singles M B)
  let q := #(doubles M B)
  let F := ∑ i ∈ B, (L - cap M B L i)
  let C := ∑ i ∈ B, cap M B L i
  have hs : (∑ i ∈ B, singleAt M B i) = p := by
    simpa only [one_mul, singleAt, p] using cap_incidence_total M B (singles M B) 1
      (fun _ hj => (Finset.mem_filter.mp hj).2)
  have hd : (∑ i ∈ B, a M B i) = 2*q :=
    cap_incidence_total M B (doubles M B) 2 (fun _ hj => (Finset.mem_filter.mp hj).2)
  have he : F+C = L * #B := by
    unfold F C
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ B, L := Finset.sum_congr rfl fun _ _ =>
        Nat.sub_add_cancel (min_le_left _ _)
      _ = _ := by simp [mul_comm]
  have hu : C ≤ 2*q + 2*p := by
    rw [← hd, ← hs, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => min_le_right _ _
  have hl : 2*q + p ≤ C := by
    rw [← hd, ← hs, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      le_min (ordinary_bound hrow B i) (by omega)
  change L * #B ≤ F + 2*q + 2*p ∧ F + 2*q + 4*p ≤ L * #B + #B + 9
  refine ⟨by omega, ?_⟩
  by_cases h : ∀ i ∈ B, a M B i + 2 * singleAt M B i ≤ L
  · have hc : 2*q + 2*p ≤ C := by
      rw [← hd, ← hs, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i hi => le_min (h i hi) le_rfl
    omega
  · push Not at h
    obtain ⟨i,hi,hsat⟩ := h
    have := saturation hfree hrow hi hsat
    omega

/-- Count the incidences at occupied positions more tightly. Each
occupied position has at most r-p doubletons, where r is the number of
positions and p is the number of singletons. Consequently 2q, the number
of doubleton incidences, is at most (L+p)(r-p). -/
theorem mixed_double_bound (hfree : Free M B) (hrow : ∀ i, #(row M i) ≤ L) :
    let p := #(singles M B)
    let q := #(doubles M B)
    2*q + p*(L+p) ≤ L * #B + p * #B := by
  let p := #(singles M B)
  let q := #(doubles M B)
  have hs : (∑ i ∈ B, singleAt M B i) = p := by
    simpa only [one_mul, singleAt, p] using cap_incidence_total M B (singles M B) 1
      (fun _ hj => (Finset.mem_filter.mp hj).2)
  have hd : (∑ i ∈ B, a M B i) = 2*q :=
    cap_incidence_total M B (doubles M B) 2 (fun _ hj => (Finset.mem_filter.mp hj).2)
  have h : ∀ i ∈ B, a M B i + singleAt M B i * (L+p) ≤ L + singleAt M B i * #B := by
    intro i hi
    have h1 := cap_single_bound hfree hi
    rcases Nat.eq_zero_or_pos (singleAt M B i) with hzero | hpos
    · have h2 := ordinary_bound hrow B i
      simpa only [hzero, add_zero, zero_mul] using h2
    have hone : singleAt M B i = 1 := by omega
    unfold singleAt at hpos
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
    obtain ⟨hjs,hij⟩ := Finset.mem_filter.mp hj
    have occ : i ∈ occupied M B :=
      Finset.mem_filter.mpr ⟨hi, j, cap_supported_here hi hjs hij⟩
    have ha := cap_occupied_degree hfree occ
    have hb := singleton_bound hfree
    have hc := Finset.card_sdiff_add_card_eq_card
      (show occupied M B ⊆ B from Finset.filter_subset _ _)
    rw [hone, one_mul, one_mul]
    omega
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_const, smul_eq_mul, hs, hd, Nat.mul_comm #B L] at hh
  exact hh

#print axioms high_cap
#print axioms mixed_double_bound

end Erdos1085.High
