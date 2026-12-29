import ErdosNotes.P789.Linear
import ErdosNotes.P789.Parity
import Mathlib.Data.Finset.Sort

/-!
A collision among seven elements of one odd residue class modulo four
reduces, after cancellation, to four terms summing to zero or five
terms summing to a sixth term.
-/

set_option autoImplicit false

namespace Erdos789.Linear
open Finset

private theorem seven_collision {B : Finset ℤ} (hc : B.card = 7)
    {r : ℤ} (hr : r = 1 ∨ r = 3) (ha : ∀ x ∈ B, x % 4 = r) (h : ¬Strong B) :
    (∃ U ⊆ B, U.card = 4 ∧ ∑ z ∈ U, z = 0) ∨
    (∃ U ⊆ B, U.card = 6 ∧ ∃ x ∈ U, ∑ z ∈ U, z = x + x) := by
  unfold Strong at h
  push Not at h
  obtain ⟨T, ht, S, hs, he, hne⟩ := h
  have ht' := (card_le_card ht).trans hc.le
  have hs' := (card_le_card hs).trans hc.le
  have hT := residue_four hr (fun x hx => ha x (ht hx))
  have hS := residue_four hr (fun x hx => ha x (hs hx))
  rw [he] at hT
  have hd : T.card = S.card + 4 ∨ S.card = T.card + 4 := by
    rcases hr with rfl | rfl <;> omega
  suffices ∃ U ⊆ B, ∃ V ⊆ B, Disjoint U V ∧ U.card = V.card + 4 ∧
      ∑ z ∈ U, z = ∑ z ∈ V, z by
    obtain ⟨U, hu, V, hv, hdis, hcard, hsum⟩ := this
    have huV := union_subset hu hv
    have hb := card_le_card huV
    rw [card_union_of_disjoint hdis] at hb
    have : V.card = 0 ∨ V.card = 1 := by omega
    rcases this with hz | ho
    · rw [card_eq_zero.mp hz, sum_empty] at hsum
      exact .inl ⟨U, hu, by omega, hsum⟩
    · obtain ⟨x, hx⟩ := card_eq_one.mp ho
      refine .inr ⟨U ∪ V, huV, by rw [card_union_of_disjoint hdis]; omega,
        x, mem_union_right _ (by simp [hx]), ?_⟩
      rw [sum_union hdis, hsum, hx, sum_singleton]
  have hdis : Disjoint (T \ S) (S \ T) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact (mem_sdiff.mp hz).2 (mem_sdiff.mp hz').1
  have hcnt := card_sdiff_add_card_inter T S
  have hcns := card_sdiff_add_card_inter S T
  rw [inter_comm S T] at hcns
  have htq : T \ S = T \ (T ∩ S) := by ext; simp
  have hsq : S \ T = S \ (T ∩ S) := by ext; simp
  have hsum : ∑ z ∈ T \ S, z = ∑ z ∈ S \ T, z := by
    rw [htq, hsq, sum_sdiff_eq_sub inter_subset_left,
      sum_sdiff_eq_sub inter_subset_right, he]
  rcases hd with hd | hd
  · exact ⟨T \ S, sdiff_subset.trans ht, S \ T, sdiff_subset.trans hs,
      hdis, by omega, hsum⟩
  · exact ⟨S \ T, sdiff_subset.trans hs, T \ S, sdiff_subset.trans ht,
      hdis.symm, by omega, hsum.symm⟩

private theorem lift_sublist (x : ℕ → ℤ) (l : List ℕ) (hn : (l.map x).Nodup)
    (U : Finset ℤ) (hu : U ⊆ (l.map x).toFinset) :
    ∃ t : List ℕ, t.Sublist l ∧ t.length = U.card ∧
      (t.map x).toFinset = U ∧ (t.map x).sum = ∑ z ∈ U, z := by
  let t := l.filter (fun i => x i ∈ U)
  have ht : t.Sublist l := List.filter_sublist
  have hn' : (t.map x).Nodup := hn.sublist (ht.map x)
  have he : (t.map x).toFinset = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      exact of_decide_eq_true (List.mem_filter.mp hi).2
    · intro hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hu hz))
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨i, List.mem_filter.mpr ⟨hi, decide_eq_true hz⟩, rfl⟩)
  refine ⟨t, ht, ?_, he, ?_⟩
  · rw [← he, List.toFinset_card_of_nodup hn', List.length_map]
  · rw [← he, List.sum_toFinset _ hn']
    simp [Function.comp_def]

theorem sevenForms_fail (x : ℕ → ℤ) (l : List ℕ) (hn : l.Nodup)
    (hc : l.length = 7) (hm : ∀ i ∈ l, i < 12)
    (hx : ∀ i < 12, ∀ j < 12, i < j → x i < x j)
    (r : ℤ) (hr : r = 1 ∨ r = 3) (ha : ∀ i < 12, x i % 4 = r)
    (bad : ¬Strong (l.map x).toFinset) : Fails x (sevenForms l) := by
  have hn' : (l.map x).Nodup := hn.map_on (by
    intro i hi j hj he
    rcases lt_trichotomy i j with ht | ht | ht
    · exact False.elim ((hx i (hm _ hi) j (hm _ hj) ht).ne he)
    · exact ht
    · exact False.elim ((hx j (hm _ hj) i (hm _ hi) ht).ne he.symm))
  have hc' : (l.map x).toFinset.card = 7 := by
    rw [List.toFinset_card_of_nodup hn', List.length_map, hc]
  have ha' : ∀ z ∈ (l.map x).toFinset, z % 4 = r := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact ha i (hm _ hi)
  rcases seven_collision hc' hr ha' bad with
    ⟨U, hu, hcard, hsum⟩ | ⟨U, hu, hcard, y, hy, hsum⟩
  · obtain ⟨t, ht, htc, _, htS⟩ := lift_sublist x l hn' U hu
    exact ⟨(t, []), List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨t, List.mem_sublistsLen.mpr ⟨ht, htc.trans hcard⟩, rfl⟩)),
      by simp [value, htS, hsum]⟩
  · obtain ⟨t, ht, htc, he, htS⟩ := lift_sublist x l hn' U hu
    rw [← he] at hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    refine ⟨(t.erase i, [i]), List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨t, List.mem_sublistsLen.mpr ⟨ht, htc.trans hcard⟩,
        List.mem_map.mpr ⟨i, hi, rfl⟩⟩)), ?_⟩
    have := List.sum_map_erase x hi
    simp only [value, List.map_singleton, List.sum_singleton]
    omega

end Erdos789.Linear

namespace Erdos789.Linear
open Finset

/-- The arithmetic statement verified by the linear certificate. -/
def TwelveCertificate : Prop :=
  ∀ x : ℕ → ℤ, (∀ i < 12, ∀ j < 12, i < j → x i < x j) →
    (∀ i < 12, ∀ j < 12, x i + x j ≠ 0) →
    0 ≤ x 4 + x 5 + x 6 + x 7 →
    (∀ l : List ℕ, l.Nodup → l.length = 7 → (∀ i ∈ l, i < 12) →
      Fails x (sevenForms l)) → False

private theorem ordered_twelve (cert : TwelveCertificate) (A : Finset ℤ)
    (x : ℕ → ℤ) (hx : ∀ i < 12, ∀ j < 12, i < j → x i < x j)
    (hm : ∀ i < 12, x i ∈ A)
    (r : ℤ) (hr : r = 1 ∨ r = 3) (ha : ∀ i < 12, x i % 4 = r)
    (hc : 0 ≤ x 4 + x 5 + x 6 + x 7) : HasStrong A 7 := by
  by_contra hb
  refine cert x hx ?_ hc ?_
  · intro i hi j hj
    have := ha i hi
    have := ha j hj
    omega
  · intro l hn hlen hmem
    apply sevenForms_fail x l hn hlen hmem hx r hr ha
    intro hs
    have hu : (l.map x).toFinset ⊆ A := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      exact hm _ (hmem _ hi)
    have hn' : (l.map x).Nodup := hn.map_on (by
      intro i hi j hj he
      rcases lt_trichotomy i j with ht | ht | ht
      · exact False.elim ((hx i (hmem _ hi) j (hmem _ hj) ht).ne he)
      · exact ht
      · exact False.elim ((hx j (hmem _ hj) i (hmem _ hi) ht).ne he.symm))
    exact hb ⟨_, hu, by rw [List.toFinset_card_of_nodup hn', List.length_map, hlen], hs⟩

/-- A reversal followed by negation lets us assume that the sum of
the central four terms is nonnegative. -/
theorem twelve_seven_of_cert (cert : TwelveCertificate)
    (A : Finset ℤ) (hc : 12 ≤ A.card)
    (r : ℤ) (hr : r = 1 ∨ r = 3) (ha : ∀ z ∈ A, z % 4 = r) :
    HasStrong A 7 := by
  obtain ⟨P, hp, hpc⟩ := exists_subset_card_eq hc
  let l := P.sort (· ≤ ·)
  have hl : l.length = 12 := (length_sort _).trans hpc
  let x := fun i : ℕ => if hi : i < l.length then l[i] else 0
  have hm : ∀ i < 12, x i ∈ A := by
    intro i hi
    have hi' : i < l.length := by omega
    dsimp [x]
    rw [dite_eq_left hi']
    exact hp ((mem_sort _).mp (List.getElem_mem hi'))
  have hx : ∀ i < 12, ∀ j < 12, i < j → x i < x j := by
    intro i hi j hj hij
    have hi' : i < l.length := by omega
    have hj' : j < l.length := by omega
    have hn : l.Nodup := sort_nodup _ _
    have hl' : l.Pairwise (· ≤ ·) := pairwise_sort _ _
    have hle := List.pairwise_iff_getElem.mp hl' i j hi' hj' hij
    dsimp [x]
    rw [dite_eq_left hi', dite_eq_left hj']
    exact lt_of_le_of_ne hle fun h => hij.ne (hn.getElem_inj_iff.mp h)
  by_cases hu : 0 ≤ x 4 + x 5 + x 6 + x 7
  · exact ordered_twelve cert A x hx hm r hr (fun i hi => ha _ (hm i hi)) hu
  let y := fun i : ℕ => -(x (11 - i))
  have hy : ∀ i < 12, ∀ j < 12, i < j → y i < y j := by
    intro i hi j hj hij
    have := hx (11-j) (by omega) (11-i) (by omega) (by omega)
    dsimp [y]
    omega
  have hm' : ∀ i < 12, y i ∈ A.image (-1 * ·) := by
    intro i hi
    exact mem_image.mpr ⟨x (11-i), hm _ (by omega), by simp [y]⟩
  have ha' : ∀ i < 12, y i % 4 = 4-r := by
    intro i hi
    have := ha _ (hm (11-i) (by omega))
    dsimp [y]
    omega
  have hu' : 0 ≤ y 4 + y 5 + y 6 + y 7 := by
    change 0 ≤ -(x 7) + -(x 6) + -(x 5) + -(x 4)
    omega
  have h := (ordered_twelve cert _ y hy hm' (4-r) (by omega) ha' hu').scale (-1) (by decide)
  rw [image_image] at h
  simp only [Function.comp_def, neg_one_mul, neg_neg, image_id'] at h
  exact h

end Erdos789.Linear
