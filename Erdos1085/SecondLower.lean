import Erdos1085.LowerBound

/-!
# Attaining the second linear bound

Start with the orthogonal planes and vectors of Fernando Moreno Ruiz's
`Erdos1085.LowerBound`. At the upper endpoint of his construction, insert
the negatives of the extra vectors one at a time. Each gives five new
nonorthogonal pairs, four from the axes and one from the opposite vector.
This count works also in odd dimensions, where the last axis stands alone.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085

namespace SecondLower

/-- All vectors with nonzero inner product with the indicated vector. -/
noncomputable def hits {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Finset E) (x : E) : Finset E :=
  V.filter fun v => inner ℝ x v ≠ 0

/-- The exact change in the ordered count on inserting one new vector. -/
lemma step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    {V : Finset E} {x : E} (hx : x ∉ V) :
    dn (insert x V) = dn V + 2 * #(hits V x) := by
  obtain rfl : ‹DecidableEq E› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  have h := dn_delete (V := insert x V) (T := {x}) (by simp)
  have hn : nbr (insert x V) x = hits V x := by
    ext v
    rw [mem_nbr, hits, Finset.mem_filter, Finset.mem_insert]
    constructor
    · exact fun ⟨hv, hne, hi⟩ => ⟨hv.resolve_left hne, hi⟩
    · exact fun ⟨hv, hi⟩ => ⟨Or.inr hv, fun e => hx (e ▸ hv), hi⟩
  have hnot : x ∉ hits V x := fun hmem => hx (Finset.mem_filter.mp hmem).1
  rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hx, Finset.sum_singleton,
    Finset.sum_singleton, hn, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot] at h
  rw [h, two_mul, add_assoc]

/-- The original constructions meet the first slope with equality. -/
private lemma exact_count (d j : ℕ) (hj : j ≤ 2 * (d / 2)) :
    dn (ext d j) = 2 * d + 8 * j := by
  obtain ⟨hu, hc, hb⟩ := ext_spec (r := d) j hj
  have hlo := orth_ge (ext d j) hu
  rw [hc, finrank_euclideanSpace_fin] at hlo
  have := dn_eq (ext d j)
  omega

/-- Recover the four axis neighbours by differencing consecutive exact counts. -/
private lemma four {d j : ℕ} (hj : j < 2 * (d / 2)) :
    wv d j ∉ ext d j ∧ #(hits (ext d j) (wv d j)) = 4 := by
  have ins : ext d (j+1) = insert (wv d j) (ext d j) := by
    unfold ext
    rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]
  have hn : wv d j ∉ ext d j := by
    intro h
    have hc := (ext_spec (r := d) (j+1) hj).2.1
    rw [ins, Finset.insert_eq_of_mem h, (ext_spec (r := d) j hj.le).2.1] at hc
    omega
  have hd := exact_count d (j+1) hj
  rw [ins, step hn, exact_count d j hj.le] at hd
  exact ⟨hn, by omega⟩

/-- The first j negatives have been included. -/
private noncomputable def doubled (d j : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ext d (2 * (d / 2)) ∪ (Finset.range j).image (fun i => -wv d i)

private lemma in_doubled {d j : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ doubled d j) :
    v ∈ ext d j ∨ (∃ i < 2 * (d / 2), v = wv d i) ∨ ∃ i < j, v = -wv d i := by
  rw [doubled, ext, Finset.mem_union, Finset.mem_union] at hv
  rcases hv with (hv | hv) | hv
  · exact Or.inl (Finset.mem_union_left _ hv)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact Or.inr (Or.inl ⟨i, Finset.mem_range.mp hi, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact Or.inr (Or.inr ⟨i, Finset.mem_range.mp hi, rfl⟩)

/-- The next negative is new, and adds just the old four hits and its opposite. -/
private lemma five {d j : ℕ} (hj : j < 2 * (d / 2)) :
    -wv d j ∉ doubled d j ∧ #(hits (doubled d j) (-wv d j)) = 5 := by
  obtain ⟨hn, hc⟩ := four hj
  have hw : wv d j ∈ doubled d j := by
    unfold doubled ext
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))
  have hsub : ext d j ⊆ doubled d j := by
    unfold doubled ext
    exact Finset.Subset.trans (Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.image_mono _ (Finset.range_mono hj.le))) Finset.subset_union_left
  have hww : inner ℝ (wv d j) (wv d j) = 1 := by rw [inner_wv hj hj, ite_eq_left rfl]
  have hnot : -wv d j ∉ doubled d j := by
    intro hm
    rw [doubled, ext, Finset.mem_union, Finset.mem_union] at hm
    rcases hm with (hm | hm) | hm
    · apply hn
      refine Finset.mem_union_left _ (mem_cross.mpr ?_)
      obtain ⟨i, hi, h | h⟩ := mem_cross.mp hm
      · exact ⟨i, hi, Or.inr (by rw [← h, neg_neg])⟩
      · exact ⟨i, hi, Or.inl (neg_injective h)⟩
    · obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hm
      have hji := inner_wv hj (Finset.mem_range.mp hi)
      rw [h, inner_neg_right, hww] at hji
      split_ifs at hji <;> norm_num at hji
    · obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hm
      have hij := Finset.mem_range.mp hi
      have hji := inner_wv hj (hij.trans hj)
      rw [ite_eq_right hij.ne.symm, neg_injective h, hww] at hji
      exact one_ne_zero hji
  have he : hits (doubled d j) (-wv d j) = insert (wv d j) (hits (ext d j) (wv d j)) := by
    ext v
    simp only [hits, Finset.mem_filter, inner_neg_left, neg_ne_zero, Finset.mem_insert]
    constructor
    · rintro ⟨hv, hne⟩
      rcases in_doubled hv with hv | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Or.inr ⟨hv, hne⟩
      · by_cases h : j = i
        · exact Or.inl (by rw [h])
        · exact False.elim (hne (by rw [inner_wv hj hi, ite_eq_right h]))
      · exact False.elim (hne (by
          rw [inner_neg_right, inner_wv hj (hi.trans hj), ite_eq_right hi.ne.symm, neg_zero]))
    · rintro (rfl | ⟨hv, hne⟩)
      · exact ⟨hw, by rw [hww]; exact one_ne_zero⟩
      · exact ⟨hsub hv, hne⟩
  have hmiss : wv d j ∉ hits (ext d j) (wv d j) :=
    fun h => hn (Finset.mem_filter.mp h).1
  refine ⟨hnot, ?_⟩
  rw [he, Finset.card_insert_of_notMem hmiss, hc]

private theorem counts (d j : ℕ) (hj : j ≤ 2 * (d / 2)) :
    (∀ v ∈ doubled d j, ‖v‖ = 1) ∧ #(doubled d j) = 2 * d + 2 * (d / 2) + j ∧
    dn (doubled d j) = 2 * d + 8 * (2 * (d / 2)) + 10 * j := by
  induction j with
  | zero =>
    have h : doubled d 0 = ext d (2 * (d / 2)) := by simp [doubled]
    rw [h, Nat.add_zero, Nat.mul_zero, Nat.add_zero]
    obtain ⟨hu, hc, _⟩ := ext_spec (r := d) (2 * (d / 2)) le_rfl
    exact ⟨hu, hc, exact_count d _ le_rfl⟩
  | succ j ih =>
    have hj' : j < 2 * (d / 2) := hj
    obtain ⟨hu, hc, he⟩ := ih hj'.le
    obtain ⟨hn, hf⟩ := five hj'
    have h : doubled d (j + 1) = insert (-wv d j) (doubled d j) := by
      unfold doubled
      rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    rw [h, Finset.card_insert_of_notMem hn, step hn, hc, he, hf]
    refine ⟨?_, by omega, by omega⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [norm_neg]
      exact norm_of_inner (by rw [inner_wv hj' hj', ite_eq_left rfl])
    · exact hu v hv

end SecondLower

/-- Every size in the second interval is realized, including both endpoints. -/
theorem second_exists_points (d n : ℕ) (h1 : 2 * d + 2 * (d / 2) ≤ n)
    (h2 : n ≤ 2 * d + 4 * (d / 2)) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
      unitDistNum s + 5 * n + d % 2 = n.choose 2 + 10 * d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨hu, hc, he⟩ := SecondLower.counts d j (by omega)
  obtain ⟨P, hP, hPV⟩ := points_of_unit _ hu
  refine ⟨P, hP.trans hc, ?_⟩
  have h := unitDistNum_add P
  rw [hP, hc, hPV, ← dn_eq, he] at h
  omega

end Erdos1085
