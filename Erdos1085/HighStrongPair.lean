import Erdos1085.HighCapDefs

/-!
# Row exchanges with twice the weight on singleton incidences

A singleton at a position i in the expansion of a row v survives the
exchange of i for v. It also occupies one of the two available slots
for columns supported on any pair containing i. These two observations
pay for the two copies of the singleton count in the capped degree.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High
open Erdos1085.SecondRow

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {B : Finset ι}
    {c : ι → ι → ℝ} {L : ℕ}

omit [Fintype ι] in
/-- A singleton column is active precisely when its position occurs in the expansion. -/
private lemma single_active (hexp : ∀ v j, M v j = ∑ i ∈ B, c v i * M i j)
    {i j : ι} (h : col M B j = {i}) (v : ι) :
    i ∈ supp B c v ↔ M v j ≠ 0 := by
  have hi : i ∈ col M B j := by simp [h]
  obtain ⟨hiB,hij⟩ := Finset.mem_filter.mp hi
  rw [hexp v j, Finset.sum_eq_single_of_mem i hiB ?_]
  · simp [supp, hiB, mul_eq_zero, hij]
  · intro k hk hki
    have hz : M k j = 0 := by
      by_contra hn
      have hk' : k ∈ col M B j := Finset.mem_filter.mpr ⟨hk, hn⟩
      rw [h] at hk'
      exact hki (Finset.mem_singleton.mp hk')
    rw [hz, mul_zero]

omit [Fintype ι] in
private lemma inactive_swap {v j : ι} (h : M v j = 0) (i : ι) :
    col M (insert v (B.erase i)) j = (col M B j).erase i := by
  ext k
  by_cases hk : k = v
  · subst k
    simp [col, h]
  · simp [col, hk, and_assoc]

/-- At a retained position, a nonzero entry of a singleton determines its support. -/
private lemma single_support {i j : ι} (hi : i ∈ B)
    (hj : j ∈ singles M B) (hij : M i j ≠ 0) : col M B j = {i} := by
  symm
  refine Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hi, hij⟩)) ?_
  rw [Finset.card_singleton]
  exact (Finset.mem_filter.mp hj).2.le

private lemma disjoint_sizes {X Y : Finset ι}
    (hx : X ⊆ singles M B) (hy : Y ⊆ doubles M B) : Disjoint X Y := by
  refine Finset.disjoint_left.mpr fun k hk hk' => ?_
  have h1 := (Finset.mem_filter.mp (hx hk)).2
  have h2 := (Finset.mem_filter.mp (hy hk')).2
  omega

/-- Singletons at the pivot survive the exchange, as do all inactive
singletons. Each inactive doubleton through the pivot adds another singleton. -/
private lemma strong_exchange_at (hexp : ∀ v j, M v j = ∑ i ∈ B, c v i * M i j)
    {i v : ι} (hi : i ∈ supp B c v)
    (hs : #(singles M (insert v (B.erase i))) ≤ #(singles M B)) :
    a M B i + singleAt M B i ≤ #{j ∈ doubles M B | M v j ≠ 0 ∧ M i j ≠ 0} +
      #{j ∈ singles M B | M v j ≠ 0} := by
  let D := (doubles M B).filter fun j => M i j ≠ 0
  let keep := (singles M B).filter fun j => ¬ M v j ≠ 0
  let own := (singles M B).filter fun j => M i j ≠ 0
  let gain := D.filter fun j => ¬ M v j ≠ 0
  have hiB := (Finset.mem_filter.mp hi).1
  have at_i : ∀ j ∈ own, col M B j = {i} ∧ M v j ≠ 0 := by
    intro j hj
    obtain ⟨hsj,hij⟩ := Finset.mem_filter.mp hj
    have hc := single_support hiB hsj hij
    exact ⟨hc, (single_active hexp hc v).mp hi⟩
  have ho : own ⊆ singles M (insert v (B.erase i)) := by
    intro j hj
    obtain ⟨hcol,hv⟩ := at_i j hj
    have hnew : col M (insert v (B.erase i)) j = {v} := by
      ext k
      simp only [col, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, hk⟩
        · exact h
        · have hkj : k ∈ col M B j := Finset.mem_filter.mpr ⟨h.2, hk⟩
          rw [hcol] at hkj
          exact (h.1 (Finset.mem_singleton.mp hkj)).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_eq_one.mpr ⟨v,hnew⟩⟩
  have hk : keep ⊆ singles M (insert v (B.erase i)) := by
    intro j hj
    obtain ⟨hsj,hzero⟩ := Finset.mem_filter.mp hj
    have hcard := (Finset.mem_filter.mp hsj).2
    have hn : i ∉ col M B j := by
      intro hj'
      have hcol := single_support hiB hsj (Finset.mem_filter.mp hj').2
      exact hzero ((single_active hexp hcol v).mp hi)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rwa [inactive_swap (not_not.mp hzero), Finset.erase_eq_of_notMem hn]
  have hg : gain ⊆ singles M (insert v (B.erase i)) := by
    intro j hj
    obtain ⟨hdj,hzero⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj',hij⟩ := Finset.mem_filter.mp hdj
    have hcard := (Finset.mem_filter.mp hj').2
    have hicol : i ∈ col M B j := Finset.mem_filter.mpr ⟨hiB, hij⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [inactive_swap (not_not.mp hzero), Finset.card_erase_of_mem hicol, hcard]
  have hok : Disjoint own keep :=
    Finset.disjoint_left.mpr fun j ho' hk' => (Finset.mem_filter.mp hk').2 (at_i j ho').2
  have hd : Disjoint (own ∪ keep) gain := by
    have hp : own ∪ keep ⊆ singles M B :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact disjoint_sizes hp ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hall := (Finset.card_le_card
    (Finset.union_subset (Finset.union_subset ho hk) hg)).trans hs
  rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hok] at hall
  have hS : #{j ∈ singles M B | M v j ≠ 0} + #keep = #(singles M B) :=
    Finset.card_filter_add_card_filter_not (fun j => M v j ≠ 0)
  have hD : #{j ∈ D | M v j ≠ 0} + #gain = a M B i :=
    Finset.card_filter_add_card_filter_not (fun j => M v j ≠ 0)
  have he : D.filter (fun j => M v j ≠ 0) =
      (doubles M B).filter (fun j => M v j ≠ 0 ∧ M i j ≠ 0) := by
    ext j
    simp [D, and_assoc, and_left_comm, and_comm]
  rw [he] at hD
  have hown : #own = singleAt M B i := rfl
  omega

/-- The active doubletons shared by two positions, together with all
singleton columns on those positions, occupy at most two slots. -/
private lemma strong_overlap (hfree : Free M B) (v i j : ι)
    (hi : i ∈ B) (hj : j ∈ B) (hne : i ≠ j) :
    let D (t : ι) := (doubles M B).filter fun k => M v k ≠ 0 ∧ M t k ≠ 0
    singleAt M B i + singleAt M B j + #(D i ∩ D j) ≤ 2 := by
  let D (t : ι) := (doubles M B).filter fun k => M v k ≠ 0 ∧ M t k ≠ 0
  let P (t : ι) := (singles M B).filter fun k => M t k ≠ 0
  have hp : Disjoint (P i) (P j) := by
    refine Finset.disjoint_left.mpr fun k hk hk' => ?_
    obtain ⟨hks,hik⟩ := Finset.mem_filter.mp hk
    have hki := single_support hi hks hik
    have hkj := single_support hj hks (Finset.mem_filter.mp hk').2
    exact hne (Finset.singleton_inj.mp (hki.symm.trans hkj))
  have hd : Disjoint (P i ∪ P j) (D i ∩ D j) := by
    have hP : P i ∪ P j ⊆ singles M B :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact disjoint_sizes hP (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
  change #(P i) + #(P j) + #(D i ∩ D j) ≤ 2
  rw [← Finset.card_union_of_disjoint hp, ← Finset.card_union_of_disjoint hd]
  by_contra! h
  obtain ⟨X, hX, hcard⟩ := Finset.exists_subset_card_eq h
  have hc := support_le (Y := {i, j}) hfree hcard.le (by
    intro k hk
    rcases Finset.mem_union.mp (hX hk) with hs | hD
    · rcases Finset.mem_union.mp hs with hki | hkj
      · obtain ⟨hks,hik⟩ := Finset.mem_filter.mp hki
        rw [single_support hi hks hik]
        simp
      · obtain ⟨hks,hjk⟩ := Finset.mem_filter.mp hkj
        rw [single_support hj hks hjk]
        simp
    · obtain ⟨hki, hkj⟩ := Finset.mem_inter.mp hD
      obtain ⟨hdk, _, hik⟩ := Finset.mem_filter.mp hki
      have hjk := (Finset.mem_filter.mp hkj).2.2
      have hsub : ({i, j} : Finset ι) ⊆ col M B k :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨hi, hik⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hj, hjk⟩))
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hne]
        exact (Finset.mem_filter.mp hdk).2.le)).symm.subset)
  rw [hcard, Finset.card_pair hne] at hc
  omega

/-- Two distinct positions in the expansion of one row have bounded
total capped degree. The singletons active in the row control the loss. -/
theorem high_strong_pair (hfree : Free M B) (hrow : ∀ i, #(row M i) ≤ L)
    (hexp : ∀ v j, M v j = ∑ i ∈ B, c v i * M i j)
    (hswap : ∀ v, ∀ i ∈ B, c v i ≠ 0 → #(singles M (insert v (B.erase i))) ≤ #(singles M B))
    (v i j : ι) (hi : i ∈ supp B c v) (hj : j ∈ supp B c v) (hne : i ≠ j) :
    cap M B L i + cap M B L j ≤ L + u M B v + 2 := by
  let S := (singles M B).filter fun k => M v k ≠ 0
  let D (t : ι) := (doubles M B).filter fun k => M v k ≠ 0 ∧ M t k ≠ 0
  have bound : ∀ t ∈ supp B c v, a M B t + singleAt M B t ≤ #(D t) + #S := by
    intro t ht
    exact strong_exchange_at hexp ht (hswap v t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
  have overlap : singleAt M B i + singleAt M B j + #(D i ∩ D j) ≤ 2 :=
    strong_overlap hfree v i j (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hne
  have hd : Disjoint S (D i ∪ D j) := by
    have hs : S ⊆ singles M B := Finset.filter_subset _ _
    exact disjoint_sizes hs (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hsum : #S + #(D i ∪ D j) ≤ L := by
    rw [← Finset.card_union_of_disjoint hd]
    have hs : S ⊆ row M v := Finset.filter_subset_filter _ (Finset.subset_univ _)
    have ht : ∀ t, D t ⊆ row M v := fun _ k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩
    exact (Finset.card_le_card (Finset.union_subset hs (Finset.union_subset (ht i) (ht j)))).trans
      (hrow v)
  have he := Finset.card_union_add_card_inter (D i) (D j)
  have hi' := bound i hi
  have hj' := bound j hj
  change _ ≤ L + #S + 2
  unfold cap
  omega

#print axioms high_strong_pair

end Erdos1085.High
