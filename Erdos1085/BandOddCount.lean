import Erdos1085.BandCommon

/-!
# Counting the degree-two vertices

In a subcubic component of minimum degree two, suppose the vertices of
degree two form an independent set. Their two neighbours lie among the
vertices of degree three. Counting these incidences bounds the size of the
independent set. If no pair shares a neighbour, each vertex of degree three
receives at most one incidence.
-/

set_option autoImplicit false

open scoped Finset
namespace Erdos1085

variable {ι : Type*} [Fintype ι]

open Classical in
private theorem band_odd_counts {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    (hdegree : SubcubicM M)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (hmin : ∀ v ∈ U, 2 ≤ #{j : ι | adjM M v j})
    (hnoadj : ∀ i ∈ U, ∀ j, adjM M i j → #{b : ι | adjM M i b} = 2 →
      #{b : ι | adjM M j b} = 2 → False)
    (hshare : 9 ≤ #U → ∀ i ∈ U, ∀ j k, adjM M i k → adjM M j k →
      #{b : ι | adjM M i b} = 2 → #{b : ι | adjM M j b} = 2 → i = j) :
    12 * #U ≤ 5 * deg2 (adjM M) U ∧
    (9 ≤ #U → 8 * #U ≤ 3 * deg2 (adjM M) U) := by
  let N (v : ι) : Finset ι := {j : ι | adjM M v j}
  let L := U.filter (fun v => #(N v) = 2)
  let H := U \ L
  have hsub : L ⊆ U := Finset.filter_subset _ _
  have hcard : #H + #L = #U := Finset.card_sdiff_add_card_eq_card hsub
  have low : ∀ i ∈ L, #(N i) = 2 := fun _ h => (Finset.mem_filter.mp h).2
  have high : ∀ j ∈ H, #(N j) = 3 := by
    intro j hj
    obtain ⟨hjU, hjL⟩ := Finset.mem_sdiff.mp hj
    have ne : #(N j) ≠ 2 := fun he => hjL (Finset.mem_filter.mpr ⟨hjU, he⟩)
    have h₁ : 2 ≤ #(N j) := hmin j hjU
    have h₂ : #(N j) ≤ 3 := hdegree j
    omega
  have hdeg : deg2 (adjM M) U = #H * 3 + #L * 2 := by
    have hsum : deg2 (adjM M) U = ∑ i ∈ U, #(N i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold N
      rw [Finset.card_filter]
      refine Finset.sum_subset (Finset.subset_univ U) ?_
      intro j _ hj
      exact ite_eq_right (fun h => hj (hU.1 i hi j h))
    rw [hsum, ← Finset.sum_sdiff hsub, Finset.sum_const_nat high,
      Finset.sum_const_nat low]
  -- Count incidences between L and H in both directions.
  have hcross : #L * 2 = ∑ j ∈ H, #{i ∈ L | adjM M i j} := by
    have row : ∀ i ∈ L, ∑ j ∈ H, (if adjM M i j then 1 else 0) = (2 : ℕ) := by
      intro i hi
      have hiU := hsub hi
      rw [← low i hi]
      unfold N
      rw [Finset.card_filter]
      refine Finset.sum_subset (Finset.subset_univ H) ?_
      intro j _ hj
      refine ite_eq_right (fun hij => hj (Finset.mem_sdiff.mpr ⟨hU.1 i hiU j hij, ?_⟩))
      exact fun hjL => hnoadj i hiU j hij (low i hi) (low j hjL)
    rw [← Finset.sum_const_nat row, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm
  constructor
  · have hmany : #L * 2 ≤ #H * 3 := by
      rw [hcross]
      calc
        _ ≤ ∑ j ∈ H, #(N j) := by
          refine Finset.sum_le_sum fun j _ => Finset.card_le_card ?_
          intro i hi
          have hij := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.1.symm,
            by rw [hsymm]; exact hij.2⟩
        _ = #H * 3 := Finset.sum_const_nat high
    omega
  · intro hn
    have hfew : #L * 2 ≤ #H := by
      rw [hcross]
      calc
        _ ≤ ∑ _ ∈ H, (1 : ℕ) := by
          refine Finset.sum_le_sum fun k _ => Finset.card_le_one.mpr ?_
          intro i hi j hj
          obtain ⟨hiL, hik⟩ := Finset.mem_filter.mp hi
          obtain ⟨hjL, hjk⟩ := Finset.mem_filter.mp hj
          exact hshare hn i (hsub hiL) j k hik hjk (low i hiL) (low j hjL)
        _ = #H := by simp
    omega

open Classical in
/-- The small-component estimate and the improved large-component estimate. -/
theorem band_odd_count {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    (hdegree : SubcubicM M)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (hmin : ∀ v ∈ U, 2 ≤ #{j : ι | adjM M v j})
    (hnoadj : ∀ i ∈ U, ∀ j, adjM M i j → #{b : ι | adjM M i b} = 2 →
      #{b : ι | adjM M j b} = 2 → False)
    (hshare : 9 ≤ #U → ∀ i ∈ U, ∀ j k, adjM M i k → adjM M j k →
      #{b : ι | adjM M i b} = 2 → #{b : ι | adjM M j b} = 2 → i = j) :
    3 * #U ≤ deg2 (adjM M) U + 5 ∨ 8 * #U ≤ 3 * deg2 (adjM M) U := by
  obtain ⟨h, h'⟩ := band_odd_counts hsymm hdegree hU hmin hnoadj hshare
  by_cases hn : 9 ≤ #U
  · exact Or.inr (h' hn)
  · left
    omega

open Classical in
/-- For a large component whose degree-two vertices have disjoint neighbourhoods,
at most one third of the vertices have degree two. -/
theorem band_odd_count_large {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    (hdegree : SubcubicM M)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (hmin : ∀ v ∈ U, 2 ≤ #{j : ι | adjM M v j})
    (hnoadj : ∀ i ∈ U, ∀ j, adjM M i j → #{b : ι | adjM M i b} = 2 →
      #{b : ι | adjM M j b} = 2 → False)
    (hshare : 9 ≤ #U → ∀ i ∈ U, ∀ j k, adjM M i k → adjM M j k →
      #{b : ι | adjM M i b} = 2 → #{b : ι | adjM M j b} = 2 → i = j)
    (hn : 9 ≤ #U) : 8 * #U ≤ 3 * deg2 (adjM M) U :=
  (band_odd_counts hsymm hdegree hU hmin hnoadj hshare).2 hn

end Erdos1085
