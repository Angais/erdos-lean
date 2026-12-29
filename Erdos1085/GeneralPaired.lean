import Erdos1085.Orthogonal

/-!
# Counting directions of antipodal pairs

Choose one vector from each opposite pair. For a count that includes the
diagonal, summation over the two signs doubles the sum in each variable.
Removing the diagonal then gives the ordered edge count.
-/

set_option autoImplicit false
open Classical
open scoped Finset
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem paired_total (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) :
    dn V + #V = ∑ v ∈ V, ∑ w ∈ V, (if inner ℝ v w ≠ 0 then 1 else 0 : ℕ) := by
  calc
    dn V + #V = ∑ v ∈ V, (#(nbr V v) + 1) := by simp [dn, Finset.sum_add_distrib]
    _ = ∑ v ∈ V, #{w ∈ V | inner ℝ v w ≠ 0} := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have he : {w ∈ V | inner ℝ v w ≠ 0} = insert v (nbr V v) := by
        ext w
        by_cases h : w = v
        · subst w
          simp [hv, hV v hv]
        · simp [mem_nbr, h]
      have hn : v ∉ nbr V v := fun h => (mem_nbr.mp h).2.1 rfl
      rw [he, Finset.card_insert_of_notMem hn]
    _ = _ := by simp only [Finset.card_filter]

/-- Every antipodal set of unit vectors has a set of representatives with
one quarter of the ordered nonorthogonal pairs between distinct lines. -/
theorem general_paired (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) (hneg : ∀ v ∈ V, -v ∈ V) :
    ∃ U : Finset E, (∀ v ∈ U, ‖v‖ = 1) ∧ (∀ v ∈ U, -v ∉ U) ∧
      #V = 2 * #U ∧ dn V = 2 * #U + 4 * dn U := by
  let U := V.filter (fun v => WellOrderingRel v (-v))
  have hsub : U ⊆ V := Finset.filter_subset _ _
  have hU : ∀ v ∈ U, ‖v‖ = 1 := fun v hv => hV v (hsub hv)
  have hno : ∀ v ∈ U, -v ∉ U := by
    intro v hv hn
    have h := (Finset.mem_filter.mp hn).2
    rw [neg_neg] at h
    exact asymm_of WellOrderingRel (Finset.mem_filter.mp hv).2 h
  have hsplit : V = U ∪ U.image Neg.neg := by
    ext v
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hv
      rcases trichotomous_of WellOrderingRel v (-v) with h | h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hv, h⟩)
      · have he := congrArg (inner ℝ v) h
        rw [inner_neg_right, real_inner_self_eq_norm_sq, hV v hv] at he
        norm_num at he
      · exact Or.inr ⟨-v, Finset.mem_filter.mpr ⟨hneg v hv, by rwa [neg_neg]⟩, neg_neg v⟩
    · rintro (hv | ⟨u, hu, rfl⟩)
      · exact hsub hv
      · exact hneg u (hsub hu)
  have hdis : Disjoint U (U.image Neg.neg) := by
    refine Finset.disjoint_left.mpr fun v hv hn => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    exact hno u hu hv
  have hsum (f : E → ℕ) (hf : ∀ v, f (-v) = f v) :
      (∑ v ∈ V, f v) = 2 * ∑ u ∈ U, f u := by
    rw [hsplit, Finset.sum_union hdis, Finset.sum_image neg_injective.injOn, two_mul]
    simp only [hf]
  have hc : #V = 2 * #U := by simpa using hsum (fun _ => 1) (fun _ => rfl)
  refine ⟨U, hU, hno, hc, ?_⟩
  let I (v w : E) : ℕ := if inner ℝ v w ≠ 0 then 1 else 0
  have hinner (v : E) : (∑ w ∈ V, I v w) = 2 * ∑ w ∈ U, I v w :=
    hsum (I v) (by intro w; simp [I, inner_neg_right])
  have houter := hsum (fun v => ∑ w ∈ V, I v w) (by intro v; simp [I, inner_neg_left])
  have ht : dn V + #V = 4 * (dn U + #U) := by
    rw [paired_total V hV, paired_total U hU]
    change (∑ v ∈ V, ∑ w ∈ V, I v w) = 4 * ∑ v ∈ U, ∑ w ∈ U, I v w
    rw [houter]
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    ring
  omega

end Erdos1085
