import Erdos1085.SecondBase

/-!
# A neighbouring pair with small combined neighbourhood

If every nonopposite neighbour of a vertex contributes four new
neighbours, the closed neighbourhood is a star. Deleting that star
violates the minimal-counterexample condition. The singleton rank
calculation adapts Fernando Moreno Ruiz's argument in Orthogonal.lean.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical

/-- In a star, the degree sum over the leaves counts precisely the
unordered edges meeting the closed neighbourhood of the centre. -/
private theorem independent_star_cost {V : Finset E} {v : E} (hv : v ∈ V)
    (hdis : ∀ a ∈ nbr V v, Disjoint (nbr V v) (nbr V a)) :
    (∑ w ∈ insert v (nbr V v), #(nbr V w)) +
      (∑ w ∈ insert v (nbr V v), #(nbr V w \ insert v (nbr V v))) =
        2 * ∑ a ∈ nbr V v, #(nbr V a) := by
  have hvn : v ∉ nbr V v := fun h => (mem_nbr.mp h).2.1 rfl
  have hinside : nbr V v \ insert v (nbr V v) = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert _ _)
  have hc : (∑ a ∈ nbr V v, (#(nbr V a \ insert v (nbr V v)) + 1)) =
      ∑ a ∈ nbr V v, #(nbr V a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sdiff_insert, Finset.sdiff_eq_self_of_disjoint (hdis a ha).symm]
    exact Finset.card_erase_add_one (nbr_symm hv ha)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hc
  rw [Finset.sum_insert hvn, Finset.sum_insert hvn, hinside, Finset.card_empty]
  omega

/-- A degree of at least two guarantees a nonopposite neighbour
contributing at most three vertices to the neighbourhood union. -/
theorem second_star {V : Finset E} (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hkey : SecondKey V) (hmax : ∀ v ∈ V, #(nbr V v) ≤ 4)
    {v : E} (hv : v ∈ V) (hdeg : 2 ≤ #(nbr V v)) :
    ∃ a ∈ nbr V v, a ≠ -v ∧ #(nbr V v ∪ nbr V a) ≤ #(nbr V v) + 3 := by
  by_contra h
  have hbad : ∀ a ∈ nbr V v, a ≠ -v →
      #(nbr V a) = 4 ∧ Disjoint (nbr V v) (nbr V a) := by
    intro a ha hne
    have hlarge : ¬ #(nbr V v ∪ nbr V a) ≤ #(nbr V v) + 3 :=
      fun hs => h ⟨a, ha, hne, hs⟩
    have hu := Finset.card_union_add_card_inter (nbr V v) (nbr V a)
    have hm := hmax a (mem_nbr.mp ha).1
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    omega
  -- The antipode would be a common neighbour of v and any other neighbour.
  have hneg : -v ∉ nbr V v := by
    intro hn
    obtain ⟨a, ha, hne⟩ := Finset.exists_mem_ne (show 1 < #(nbr V v) from hdeg) (-v)
    apply Finset.disjoint_left.mp (hbad a ha hne).2 hn
    exact mem_nbr.mpr ⟨(mem_nbr.mp hn).1, hne.symm, by
      rw [inner_neg_right, neg_ne_zero]
      exact (mem_nbr.mp (nbr_symm hv ha)).2.2⟩
  have hall := fun a (ha : a ∈ nbr V v) => hbad a ha (fun e => hneg (e ▸ ha))
  have hsum : (∑ a ∈ nbr V v, #(nbr V a)) = #(nbr V v) * 4 := by
    rw [Finset.sum_congr rfl fun a ha => (hall a ha).1, Finset.sum_const, smul_eq_mul]
  have hvn : v ∉ nbr V v := fun h => (mem_nbr.mp h).2.1 rfl
  have hv0 : v ≠ 0 := by
    intro e
    have := hV v hv
    simp [e] at this
  have ht : insert v (nbr V v) ⊆ V :=
    Finset.insert_subset hv (fun w hw => (mem_nbr.mp hw).1)
  have hk := hkey _ ht (by simp) {v} (by simpa using hv) (by
    intro y hy x hx
    obtain rfl := Finset.mem_singleton.mp hx
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
    by_contra hn
    exact hy.2.2 (mem_nbr.mpr ⟨hy.1, hy.2.1, hn⟩))
  rw [Finset.coe_singleton, finrank_span_singleton hv0, Finset.card_insert_of_notMem hvn,
    independent_star_cost hv (fun a ha => (hall a ha).2), hsum] at hk
  have := hmax v hv
  omega

end Erdos1085
