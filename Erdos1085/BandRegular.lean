import Erdos1085.BandForce

/-!
Equality in the subcubic nullity estimate forces all vertices to have degree three.
-/

set_option autoImplicit false

open scoped Finset
open Module (finrank)

namespace Erdos1085

variable {ι : Type*} [Fintype ι]

open Classical in
/-- Component degrees count the same neighbours inside the component and globally. -/
theorem deg2_eq_sum_global {M : Matrix ι ι ℝ} {U : Finset ι}
    (hU : Closed (adjM M) U) :
    deg2 (adjM M) U = ∑ i ∈ U, #{j : ι | adjM M i j} := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.card_filter]
  refine Finset.sum_subset (Finset.subset_univ U) ?_
  intro j _ hj
  exact ite_eq_right (fun h => hj (hU i hi j h))

/-- If every pair of vertices except at most three neighbours per vertex has a zero
entry, equality in the component bound forces a cubic support graph there.
Starting the propagation at a lower-degree vertex would save at least one unit in
the doubled budget. -/
theorem band_comp_regular {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (heq : 2 * finrank ℝ (kerOn M U) = #U) :
    deg2 (adjM M) U = 3 * #U := by
  classical
  rw [deg2_eq_sum_global hU.1]
  calc
    _ = ∑ _ ∈ U, 3 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hsize : 6 ≤ #U := by
        have := band_small_bound hshort U
        have := Finset.card_pos.mpr (show U.Nonempty from ⟨i, hi⟩)
        omega
      have lo := band_vertex_bound hsymm hdiag hdegree hshort hU hsize hi
      have hi' := hdegree i
      omega
    _ = 3 * #U := by simp [Nat.mul_comm]


open BandForce
open Classical

private theorem two_neighbours {M : Matrix ι ι ℝ} {i j : ι} (hij : adjM M i j)
    (hdi : #{b : ι | adjM M i b} = 2) :
    ∃ k, adjM M i k ∧ k ≠ j ∧ ∀ z, adjM M i z → z = j ∨ z = k := by
  let N := ({b : ι | adjM M i b} : Finset ι)
  have hj : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hc : #(N.erase j) = 1 := by rw [Finset.card_erase_of_mem hj, show #N = 2 from hdi]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
  have hkin : k ∈ N.erase j := by rw [hk]; exact Finset.mem_singleton_self _
  obtain ⟨hne, hkn⟩ := Finset.mem_erase.mp hkin
  refine ⟨k, (Finset.mem_filter.mp hkn).2, hne, ?_⟩
  intro z hz
  by_cases h : z = j
  · exact Or.inl h
  · have hzn : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    have hz' := Finset.mem_erase.mpr ⟨h, hzn⟩
    rw [hk] at hz'
    exact Or.inr (Finset.mem_singleton.mp hz')

/-- In a component of deficit one, recording the two neighbours of a degree-two
vertex forces that vertex, but must not force a fourth vertex. Otherwise the
remaining propagation would save another unit in the doubled budget. -/
private theorem two_outside {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (heq : 2 * finrank ℝ (kerOn M U) + 1 = #U) (hsize : 6 ≤ #U)
    {i : ι} (hi : i ∈ U) (hdi : #{b : ι | adjM M i b} = 2)
    {T : Finset ι} (hiT : i ∈ T) (hcard : #T = 3)
    (hneigh : ∀ z ∈ T, i ≠ z → adjM M i z)
    {q a : ι} (hq : q ∈ T) (ha : a ∉ T) (hqa : adjM M q a) :
    ∃ b ∉ T, adjM M q b ∧ b ≠ a := by
  have rev : ∀ u v, adjM M u v → adjM M v u :=
    fun u v h => ⟨h.1.symm, by rw [hsymm]; exact h.2⟩
  have hTU : T ⊆ U := by
    intro z hz
    by_cases h : i = z
    · exact h ▸ hi
    · exact hU.1 i hi z (hneigh z hz h)
  have hall : ∀ z, adjM M i z → z ∈ T := by
    have hs : T.erase i ⊆ ({b : ι | adjM M i b} : Finset ι) := by
      intro b hb
      obtain ⟨hb', hbT⟩ := Finset.mem_erase.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneigh b hbT hb'.symm⟩
    have h := Finset.eq_of_subset_of_card_le hs (by
      rw [Finset.card_erase_of_mem hiT, hcard, hdi])
    intro z hz
    have ht : z ∈ T.erase i := by
      rw [h]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    exact (Finset.mem_erase.mp ht).2
  have hqi : q ≠ i := fun e => ha (hall a (e ▸ hqa))
  have haU := hU.1 q (hTU hq) a hqa
  have hsub : insert a T ⊆ U := Finset.insert_subset haU hTU
  have hnear : ∀ z ∈ insert a T, ∃ w ∈ insert a T, adjM M z w := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨q, Finset.mem_insert_of_mem hq, rev _ _ hqa⟩
    by_cases he : z = i
    · subst z
      exact ⟨q, Finset.mem_insert_of_mem hq, hneigh _ hq hqi.symm⟩
    exact ⟨i, Finset.mem_insert_of_mem hiT, rev _ _ (hneigh z hz (Ne.symm he))⟩
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_insert_of_notMem ha, hcard] at hc
  obtain ⟨S, hcost, hS⟩ := propagate hsymm hdegree hshort hU (U \ insert a T)
    Finset.sdiff_subset (by omega)
    (by rw [Finset.sdiff_sdiff_eq_self hsub]; exact ⟨a, Finset.mem_insert_self _ _⟩)
    (by rwa [Finset.sdiff_sdiff_eq_self hsub])
  have hdiff : U \ insert a T = (U \ T) \ ({a} : Finset ι) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hdiff] at hS
  by_contra hn
  have hqrow : ∀ b ∈ U \ T, M q b ≠ 0 → b ∈ ({a} : Finset ι) := by
    intro b hb hqb
    have hbT := (Finset.mem_sdiff.mp hb).2
    have hne : q ≠ b := fun he => hbT (he ▸ hq)
    exact Finset.mem_singleton.mpr (Classical.byContradiction
      fun hb' => hn ⟨b, hbT, ⟨hne, hqb⟩, hb'⟩)
  have h1 := pivot hqa.2 hqrow hS
  simp only [Finset.erase_singleton, Finset.union_empty] at h1
  have hirow : ∀ b ∈ U, M i b ≠ 0 → b ∈ T := by
    intro b _ h
    by_cases hh : i = b
    · exact hh ▸ hiT
    exact hall b ⟨hh, h⟩
  have hk := dim_le (pivot (show M i i ≠ 0 by rw [hdiag]; exact one_ne_zero) hirow h1)
  have hu := Finset.card_union_le S (T.erase i)
  rw [Finset.card_erase_of_mem hiT, hcard] at hu
  omega

/-- In a component of deficit one with at least six vertices, no vertex of
degree two lies in a triangle. Any edge from such a triangle to its complement
would be its endpoint's unique outgoing edge. -/
theorem band_no_triangle_low {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (heq : 2 * finrank ℝ (kerOn M U) + 1 = #U) (hsize : 6 ≤ #U)
    {i j k : ι} (hi : i ∈ U) (hij : adjM M i j) (hik : adjM M i k)
    (hjk : adjM M j k) (hdi : #{b : ι | adjM M i b} = 2) : False := by
  let T : Finset ι := {i, j, k}
  have hiT : i ∈ T := by simp [T]
  have hc : #T = 3 := Finset.card_eq_three.mpr ⟨i, j, k, hij.1, hik.1, hjk.1, rfl⟩
  have hr : ∀ u v, adjM M u v → adjM M v u :=
    fun u v h => ⟨h.1.symm, by rw [hsymm]; exact h.2⟩
  have clique : ∀ q ∈ T, ∀ b ∈ T, q ≠ b → adjM M q b := by
    intro q hq b hb hne
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq hb
    rcases hq with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hij
    · exact hik
    · exact hr _ _ hij
    · exact (hne rfl).elim
    · exact hjk
    · exact hr _ _ hik
    · exact hr _ _ hjk
    · exact (hne rfl).elim
  have hsub : T ⊆ U := by
    intro z hz
    by_cases h : i = z
    · exact h ▸ hi
    exact hU.1 i hi z (clique i hiT z hz h)
  have hcT : Closed (adjM M) T := by
    intro q hq a hqa
    by_contra ha
    obtain ⟨b, hb, hqb, hba⟩ := two_outside hsymm hdiag hdegree hshort hU heq hsize
      hi hdi hiT hc (clique i hiT) hq ha hqa
    have has : a ∉ T.erase q := fun h => ha (Finset.mem_erase.mp h).2
    have hbs : b ∉ insert a (T.erase q) := by
      intro h
      exact (Finset.mem_insert.mp h).elim hba (fun hh => hb (Finset.mem_erase.mp hh).2)
    have hinc : insert b (insert a (T.erase q)) ⊆ ({w : ι | adjM M q w} : Finset ι) := by
      intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hqb
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hqa
      obtain ⟨hz', hzT⟩ := Finset.mem_erase.mp hz
      exact clique q hq z hzT hz'.symm
    have hcard := (Finset.card_le_card hinc).trans (hdegree q)
    rw [Finset.card_insert_of_notMem hbs, Finset.card_insert_of_notMem has,
      Finset.card_erase_of_mem hq, hc] at hcard
    omega
  have hTU := hU.2 T hsub ⟨i, hiT⟩ hcT
  rw [hTU] at hc
  omega

/-- Two degree-two vertices cannot be adjacent in a component with deficit one
and at least six vertices. After triangles are excluded, one endpoint would be
able to force its other neighbour. -/
theorem band_no_adj_low {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (heq : 2 * finrank ℝ (kerOn M U) + 1 = #U) (hsize : 6 ≤ #U)
    {i j : ι} (hi : i ∈ U) (hij : adjM M i j)
    (hdi : #{b : ι | adjM M i b} = 2) (hdj : #{b : ι | adjM M j b} = 2) : False := by
  have hji : adjM M j i := ⟨hij.1.symm, by rw [hsymm]; exact hij.2⟩
  obtain ⟨k, hik, hkj, _⟩ := two_neighbours hij hdi
  obtain ⟨a, hja, hai, hrow⟩ := two_neighbours hji hdj
  let T : Finset ι := {i, j, k}
  have hiT : i ∈ T := by simp [T]
  have hjT : j ∈ T := by simp [T]
  have hc : #T = 3 := Finset.card_eq_three.mpr ⟨i, j, k, hij.1, hik.1, hkj.symm, rfl⟩
  have ha : a ∉ T := by
    intro h
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hai h
    · exact hja.1 h.symm
    · exact band_no_triangle_low hsymm hdiag hdegree hshort hU heq hsize hi hij hik
        (h ▸ hja) hdi
  have hnear : ∀ z ∈ T, i ≠ z → adjM M i z := by
    intro z hz hne
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hij
    · exact hik
  obtain ⟨b, hb, hjb, hba⟩ := two_outside hsymm hdiag hdegree hshort hU heq hsize
    hi hdi hiT hc hnear hjT ha hja
  exact (hrow b hjb).elim (fun h => hb (h.symm ▸ hiT)) hba

end Erdos1085
