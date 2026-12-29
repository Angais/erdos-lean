import Erdos1085.BandCommon

/-!
# Leaf counts in a sparse subcubic component

A leaf contributes one missing degree relative to degree two. Each leaf at a
cubic vertex accounts for its one excess degree. If all parents are cubic and
no two leaves have the same parent, the edge budget leaves exactly two
non-leaf neighbours at every non-leaf vertex.
-/

set_option autoImplicit false

open scoped Finset

namespace Erdos1085

variable {ι : Type*} [Fintype ι]

open Classical in
/-- Each vertex has a non-leaf neighbour. Otherwise its closed neighbourhood
would form a component with at most four vertices. -/
theorem has_nonleaf_neighbour {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdegree : SubcubicM M)
    {U : Finset ι} (hU : IsComp (adjM M) U) (hsize : 10 ≤ #U)
    {p : ι} (hp : p ∈ U) :
    ∃ q, adjM M p q ∧ 2 ≤ #{j : ι | adjM M q j} := by
  let N (v : ι) : Finset ι := {j : ι | adjM M v j}
  let T := insert p (N p)
  have hpt : p ∈ T := Finset.mem_insert_self _ _
  have sub : T ⊆ U := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hU.1 p hp q (Finset.mem_filter.mp hq).2
  by_contra h
  have hc : Closed (adjM M) T := by
    intro q hq z hqz
    rcases Finset.mem_insert.mp hq with he | hq
    · subst q
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqz⟩)
    · have hpq : adjM M p q := (Finset.mem_filter.mp hq).2
      have hqp : adjM M q p := ⟨hpq.1.symm, by rw [hsymm]; exact hpq.2⟩
      have hq1 : #(N q) ≤ 1 := by
        by_contra! hbig
        exact h ⟨q, hpq, by change 2 ≤ #(N q); omega⟩
      have hz : z = p := Finset.card_le_one_iff.mp hq1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqz⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩)
      exact hz.symm ▸ hpt
  have ht := hU.2 T sub ⟨p,hpt⟩ hc
  have hm : #T ≤ #(N p) + 1 := Finset.card_insert_le _ _
  have hd : #(N p) ≤ 3 := hdegree p
  rw [ht] at hm
  omega

open Classical in
/-- There are adjacent non-leaves in any subcubic component of this size. -/
theorem nonleaf_edge {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdegree : SubcubicM M)
    {U : Finset ι} (hU : IsComp (adjM M) U) (hsize : 10 ≤ #U) :
    ∃ p ∈ U, ∃ q, adjM M p q ∧ 2 ≤ #{j : ι | adjM M p j} ∧
      2 ≤ #{j : ι | adjM M q j} := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < #U by omega)
  obtain ⟨p,hvp,hdp⟩ := has_nonleaf_neighbour hsymm hdegree hU hsize hv
  have hp := hU.1 v hv p hvp
  obtain ⟨q,hpq,hdq⟩ := has_nonleaf_neighbour hsymm hdegree hU hsize hp
  exact ⟨p,hp,q,hpq,hdp,hdq⟩

/-- The degree sum is twice an integer. The orientation argument follows
Moreno Ruiz's proof of `exists_cover` in Erdos1085.Components. -/
private theorem band_even_degree {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (U : Finset ι) :
    ∃ k, 2 * k = deg2 (adjM M) U := by
  have hs : ∀ i j, adjM M i j → adjM M j i :=
    fun i j h => ⟨h.1.symm, by rw [hsymm]; exact h.2⟩
  obtain ⟨o, ho⟩ := exists_isOr hs (fun _ h => h.1 rfl)
  refine ⟨∑ w ∈ U, indeg U o w, ?_⟩
  unfold indeg deg2
  rw [two_mul]
  nth_rewrite 1 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => ho i j

open Classical in
/-- Removing the leaves leaves each surviving vertex with two neighbours. -/
theorem leaves_balance {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdegree : SubcubicM M)
    {U : Finset ι} (hU : IsComp (adjM M) U) (hsize : 10 ≤ #U)
    (he : deg2 (adjM M) U < 2 * #U + 2)
    (hparent : ∀ i ∈ U, #{j : ι | adjM M i j} = 1 →
      ∀ p, adjM M i p → #{j : ι | adjM M p j} = 3)
    (hinj : ∀ p ∈ U, ∀ i, adjM M p i → #{j : ι | adjM M i j} = 1 →
      ∀ k, adjM M p k → #{j : ι | adjM M k j} = 1 → i = k) :
    ∀ p ∈ U, 2 ≤ #{j : ι | adjM M p j} →
      #{j : ι | adjM M p j ∧ 2 ≤ #{k : ι | adjM M j k}} = 2 := by
  let N (v : ι) : Finset ι := {j : ι | adjM M v j}
  let D (v : ι) : ℕ := #(N v)
  let L (v : ι) : ℕ := if D v = 1 then 1 else 0
  let F (v : ι) : ℕ := #((N v).filter (fun j => D j = 1))
  have hs : ∀ i j, adjM M i j → adjM M j i :=
    fun i j h => ⟨h.1.symm, by rw [hsymm]; exact h.2⟩
  have hpos : ∀ i ∈ U, 0 < D i := by
    intro i hi
    obtain ⟨j,hij,_⟩ := has_nonleaf_neighbour hsymm hdegree hU hsize hi
    exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have hD (i) (hi : i ∈ U) :
      D i = ∑ j ∈ U, if adjM M i j then 1 else 0 := by
    unfold D N
    rw [Finset.card_filter]
    symm
    exact Finset.sum_subset (Finset.subset_univ U) fun j _ hj =>
      ite_eq_right (fun hij => hj (hU.1 i hi j hij))
  have hsumD : ∑ i ∈ U, D i = deg2 (adjM M) U :=
    Finset.sum_congr rfl hD
  -- Count each incidence between a parent and a leaf once at either end.
  have hsumF : ∑ i ∈ U, F i = ∑ i ∈ U, L i := by
    calc
      _ = ∑ i ∈ U, ∑ j ∈ U, if D j = 1 then (if adjM M j i then 1 else 0) else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        unfold F N
        rw [Finset.filter_filter, Finset.card_filter]
        have eq : ∑ j : ι, (if adjM M i j ∧ D j = 1 then 1 else 0 : ℕ) =
            ∑ j ∈ U, (if adjM M i j ∧ D j = 1 then 1 else 0 : ℕ) := by
          symm
          exact Finset.sum_subset (Finset.subset_univ U) fun j _ hj =>
            ite_eq_right (fun hij => hj (hU.1 i hi j hij.1))
        rw [eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : adjM M i j ↔ adjM M j i := ⟨hs i j, hs j i⟩
        by_cases hj : D j = 1 <;> simp [hj, hiff]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases h : D j = 1
        · simp only [h, ↓reduceIte, ← hD j hj]
          simp [L,h]
        · simp [L,h]
  have hlocal : ∀ i ∈ U, 2 + F i ≤ D i + L i := by
    intro i hi
    have h1 : F i ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro j hj k hk
      obtain ⟨hj,hl⟩ := Finset.mem_filter.mp hj
      obtain ⟨hk,hm⟩ := Finset.mem_filter.mp hk
      exact hinj i hi j (Finset.mem_filter.mp hj).2 hl k (Finset.mem_filter.mp hk).2 hm
    by_cases h0 : F i = 0
    · have h := hpos i hi
      unfold L
      split <;> omega
    · obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨hjn,hl⟩ := Finset.mem_filter.mp hj
      have hij := (Finset.mem_filter.mp hjn).2
      have h3 : D i = 3 := hparent j (hU.1 i hi j hij) hl i (hs i j hij)
      omega
  have htotal : (∑ i ∈ U, (2 + F i)) = ∑ i ∈ U, (D i + L i) := by
    have hlo := Finset.sum_le_sum hlocal
    obtain ⟨k,hk⟩ := band_even_degree hsymm U
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hsumF, hsumD] at hlo ⊢
    omega
  intro p hp hlarge
  change 2 ≤ D p at hlarge
  have heq := (Finset.sum_eq_sum_iff_of_le hlocal).mp htotal p hp
  have hlp : L p = 0 := ite_eq_right (by omega)
  have hc : F p + #((N p).filter (fun j => ¬D j = 1)) = D p :=
    Finset.card_filter_add_card_filter_not _
  have hn : ((N p).filter fun j => ¬ D j = 1) =
      ({j : ι | adjM M p j ∧ 2 ≤ D j} : Finset ι) := by
    ext j
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hpj : adjM M p j
    · have hpj' := hpos j (hU.1 p hp j hpj)
      simp only [hpj,true_and]
      omega
    · simp [hpj]
  rw [hn] at hc
  change #{j : ι | adjM M p j ∧ 2 ≤ D j} = 2
  omega

end Erdos1085
