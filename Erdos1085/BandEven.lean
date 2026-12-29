import Erdos1085.BandForce
import Erdos1085.BandLeaves

/-!
# Components with nullity deficit two

In a large sparse component a leaf can give a three-vertex start for the cost of
one recorded coordinate. Otherwise the non-leaves induce a cycle.
Two adjacent coordinates on that cycle determine the entire kernel vector.
-/

open scoped Finset
open Module (finrank)
open Classical

namespace Erdos1085
set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {U : Finset ι}

namespace BandEven

private noncomputable abbrev N (M : Matrix ι ι ℝ) (i : ι) : Finset ι :=
  {j : ι | adjM M i j}

private lemma memN {i j : ι} : j ∈ N M i ↔ adjM M i j := by simp [N]

omit [Fintype ι] in
private lemma rev (hsymm : ∀ i j, M i j = M j i) {i j : ι} (h : adjM M i j) :
    adjM M j i := ⟨h.1.symm, by rw [← hsymm]; exact h.2⟩

private lemma unique {i j k : ι} (h : #(N M i) ≤ 1) (hj : adjM M i j) (hk : adjM M i k) :
    j = k := Finset.card_le_one_iff.mp h (memN.mpr hj) (memN.mpr hk)

private lemma zero_leaf (hdiag : ∀ i, M i i = 1) {x : ι → ℝ} (hx : x ∈ kerOn M U)
    {i p : ι} (hp : adjM M i p) (hd : #(N M i) ≤ 1) (hxp : x p = 0) : x i = 0 := by
  apply band_force_entry hx (show M i i ≠ 0 by rw [hdiag]; exact one_ne_zero)
  intro k hk hm
  rwa [unique hd ⟨hk.symm, hm⟩ hp]

omit [Fintype ι] in
/-- At most two candidates remain, and two distinct ones are already known. -/
private lemma pair_of_card {T : Finset ι} {i j k : ι}
    (h : #T ≤ 2) (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) (hk : k ∈ T) :
    k = i ∨ k = j := by
  have hs : ({i,j} : Finset ι) ⊆ T :=
    Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have he := Finset.eq_of_subset_of_card_le hs (by rwa [Finset.card_pair hne])
  exact Finset.mem_insert.mp (he.symm ▸ hk) |>.imp_right Finset.mem_singleton.mp

/-- Two adjacent non-leaves with vanishing coordinates propagate to all non-leaf
neighbours. Leaf coordinates are eliminated first with their own diagonal entries. -/
private theorem two_neighbours (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hU : IsComp (adjM M) U)
    (hbal : ∀ p ∈ U, 2 ≤ #(N M p) →
      #{j : ι | adjM M p j ∧ 2 ≤ #(N M j)} = 2)
    {p q : ι} (hp : p ∈ U) (hpq : adjM M p q)
    (hdp : 2 ≤ #(N M p)) (hdq : 2 ≤ #(N M q)) :
    finrank ℝ (kerOn M U) ≤ 2 := by
  refine (BandForce.dim_le (S := {p,q}) ?_).trans Finset.card_le_two
  intro x hx hzero
  let Good (i : ι) := 2 ≤ #(N M i) ∧ x i = 0 ∧
    ∃ j, adjM M i j ∧ 2 ≤ #(N M j) ∧ x j = 0
  let C := U.filter fun i => Good i ∨ (#(N M i) ≤ 1 ∧ ∃ j, adjM M i j ∧ Good j)
  have hgood : Good p := ⟨hdp, hzero p (by simp), q, hpq, hdq, hzero q (by simp)⟩
  have hstep : ∀ i ∈ U, Good i → ∀ j, adjM M i j → 2 ≤ #(N M j) → x j = 0 := by
    rintro i hi ⟨hdi, hxi, k, hik, hdk, hxk⟩ j hij hdj
    by_cases hkj : k = j
    · rwa [← hkj]
    apply band_force_entry hx hij.2
    intro b hb hmb
    by_cases hbi : b = i
    · rwa [hbi]
    have hib : adjM M i b := ⟨Ne.symm hbi, hmb⟩
    by_cases hdb : 2 ≤ #(N M b)
    · have hbj := pair_of_card (hbal i hi hdi).le
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hik, hdk⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, hdj⟩) hkj
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hib, hdb⟩)
      rwa [hbj.resolve_right hb]
    · exact zero_leaf hdiag hx (rev hsymm hib) (by omega) hxi
  have hclosed : Closed (adjM M) C := by
    intro i hi j hij
    obtain ⟨hiU, hi⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hU.1 i hiU j hij, ?_⟩
    rcases hi with hgi | ⟨hdi, k, hik, hgk⟩
    · by_cases hdj : 2 ≤ #(N M j)
      · exact Or.inl ⟨hdj, hstep i hiU hgi j hij hdj, i, rev hsymm hij, hgi.1, hgi.2.1⟩
      · exact Or.inr ⟨by omega, i, rev hsymm hij, hgi⟩
    · left
      rwa [unique hdi hij hik]
  have he := hU.2 C (Finset.filter_subset _ _)
    ⟨p, Finset.mem_filter.mpr ⟨hp, Or.inl hgood⟩⟩ hclosed
  funext i
  by_cases hi : i ∈ U
  · have hiC : i ∈ C := by rwa [he]
    rcases (Finset.mem_filter.mp hiC).2 with hgi | ⟨hdi, j, hij, hgj⟩
    · exact hgi.2.1
    · exact zero_leaf hdiag hx hij hdi hgj.2.1
  · exact hx.2 i hi

/-- If a parent has two leaf neighbours, or a leaf and just one other neighbour,
recording its coordinate determines three coordinates at once. -/
private lemma no_cheap_start (hsymm : ∀ i j, M i j = M j i)
    (hdiag : ∀ i, M i i = 1) (hdegree : SubcubicM M) (hshort : ShortFree M)
    (hU : IsComp (adjM M) U) (hsize : 10 ≤ #U)
    (heq : 2 * finrank ℝ (kerOn M U) + 2 = #U)
    {p i k : ι} (hp : p ∈ U) (hpi : adjM M p i) (hpk : adjM M p k)
    (hne : i ≠ k) (hi : #(N M i) = 1) (hc : #(N M k) = 1 ∨ #(N M p) ≤ 2) : False := by
  let A : Finset ι := {p, i, k}
  have hcard : #A = 3 := Finset.card_triple_eq_three_iff.mpr ⟨hpi.1, hpk.1, hne⟩
  have hsub : A ⊆ U :=
    Finset.insert_subset hp (Finset.insert_subset (hU.1 p hp i hpi)
      (Finset.singleton_subset_iff.mpr (hU.1 p hp k hpk)))
  have hnear : ∀ a ∈ A, ∃ b ∈ A, adjM M a b := by
    intro a ha
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨i, by simp [A], hpi⟩
    · exact ⟨p, by simp [A], rev hsymm hpi⟩
    · exact ⟨p, by simp [A], rev hsymm hpk⟩
  have hforce : ∀ x ∈ kerOn M U, (∀ a ∈ ({p} : Finset ι), x a = 0) → ∀ a ∈ A, x a = 0 := by
    intro x hx hzero
    have hxp := hzero p (Finset.mem_singleton_self _)
    have hxi := zero_leaf hdiag hx (rev hsymm hpi) hi.le hxp
    intro a ha
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hxp
    · exact hxi
    · rcases hc with hdk | hdp
      · exact zero_leaf hdiag hx (rev hsymm hpk) hdk.le hxp
      · apply band_force_entry hx hpk.2
        intro b hb hmb
        by_cases hbp : b = p
        · rwa [hbp]
        have hib := pair_of_card hdp (memN.mpr hpi) (memN.mpr hpk)
          hne (memN.mpr ⟨Ne.symm hbp, hmb⟩)
        rwa [hib.resolve_right hb]
  have h := band_start_bound hsymm hdegree hshort hU A {p} hsub ⟨p, by simp [A]⟩
    (by omega) hnear hforce
  rw [Finset.card_singleton] at h
  omega

end BandEven

open BandEven

/-- A component with nullity deficit two has small order or enough edges. -/
theorem band_comp_even
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    (hlt : ∀ i j, i ≠ j → M i j < 1)
    (hker : ∀ x : ι → ℝ, (∀ i, ∑ j, M i j * x j = 0) → ∑ i, x i = 0)
    (hU : IsComp (adjM M) U)
    (heq : 2 * finrank ℝ (kerOn M U) + 2 = #U) :
    3 * #U ≤ deg2 (adjM M) U + 10 ∨ 2 * #U + 2 ≤ deg2 (adjM M) U := by
  by_cases hsize : 10 ≤ #U
  · right
    by_contra! hsmall
    have hparent : ∀ i ∈ U, #(N M i) = 1 → ∀ p, adjM M i p → #(N M p) = 3 := by
      intro i hi hdi p hip
      have hp := hU.1 i hi p hip
      obtain ⟨k, hpk, hdk⟩ := has_nonleaf_neighbour hsymm hdegree hU hsize hp
      have hne : i ≠ k := by
        intro h
        have hdk' : 2 ≤ #(N M k) := hdk
        rw [← h] at hdk'
        omega
      have hp3 : #(N M p) ≤ 3 := hdegree p
      by_contra hn
      exact no_cheap_start hsymm hdiag hdegree hshort hU hsize heq
        hp (rev hsymm hip) hpk hne hdi (.inr (by omega))
    have hinj : ∀ p ∈ U, ∀ i, adjM M p i → #(N M i) = 1 →
        ∀ k, adjM M p k → #(N M k) = 1 → i = k := by
      intro p hp i hpi hdi k hpk hdk
      by_contra hne
      exact no_cheap_start hsymm hdiag hdegree hshort hU hsize heq hp hpi hpk hne hdi (.inl hdk)
    have hbal := leaves_balance hsymm hdegree hU hsize hsmall hparent hinj
    obtain ⟨p, hp, q, hpq, hdp, hdq⟩ := nonleaf_edge hsymm hdegree hU hsize
    have := two_neighbours hsymm hdiag hU hbal hp hpq hdp hdq
    omega
  · left
    rcases comp_bound hsymm hdiag hlt hker hU with hz | hb
    · rw [hz, finrank_bot] at heq
      omega
    · omega

end Erdos1085
