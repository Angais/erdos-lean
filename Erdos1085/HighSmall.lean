import Erdos1085.HighFinal

/-!
# The boundary dimensions 28 and 29

Count each singleton column twice at a threshold. A discarded position
has unsaturated capacity, so it pays for both copies of its singleton.
A good position carrying a singleton is charged a weight of 40 − 2p,
where p counts the singletons. This compensates for the second copy
whenever the position is good. Together with the original weights on
the nonbasis rows, these weights cost at most 22(L − 1) before averaging.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)

namespace Erdos1085
open High SecondRow
namespace High

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {B : Finset ι} {L s : ℕ}

private noncomputable def boundaryWeight (M : Matrix ι ι ℝ) (B : Finset ι) (v : ι) :=
  if v ∈ B then (40 - 2 * #(singles M B)) * singleAt M B v else u M B v

private lemma single_total (M : Matrix ι ι ℝ) (B : Finset ι) :
    (∑ i ∈ B, singleAt M B i) = #(singles M B) := by
  simpa only [one_mul, singleAt] using cap_incidence_total M B (singles M B) 1
    (fun _ hj => (Finset.mem_filter.mp hj).2)

/-- The quadratic p(63−2p) is at most 496 for integral p. -/
private lemma boundary_budget {p : ℕ} (hL : 24 ≤ L) (hp : p ≤ 20) :
    (L-1)*p + (40-2*p)*p ≤ (L-1)*22 := by
  have hc : 23*p + (40-2*p)*p ≤ 23*22 := by
    interval_cases p <;> decide
  have he : 23 + (L-24) = L-1 := by omega
  rw [← he]
  linarith only [hc, Nat.mul_le_mul_left (L-24) (show p ≤ 22 by omega)]

private lemma boundary_total (hL : 24 ≤ L) (hp : #(singles M B) ≤ 20)
    (hsymm : ∀ i j, M i j = M j i) (hrow : ∀ i, #(row M i) ≤ L) :
    (∑ i, boundaryWeight M B i) ≤ (L-1)*22 := by
  have ho : (∑ i ∈ Finset.univ \ B, boundaryWeight M B i) =
      ∑ i ∈ Finset.univ \ B, u M B i :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
  have hb : (∑ i ∈ B, boundaryWeight M B i) =
      (40 - 2 * #(singles M B)) * #(singles M B) := by
    calc
      _ = ∑ i ∈ B, (40 - 2 * #(singles M B)) * singleAt M B i :=
        Finset.sum_congr rfl fun i hi => ite_eq_left hi
      _ = _ := by rw [← Finset.mul_sum, single_total]
  rw [← Finset.sum_sdiff (Finset.subset_univ B), ho, hb]
  exact (Nat.add_le_add_right (cap_outside hsymm hrow B) _).trans (boundary_budget hL hp)

/-- Retain the singletons a second time when a position is discarded.
Its capacity is below L, so no truncation has occurred there. -/
private lemma boundary_lost (M : Matrix ι ι ℝ) (B : Finset ι) (hs : s < L) :
    #((singles M B ∪ doubles M B) \ capColumns M B L s) +
      (∑ i ∈ B \ capGood M B L s, singleAt M B i) ≤
      ∑ i ∈ B \ capGood M B L s, cap M B L i := by
  let A := B \ capGood M B L s
  let D := singles M B ∪ doubles M B
  let J := D \ capColumns M B L s
  have hc : #J ≤ ∑ i ∈ A, #{j ∈ D | M i j ≠ 0} := by
    calc
      #J = ∑ _j ∈ J, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ J, #(col M A j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hjD,hjG⟩ := Finset.mem_sdiff.mp hj
        have hn : ¬ col M B j ⊆ capGood M B L s := fun h =>
          hjG (Finset.mem_filter.mpr ⟨hjD,h⟩)
        obtain ⟨i,hi,hb⟩ := Finset.not_subset.mp hn
        obtain ⟨hiB,hne⟩ := Finset.mem_filter.mp hi
        exact Finset.card_pos.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiB,hb⟩,hne⟩⟩
      _ ≤ ∑ j ∈ D, #(col M A j) := Finset.sum_le_sum_of_subset Finset.sdiff_subset
      _ = _ := by
        simp only [col, Finset.card_filter]
        rw [Finset.sum_comm]
  refine (Nat.add_le_add_right hc _).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hbad : ¬ s < cap M B L i := fun h =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)
  have he : cap M B L i = a M B i + 2 * singleAt M B i := by
    unfold cap at *
    omega
  unfold D
  rw [he, Finset.filter_union]
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  change singleAt M B i + a M B i + singleAt M B i ≤ _
  omega

/-- A good position carrying a singleton has capacity at most 33−p.
Its extra weight therefore makes it exceptional at the current cutoff. -/
private lemma boundary_good (hL : 24 ≤ L) (hr : #B ≤ 31) (hfree : Free M B) (s : ℕ) :
    (∑ i ∈ capGood M B L s, singleAt M B i) ≤
      #(({v : ι | 2*s < L + boundaryWeight M B v + 1} : Finset ι) ∩ B) := by
  let G := capGood M B L s
  let X := ({v : ι | 2*s < L + boundaryWeight M B v + 1} : Finset ι)
  calc
    _ ≤ ∑ i ∈ G, (if i ∈ X then 1 else 0 : ℕ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hiB,hbig⟩ := Finset.mem_filter.mp hi
      have h1 := cap_single_bound hfree hiB
      rcases Nat.eq_zero_or_pos (singleAt M B i) with hz | hp
      · rw [hz]; exact Nat.zero_le _
      have hsi : singleAt M B i = 1 := by omega
      obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
      obtain ⟨hjS,hij⟩ := Finset.mem_filter.mp hj
      have ho : i ∈ occupied M B :=
        Finset.mem_filter.mpr ⟨hiB,j,cap_supported_here hiB hjS hij⟩
      have ha := cap_occupied_degree hfree ho
      have hb := singleton_bound hfree
      have hc := Finset.card_sdiff_add_card_eq_card
        (show occupied M B ⊆ B from Finset.filter_subset _ _)
      have hd : cap M B L i ≤ a M B i + 2 * singleAt M B i := min_le_right _ _
      have he : i ∈ X := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [boundaryWeight, ite_eq_left hiB, hsi, mul_one]
        omega
      rwa [ite_eq_left he]
    _ = #(G.filter fun i => i ∈ X) := (Finset.card_filter _ _).symm
    _ ≤ _ := by
      refine Finset.card_le_card fun i hi => ?_
      obtain ⟨hiG,hiX⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_inter.mpr ⟨hiX,(Finset.mem_filter.mp hiG).1⟩

/-- At each cutoff, the retained block, lost incidences and exceptional
rows pay for all doubletons and two copies of every singleton. -/
private lemma boundary_count (hL : 24 ≤ L) (hr : #B ≤ 31) (hs : s < L)
    (hfree : Free M B)
    (hpr : #((capColumns M B L s).filter fun v => v ∈ B ∨ L + u M B v + 1 ≤ 2*s)
      ≤ 2 * #(capGood M B L s)) :
    2 * #(singles M B) + #(doubles M B) ≤ 2 * #B +
      (∑ i ∈ B, if cap M B L i ≤ s then cap M B L i - 2 else 0) +
      #{v : ι | 2*s < L + boundaryWeight M B v + 1} := by
  let G := capGood M B L s
  let R := capColumns M B L s
  let P := R.filter fun v => v ∈ B ∨ L + u M B v + 1 ≤ 2*s
  let X := ({v : ι | 2*s < L + boundaryWeight M B v + 1} : Finset ι)
  have hsub : R ⊆ P ∪ (X \ B) := by
    intro v hv
    by_cases h : v ∈ B ∨ L + u M B v + 1 ≤ 2*s
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hv,h⟩))
    · push Not at h
      refine Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨?_,h.1⟩))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [boundaryWeight, ite_eq_right h.1]
      exact h.2
  have hr' : #R ≤ 2 * #G + #(X \ B) :=
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_right hpr _)
  have hd : Disjoint (singles M B) (doubles M B) := by
    refine Finset.disjoint_left.mpr fun j hj hk => ?_
    have h₁ := (Finset.mem_filter.mp hj).2
    have h₂ := (Finset.mem_filter.mp hk).2
    omega
  have hc : #((singles M B ∪ doubles M B) \ R) + #R =
      #(singles M B) + #(doubles M B) :=
    (Finset.card_sdiff_add_card_eq_card (show R ⊆ singles M B ∪ doubles M B
      from Finset.filter_subset _ _)).trans (Finset.card_union_of_disjoint hd)
  have hl := boundary_lost M B hs
  have ha := threshold_cap_adjust M B L s
  have hb := boundary_good hL hr hfree s
  have ht := Finset.sum_sdiff (show G ⊆ B from Finset.filter_subset _ _) (f := singleAt M B)
  rw [single_total] at ht
  have he := Finset.card_sdiff_add_card_inter X B
  change #((singles M B ∪ doubles M B) \ R) + (∑ i ∈ B \ G, singleAt M B i) ≤
    ∑ i ∈ B \ G, cap M B L i at hl
  change 2 * #G + (∑ i ∈ B \ G, cap M B L i) ≤ _ at ha
  change (∑ i ∈ G, singleAt M B i) ≤ #(X ∩ B) at hb
  change _ ≤ _ + #X
  omega

private lemma boundary_contradiction {d n r p q F : ℕ} (hL : 24 ≤ L)
    (hd : 28 ≤ d) (hr : r ≤ d+2) (hn : L*d ≤ 2*n)
    (h3 : 3*n ≤ L*r + 2*p + q) (hc : F + 2*q + 4*p ≤ L*r + r + 9)
    (ht : 2*p + q ≤ 2*r + F + 44) : False := by
  have h : 9*n ≤ (4*L+3)*r + 53 := by linarith only [h3, hc, ht]
  have he : d-16+16 = d := by omega
  linarith only [hd, hn, h, Nat.mul_le_mul_left (4*L+3) hr,
    Nat.mul_le_mul_right (d-16) hL, he, congrArg (L * ·) he]

end High

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- At slopes at least 24 in dimensions 28 and 29, the nonspherical
case has cardinality strictly below the transition threshold. -/
theorem high_nonsphere_small (P : Finset E) {L : ℕ} (hL : 24 ≤ L)
    (hd : 28 ≤ finrank ℝ E) (hd' : finrank ℝ E ≤ 29)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < L)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    2 * #P < L * finrank ℝ E := by
  by_contra! hbad
  obtain ⟨hsymm,hdiag,hlt⟩ := matrix_data P
  have hshort := short_of_sum_zero hsymm hdiag hlt hker
  let : DecidableEq P := fun i j => Classical.propDecidable (i = j)
  let M := distM P
  have hrow : ∀ i, #(row M i) ≤ L := fun i => by
    rw [row_size hdiag]
    exact hdegree i
  obtain ⟨B,c,hli,hspan,hexp,hswap⟩ := high_basis M
  have hfree : Free M B := restrict_short hshort hspan
  have hr := card_le_dim hli
  have hp : #(singles M B) ≤ #B :=
    (singleton_bound hfree).trans (Finset.card_filter_le _ _)
  obtain ⟨_,h3,hq,_,_⟩ := high_counts hfree hrow
  rw [Fintype.card_coe] at h3
  have hp' := cap_singletons (e := 0) (by omega) hr (by omega) (by simpa using hbad) hp h3 hq
  have hc := (high_cap hfree hrow hp' (by omega)).2
  refine boundary_contradiction hL hd hr hbad h3 hc ?_
  by_cases h22 : 22 ≤ 2 * #(singles M B) + #(doubles M B)
  · have he := Nat.add_sub_of_le h22
    have ht := high_tail B Finset.univ (cap M B L) (boundaryWeight M B)
      (q := 2 * #(singles M B) + #(doubles M B) - 22) (r := #B) (by omega)
      (fun _ _ => min_le_left _ _) (boundary_total hL (by omega) hsymm hrow)
    rw [he] at ht
    apply ht
    intro s _ hs
    refine boundary_count hL (by omega) hs hfree
      (high_cap_principal hsymm hdiag hlt hexp ?_)
    intro v _ hv
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    by_contra hne
    obtain ⟨hi',hi''⟩ := Finset.mem_inter.mp hi
    obtain ⟨hj',hj''⟩ := Finset.mem_inter.mp hj
    have ei : s < cap M B L i := (Finset.mem_filter.mp hi'').2
    have ej : s < cap M B L j := (Finset.mem_filter.mp hj'').2
    have eh := high_strong_pair hfree hrow hexp hswap v i j hi' hj' hne
    omega
  · omega

#print axioms high_nonsphere_small

end Erdos1085
