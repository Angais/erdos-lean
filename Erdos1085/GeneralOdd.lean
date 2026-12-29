import Erdos1085.GeneralParity

/-!
# A stronger line bound in odd dimension

Removing a class of lines of internal degree at most one usually saves
at least one edge in the induction. An exception requires a full
orthogonal basis, with every remaining line meeting exactly two of its
members. In odd dimension no second full orthogonal basis can then
occur among the remaining lines, by `general_parity_two`.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem odd_degree_union {I W : Finset E} (h : Disjoint I W) (v : E) :
    #(nbr (I ∪ W) v) = #(nbr I v) + #(nbr W v) := by
  have he : nbr (I ∪ W) v = nbr I v ∪ nbr W v := by
    ext w
    simp only [mem_nbr, Finset.mem_union, or_and_right]
  have hs : ∀ X : Finset E, nbr X v ⊆ X := fun _ _ hw => (mem_nbr.mp hw).1
  rw [he, Finset.card_union_of_disjoint (h.mono (hs I) (hs W))]

private theorem odd_dn_union {I W : Finset E} (h : Disjoint I W) :
    dn (I ∪ W) = dn I + dn W + 2 * ∑ v ∈ W, #(nbr I v) := by
  have he (v : E) : nbr (I ∪ W) v \ W = nbr I v := by
    ext w
    simp only [Finset.mem_sdiff, mem_nbr, Finset.mem_union]
    have hn : w ∈ I → w ∉ W := fun hw => Finset.disjoint_left.mp h hw
    tauto
  rw [dn_delete (V := I ∪ W) (T := W) Finset.subset_union_right,
    Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint h]
  simp_rw [odd_degree_union h, he, Finset.sum_add_distrib]
  unfold dn
  ring

variable [FiniteDimensional ℝ E]

-- A zero value of p asserts that V contains no full orthogonal basis.
-- Taking p = 1 permits the induction to lose one edge exactly once.
private theorem odd_lines_aux (V : Finset E)
    (hV : ∀ v ∈ V, ‖v‖ = 1) (hneg : ∀ v ∈ V, -v ∉ V)
    (d : ℕ) (hr : finrank ℝ E ≤ d) (hd : Odd d) (s p : ℕ)
    (hp : ∀ J ⊆ V, #J = d → dn J = 0 → 1 ≤ p) :
    4 * s * #V + 2 * s ≤ dn V + 2 * s * (s + 1) * d + 2 * p := by
  induction s generalizing V p with
  | zero => simp
  | succ s ih =>
    obtain ⟨I, hI, hdeg, hcut⟩ := general_split V
    let W := V \ I
    have hW : W ⊆ V := Finset.sdiff_subset
    have hdis : Disjoint I W := Finset.disjoint_sdiff
    have hu : I ∪ W = V := (Finset.union_comm _ _).trans (Finset.sdiff_union_of_subset hI)
    have hi : #I ≤ d := (general_independent I (fun v hv => hV v (hI hv))
      (fun v hv hn => hneg v (hI hv) (hI hn)) hdeg).trans hr
    have hc : #W + #I = #V := Finset.card_sdiff_add_card_eq_card hI
    have hl : ∀ v ∈ W, 2 ≤ #(nbr I v) := by
      intro v hv
      have h := odd_degree_union hdis v
      rw [hu] at h
      have h' : #(nbr W v) + 2 ≤ #(nbr V v) := hcut v hv
      omega
    have hsum : #W * 2 ≤ ∑ v ∈ W, #(nbr I v) := by
      simpa only [smul_eq_mul] using Finset.card_nsmul_le_sum W (fun v => #(nbr I v)) 2 hl
    have he := odd_dn_union hdis
    rw [hu] at he
    obtain ⟨q, hq, hsave⟩ : ∃ q : ℕ, (∀ J ⊆ W, #J = d → dn J = 0 → 1 ≤ q) ∧
        dn W + 4 * #W + 2 * #I + 2 * q + 2 ≤ dn V + 2 * d + 2 * p := by
      by_cases h : #I = d ∧ dn V = dn W + 4 * #W
      · have hdI : dn I = 0 := by omega
        have hpp := hp I hI h.1 hdI
        have htwo : ∀ v ∈ W, #(nbr I v) = 2 := by
          have heq : ∀ v ∈ W, 2 = #(nbr I v) := by
            refine (Finset.sum_eq_sum_iff_of_le (f := fun _ => 2) hl).mp ?_
            rw [Finset.sum_const, smul_eq_mul]
            omega
          exact fun v hv => (heq v hv).symm
        refine ⟨0, ?_, by omega⟩
        intro J hJ hj hdJ
        have hsub : I ∪ J ⊆ V := Finset.union_subset hI (hJ.trans hW)
        have hIJ : Disjoint I J := hdis.mono_right hJ
        have heven := general_parity_two (I ∪ J) (fun v hv => hV v (hsub hv))
          (fun v hv hn => hneg v (hsub hv) (hsub hn)) d
          ((Submodule.finrank_le _).trans hr) (by
            rw [Finset.card_union_of_disjoint hIJ]
            omega) (by
            rw [odd_dn_union hIJ, Finset.sum_const_nat (fun v hv => htwo v (hJ hv))]
            omega)
        exact False.elim (Nat.not_even_iff_odd.mpr hd heven)
      · refine ⟨p, fun J hJ => hp J (hJ.trans hW), ?_⟩
        have h₁ := dn_eq V
        have h₂ := dn_eq W
        omega
    have hind := ih W (fun v hv => hV v (hW hv))
      (fun v hv hn => hneg v (hW hv) (hW hn)) q hq
    have hmul := Nat.mul_le_mul_left (4 * s + 2) hi
    rw [← hc]
    linarith only [hmul, hsave, hind]

/-- In odd dimension d, the number of nonorthogonal pairs of distinct
lines exceeds the basic lower bound by at least s - 1. -/
theorem general_lines_odd (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hneg : ∀ v ∈ V, -v ∉ V) (s : ℕ) (hd : Odd (finrank ℝ E)) :
    4 * s * #V + 2 * (s - 1) ≤ dn V + 2 * s * (s + 1) * finrank ℝ E := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have h := odd_lines_aux V hV hneg _ le_rfl hd s 1 (by simp)
    omega

end Erdos1085
