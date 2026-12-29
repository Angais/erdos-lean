import Erdos1085.GeneralOddCore
import Erdos1085.GeneralSphereOdd

/-!
# The two-lines-per-dimension bound in odd dimension

A minimal counterexample has maximum degree at most three. Splitting
then gives two independent classes, forcing at most twice as many lines
as dimensions. The first line bound and parity force equality in size,
where the remaining exceptional value is excluded by the core lemma.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)

namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- At slope four for distinct lines, odd dimension costs at least two
additional unordered pairs. -/
theorem general_lines_odd_two (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hneg : ∀ v ∈ V, -v ∉ V) (hd : Odd (finrank ℝ E)) :
    8 * #V + 4 ≤ dn V + 12 * finrank ℝ E := by
  induction V using Finset.strongInduction with
  | H V IH =>
  by_cases h : ∃ v ∈ V, 4 ≤ #(nbr V v)
  · obtain ⟨v, hv, hdeg⟩ := h
    have hi := IH (V.erase v) (Finset.erase_ssubset hv)
      (fun w hw => hV w (Finset.mem_of_mem_erase hw))
      (fun w hw hn => hneg w (Finset.mem_of_mem_erase hw) (Finset.mem_of_mem_erase hn))
    have hn : v ∉ nbr V v := fun h => (mem_nbr.mp h).2.1 rfl
    have he := dn_delete (Finset.singleton_subset_iff.mpr hv)
    rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sdiff_singleton_eq_erase,
      Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hn] at he
    have hc := Finset.card_erase_add_one hv
    omega
  push Not at h
  obtain ⟨I, hI, hdeg, hcut⟩ := general_split V
  have hsmall : ∀ U ⊆ V, (∀ v ∈ U, #(nbr U v) ≤ 1) → #U ≤ finrank ℝ E :=
    fun U hu => general_independent U (fun v hv => hV v (hu hv))
      (fun v hv hn => hneg v (hu hv) (hu hn))
  have hi := hsmall I hI hdeg
  have hw := hsmall (V \ I) Finset.sdiff_subset (fun v hv => by
    have h₁ := hcut v hv
    have h₂ := h v (Finset.sdiff_subset hv)
    omega)
  have hc := Finset.card_sdiff_add_card_eq_card hI
  have hr := Submodule.finrank_le (Submodule.span ℝ (V : Set E))
  have h₁ := general_line_bound V hV hneg 1
  have h₂ := general_lines_odd V hV hneg 2 hd
  have hp := dn_eq V
  by_contra hbad
  have hsize : #V = 2 * finrank ℝ E := by omega
  exact general_odd_core V hV hneg (finrank ℝ E) hd hr hsize (by omega)

/-- The strengthened slope-four inequality for lines in every dimension. -/
theorem general_line_two_bound (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hneg : ∀ v ∈ V, -v ∉ V) :
    8 * #V + 4 * (finrank ℝ E % 2) ≤ dn V + 12 * finrank ℝ E := by
  rcases Nat.mod_two_eq_zero_or_one (finrank ℝ E) with hd | hd
  · have hb := general_line_bound V hV hneg 2
    have hr := Submodule.finrank_le (Submodule.span ℝ (V : Set E))
    omega
  · rw [hd, mul_one]
    exact general_lines_odd_two V hV hneg (Nat.odd_iff.mpr hd)

/-- At slope eight the correction in odd dimension is seven unordered
pairs, attained by the planar construction with one spare axis. -/
theorem general_unit_eight_bound (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) :
    16 * #V + 14 * (finrank ℝ E % 2) ≤ dn V + 44 * finrank ℝ E := by
  have h := general_from_lines V hV 8 (22 * finrank ℝ E) (7 * (finrank ℝ E % 2))
  have hb : ∀ U : Finset E, (∀ v ∈ U, ‖v‖ = 1) → (∀ v ∈ U, -v ∉ U) →
      2 * 8 * #U + 7 * (finrank ℝ E % 2) ≤ #U + 2 * dn U + 22 * finrank ℝ E := by
    intro U hu hn
    have h₁ := general_line_bound U hu hn 1
    have h₂ := general_line_two_bound U hu hn
    have hr := Submodule.finrank_le (Submodule.span ℝ (U : Set E))
    omega
  have := h hb
  omega

end Erdos1085
