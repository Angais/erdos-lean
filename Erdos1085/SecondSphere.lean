import Erdos1085.SecondStar
import Erdos1085.SecondPair
import Erdos1085.UpperBound

/-!
# The slope-five inequality on a sphere

The minimal-counterexample reduction and the translation between
unit distances and orthogonality adapt the arguments from Fernando
Moreno Ruiz's Orthogonal.lean and UpperBound.lean. The new parity term
retains a one-edge saving in every odd dimension.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
namespace Erdos1085
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Every vertex in a minimal counterexample has degree between two and four. -/
private theorem second_degrees {V : Finset E} (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hkey : SecondKey V) (v : E) (hv : v ∈ V) :
    2 ≤ #(nbr V v) ∧ #(nbr V v) ≤ 4 := by
  classical
  have hvn : v ∉ nbr V v := fun h => (mem_nbr.mp h).2.1 rfl
  have hnv : nbr V v ⊆ V := fun w hw => (mem_nbr.mp hw).1
  have hv0 : v ≠ 0 := by
    intro h
    have := hV v hv
    simp [h] at this
  have h₁ := hkey {v} (by simpa using hv) (by simp) ∅ (by simp) (by simp)
  rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sdiff_singleton_eq_erase,
    Finset.erase_eq_of_notMem hvn, Finset.card_singleton] at h₁
  have h₂ := hkey (insert v (nbr V v)) (Finset.insert_subset hv hnv) (by simp) {v}
    (by simpa using hv) (by
      intro y hy x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
      exact Classical.byContradiction fun h => hy.2.2 (mem_nbr.mpr ⟨hy.1, hy.2.1, h⟩))
  rw [Finset.coe_singleton, finrank_span_singleton hv0, Finset.card_insert_of_notMem hvn,
    Finset.sum_insert hvn] at h₂
  omega

/-- For distinct unit vectors spanning a space of dimension r, the number
of nonorthogonal pairs is at least 5n - 10r + (r mod 2). -/
theorem second_orth_bound (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) :
    10 * #V + 2 * (finrank ℝ (Submodule.span ℝ (V : Set E)) % 2) ≤
      dn V + 20 * finrank ℝ (Submodule.span ℝ (V : Set E)) := by
  classical
  induction V using Finset.strongInduction with
  | H V ih =>
  by_contra hcon
  have hkey : SecondKey V := by
    intro T hT hne X hX hort
    have hr := ih _ (Finset.sdiff_ssubset hT hne) (fun v hv => hV v (Finset.sdiff_subset hv))
    have h₁ := dn_delete hT
    have h₂ := finrank_drop Finset.sdiff_subset hX hort
    have h₃ := Finset.card_sdiff_add_card_eq_card hT
    have h₄ := dn_eq V
    have h₅ := dn_eq (V \ T)
    omega
  have hdeg := second_degrees hV hkey
  have hmax : ∀ w ∈ V, #(nbr V w) ≤ 4 := fun w hw => (hdeg w hw).2
  have hne : V.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.card_empty] at hcon
    omega
  obtain ⟨v, hv, hmin⟩ := V.exists_min_image (fun w => #(nbr V w)) hne
  have hl := (hdeg v hv).1
  obtain ⟨a, ha, hne, hsize⟩ := second_star hV hkey hmax hv hl
  exact second_pair hV hkey hmax hv hl hmin ha hne hsize

omit [FiniteDimensional ℝ E] in
/-- Translate and rescale a spherical set to recover the exceptional-pair count. -/
theorem unit_of_sphere {P : Finset E} {c : E}
    (h : ∀ p ∈ P, ‖p - c‖ ^ 2 = 1 / 2) :
    ∃ V : Finset E, #V = #P ∧ (∀ v ∈ V, ‖v‖ = 1) ∧ dn V = nonUnit2 P := by
  classical
  let g : E → E := fun p => √2 • (p - c)
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hsq : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hg : Function.Injective g := fun p q hpq => by
    simpa using smul_right_injective E h2 hpq
  have hin : ∀ p ∈ P, ∀ q ∈ P, inner ℝ (g p) (g q) = 1 - ‖p - q‖ ^ 2 := by
    intro p hp q hq
    have : p - q = (p - c) - (q - c) := by abel
    rw [this, norm_sub_sq_real, h p hp, h q hq, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, hsq]
    ring
  have hunit : ∀ v ∈ P.image g, ‖v‖ = 1 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    have := hin p hp p hp
    rw [real_inner_self_eq_norm_sq, sub_self, norm_zero] at this
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    simpa using this
  have h4 : 2 * nonOrthNum (P.image g) = nonUnit2 P := by
    rw [two_mul_nonOrthNum]
    refine dnum_image hg.injOn fun p hp q hq _ => ?_
    rw [hin p hp q hq]
    exact (distM_ne_zero (P := P) ⟨p, hp⟩ ⟨q, hq⟩).symm
  exact ⟨P.image g, Finset.card_image_of_injective _ hg, hunit, (dn_eq _).trans h4⟩

/-- Spherical bound with the ambient dimension in place of the rank. -/
theorem second_sphere {P : Finset E} {c : E}
    (h : ∀ p ∈ P, ‖p - c‖ ^ 2 = 1 / 2) :
    10 * #P + 2 * (finrank ℝ E % 2) ≤ nonUnit2 P + 20 * finrank ℝ E := by
  obtain ⟨V, hcard, hV, he⟩ := unit_of_sphere h
  have h3 := second_orth_bound V hV
  have hle := Submodule.finrank_le (Submodule.span ℝ (V : Set E))
  omega

end Erdos1085
