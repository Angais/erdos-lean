import Erdos1085.GeneralGeometry
import Erdos1085.SecondLower

/-!
# Attaining every slope in even dimension

Each rotated orthonormal basis and its negative form two successive layers.
The first `r` full layers are followed by the first `j` vectors of layer `r`.
In the coordinate plane of a new vector there are two possible neighbours
in each older layer. The only exception is the immediately preceding basis
when inserting its negatives, where only the antipode contributes.

We count these pairs before scaling by Fernando Moreno Ruiz's `points_of_unit`
from `Erdos1085.LowerBound`.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085

namespace GeneralLower

open SecondLower

private noncomputable def layer (d r i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if r % 2 = 0 then rot d (r / 2) i else -rot d (r / 2) i

variable {d r s i j : ℕ}

private lemma layer_norm (hd : Even d) (hi : i < d) : ‖layer d r i‖ = 1 := by
  unfold layer
  split_ifs <;> simp only [norm_neg, norm_rot hd hi]

private lemma layer_inj (hd : Even d) (hi : i < d) (hj : j < d)
    (he : layer d r i = layer d s j) : r = s ∧ i = j := by
  unfold layer at he
  split_ifs at he
  · have := (rot_eq hd hi hj).mp he
    omega
  · exact False.elim (rot_opp hd hi hj he)
  · exact False.elim (rot_opp hd hj hi he.symm)
  · have := (rot_eq hd hi hj).mp (neg_injective he)
    omega

private lemma layer_inner (hd : Even d) (hi : i < d) (hj : j < d) :
    inner ℝ (layer d r i) (layer d s j) ≠ 0 ↔
      i = j ∨ (r / 2 ≠ s / 2 ∧ j = par i) := by
  unfold layer
  split_ifs <;> simp only [inner_neg_left, inner_neg_right, neg_ne_zero, rot_inner_ne hd hi hj]

/-- Row and column indices for the selected vectors. -/
private def slots (d r j : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range r ×ˢ Finset.range d) ∪ (({r} : Finset ℕ) ×ˢ Finset.range j)

private lemma mem_slots {p : ℕ × ℕ} :
    p ∈ slots d r j ↔ (p.1 < r ∧ p.2 < d) ∨ (p.1 = r ∧ p.2 < j) := by
  simp only [slots, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]

private lemma col_lt (hj : j ≤ d) {p : ℕ × ℕ} (hp : p ∈ slots d r j) : p.2 < d := by
  rw [mem_slots] at hp
  omega

private noncomputable def point (d : ℕ) (p : ℕ × ℕ) := layer d p.1 p.2

private noncomputable def part (d r j : ℕ) := (slots d r j).image (point d)

private lemma on_slots (hd : Even d) (hj : j ≤ d) :
    Set.InjOn (point d) (slots d r j) := by
  intro p hp q hq he
  obtain ⟨h₁, h₂⟩ := layer_inj hd (col_lt hj hp) (col_lt hj hq) he
  exact Prod.ext h₁ h₂

private lemma part_size (hd : Even d) (hj : j ≤ d) : #(part d r j) = r * d + j := by
  have hdis : Disjoint (Finset.range r ×ˢ Finset.range d)
      (({r} : Finset ℕ) ×ˢ Finset.range j) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hp hq
    omega
  rw [part, Finset.card_image_of_injOn (on_slots hd hj), slots, Finset.card_union_of_disjoint hdis]
  simp

private lemma part_unit (hd : Even d) (hj : j ≤ d) :
    ∀ v ∈ part d r j, ‖v‖ = 1 := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  exact layer_norm hd (col_lt hj hp)

/-- The new point meets column `j` in all previous layers and column
`par j` only in layers belonging to completed antipodal pairs of bases. -/
private lemma hit_count (hd : Even d) (hj : j < d) :
    #(hits (part d r j) (layer d r j)) = r + 2 * (r / 2) := by
  have hp : par j < d := by
    obtain ⟨k, hk⟩ := hd
    exact par_lt (by omega)
  let A := Finset.range r ×ˢ ({j} : Finset ℕ)
  let B := Finset.range (2 * (r / 2)) ×ˢ ({par j} : Finset ℕ)
  have hdis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro p ha hb
    simp only [A, B, Finset.mem_product, Finset.mem_singleton] at ha hb
    exact par_ne j (hb.2.symm.trans ha.2)
  have hfilter : (slots d r j).filter (fun p => inner ℝ (layer d r j) (point d p) ≠ 0) =
      A ∪ B := by
    ext p
    rw [Finset.mem_filter, mem_slots]
    simp only [point, A, B, Finset.mem_union,
      Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
    by_cases h : p.2 < d
    · rw [layer_inner hd hj h]
      omega
    · omega
  rw [hits, part, Finset.filter_image, Finset.card_image_of_injOn]
  · rw [hfilter, Finset.card_union_of_disjoint hdis]
    simp [A, B]
  · exact (on_slots (r := r) hd hj.le).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))

private lemma fresh (hd : Even d) (hj : j < d) : layer d r j ∉ part d r j := by
  intro hm
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hm
  have := layer_inj hd (col_lt hj.le hp) hj he
  rw [mem_slots] at hp
  omega

private lemma add_column (d r j : ℕ) :
    part d r (j + 1) = insert (layer d r j) (part d r j) := by
  have h : slots d r (j + 1) = insert (r, j) (slots d r j) := by
    ext ⟨s, i⟩
    simp only [Finset.mem_insert, Prod.mk.injEq, mem_slots]
    omega
  rw [part, h, Finset.image_insert]
  rfl

private lemma next_layer (d r : ℕ) : part d (r + 1) 0 = part d r d := by
  have h : slots d (r + 1) 0 = slots d r d := by
    ext p
    rw [mem_slots, mem_slots]
    omega
  rw [part, h, part]

/-- Each column in a given layer makes the same contribution to the ordered count. -/
private lemma dn_part (hd : Even d) (hj : j ≤ d) :
    dn (part d r j) = dn (part d r 0) + 2 * (r + 2 * (r / 2)) * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < d := hj
    rw [add_column, step (fresh hd hj'), ih hj'.le, hit_count hd hj']
    ring

private lemma dn_layers (hd : Even d) (r : ℕ) :
    dn (part d r 0) + 2 * r * d + 2 * (r / 2) * d = 2 * r * r * d := by
  induction r with
  | zero => simp [part, slots, dn]
  | succ r ih =>
    rw [next_layer, dn_part hd le_rfl]
    have h : ((r + 1) / 2 + r / 2) * d = r * d := by
      rw [show (r + 1) / 2 + r / 2 = r by omega]
    linarith only [ih, h]

private lemma points_of_count {n L C : ℕ}
    (hex : ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧ (∀ v ∈ s, ‖v‖ = 1) ∧
      dn s + 2 * C * d = 2 * L * n) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
      unitDistNum s + L * n = n.choose 2 + C * d := by
  obtain ⟨s, hs, hu, he⟩ := hex
  obtain ⟨P, hP, hPV⟩ := points_of_unit _ hu
  refine ⟨P, hP.trans hs, ?_⟩
  have h := unitDistNum_add P
  rw [hP, hs, hPV, ← dn_eq] at h
  linarith only [he, h]

end GeneralLower

open GeneralLower

/-- Fill the first half of a new antipodal pair of bases. -/
theorem even_exists_unit (d h n : ℕ) (hd : Even d)
    (h1 : 2*h*d ≤ n) (h2 : n ≤ (2*h+1)*d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧ (∀ v ∈ s, ‖v‖ = 1) ∧
      dn s + 2 * (h*(4*h+3)) * d = 2 * (4*h) * n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hj : j ≤ d := by linarith only [h2]
  refine ⟨part d (2*h) j, part_size hd hj, part_unit hd hj, ?_⟩
  have he := dn_layers hd (2*h)
  rw [dn_part hd hj]
  rw [show 2*h / 2 = h by omega] at he ⊢
  linarith only [he]

/-- Fill the remaining half by inserting negatives. -/
theorem odd_exists_unit (d h n : ℕ) (hd : Even d)
    (h1 : (2*h+1)*d ≤ n) (h2 : n ≤ (2*h+2)*d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧ (∀ v ∈ s, ‖v‖ = 1) ∧
      dn s + 2 * ((h+1)*(4*h+1)) * d = 2 * (4*h+1) * n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hj : j ≤ d := by linarith only [h2]
  refine ⟨part d (2*h+1) j, part_size hd hj, part_unit hd hj, ?_⟩
  have he := dn_layers hd (2*h+1)
  rw [dn_part hd hj]
  rw [show (2*h+1) / 2 = h by omega] at he ⊢
  linarith only [he]

/-- Sharp examples for slope `4h` in even dimension. -/
theorem even_exists_points (d h n : ℕ) (hd : Even d)
    (h1 : 2*h*d ≤ n) (h2 : n ≤ (2*h+1)*d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
      unitDistNum s + (4*h)*n = n.choose 2 + h*(4*h+3)*d :=
  points_of_count (even_exists_unit d h n hd h1 h2)

/-- Sharp examples for slope `4h+1` in even dimension. -/
theorem odd_exists_points (d h n : ℕ) (hd : Even d)
    (h1 : (2*h+1)*d ≤ n) (h2 : n ≤ (2*h+2)*d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
      unitDistNum s + (4*h+1)*n = n.choose 2 + (h+1)*(4*h+1)*d :=
  points_of_count (odd_exists_unit d h n hd h1 h2)

/-- The scaling in Fernando Moreno Ruiz's `points_of_unit`, retaining the
radius in the conclusion so the witnesses can be used on the sphere. -/
theorem sphere_of_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) :
    ∃ P : Finset E, #P = #V ∧ (∀ p ∈ P, ‖p‖ ^ 2 = 1 / 2) ∧ nonUnit2 P = dn V := by
  have hsq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have hg : Function.Injective fun v : E => (1 / √2 : ℝ) • v :=
    smul_right_injective E (by positivity)
  refine ⟨V.image fun v => (1 / √2 : ℝ) • v, Finset.card_image_of_injective _ hg, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    rw [norm_smul, hV v hv, mul_one, Real.norm_eq_abs, sq_abs, hsq]
  · rw [dn_eq, two_mul_nonOrthNum]
    refine dnum_image hg.injOn fun v hv w hw _ => ?_
    rw [Ne, not_iff_not, ← pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero,
      dist_eq_norm, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsq,
      norm_sub_sq_real, hV v hv, hV w hw]
    constructor <;> intro he <;> linarith

end Erdos1085
