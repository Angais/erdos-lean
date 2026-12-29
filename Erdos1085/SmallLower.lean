import Erdos1085.LowerBound

/-!
# Realizing the small-cardinality counts

Up to a common factor of 1/√2, take the d standard basis vectors. Two
points on the main diagonal complete these to a pair of regular simplices
sharing a facet. For the other sizes, add opposite basis vectors instead.
The definitions of basis vectors and ordered pair counts are imported from
Fernando Moreno Ruiz's development.
-/

set_option autoImplicit false

open Classical
open scoped Finset

namespace Erdos1085
namespace SmallLower

variable {E : Type*} [NormedAddCommGroup E]

private lemma clique_count (V : Finset E)
    (hu : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → dist x y = 1) :
    nonUnit2 V = 0 := by
  unfold nonUnit2 dnum
  refine Finset.sum_eq_zero fun x hx => Finset.card_eq_zero.mpr ?_
  refine Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  simp only [Finset.mem_filter] at hy
  obtain ⟨hy, hne, h⟩ := hy
  exact h (hu x hx y hy hne.symm)

/-- Adding a point whose only nonunit distance to the old set is to y. -/
private lemma one_step [DecidableEq E] {V : Finset E} {x y : E} (hy : y ∈ V)
    (hxy : 1 < dist x y) (hu : ∀ z ∈ V, z ≠ y → dist x z = 1) :
    #(insert x V) = #V + 1 ∧ nonUnit2 (insert x V) = nonUnit2 V + 2 := by
  have hx : x ∉ V := by
    intro h
    have hne : x ≠ y := by rintro rfl; norm_num at hxy
    simpa using hu x h hne
  refine ⟨Finset.card_insert_of_notMem hx, ?_⟩
  let F : E → E → ℕ := fun a b => if b ≠ a ∧ dist a b ≠ 1 then 1 else 0
  have hcount (U : Finset E) : nonUnit2 U = ∑ a ∈ U, ∑ b ∈ U, F a b := by
    unfold nonUnit2 dnum
    simp only [Finset.card_filter, F, Ne]
  have hsymm (a b : E) : F a b = F b a := by
    simp only [F, ne_comm (a := b) (b := a), dist_comm b a]
  have hdiag : F x x = 0 := by simp [F]
  have hsum : ∑ b ∈ V, F x b = 1 := by
    rw [Finset.sum_eq_single_of_mem y hy]
    · have hne : y ≠ x := fun he => hx (he ▸ hy)
      simp [F, hne, hxy.ne']
    · intro z hz hne
      simp [F, hu z hz hne]
  have hsum' : ∑ a ∈ V, F a x = 1 :=
    (Finset.sum_congr rfl fun a _ => hsymm a x).trans hsum
  rw [hcount, hcount, Finset.sum_insert hx]
  simp only [Finset.sum_insert hx, hdiag, hsum, Finset.sum_add_distrib, hsum']
  omega

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d i j : ℕ}

private noncomputable def scale (x : Space d) : Space d := (1/√2 : ℝ) • x

private lemma scale_dist (x y : Space d) :
    dist (scale x) (scale y) ^ 2 =
      (inner ℝ x x - 2 * inner ℝ x y + inner ℝ y y) / 2 := by
  rw [scale, scale, dist_eq_norm, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    div_pow, Real.sq_sqrt (by norm_num), norm_sub_sq_real,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private lemma sq_unit {x y : Space d} (h : dist x y ^ 2 = 1) : dist x y = 1 :=
  (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).mp h

private noncomputable def axis (d i : ℕ) : Space d := scale (bas d i)

private lemma axis_unit (hi : i < d) (hj : j < d) (hne : i ≠ j) :
    dist (axis d i) (axis d j) = 1 := by
  apply sq_unit
  rw [axis, axis, scale_dist, inner_bas hi hi, inner_bas hj hj, inner_bas hi hj]
  norm_num [hne]

private lemma opposite_unit (hi : i < d) (hj : j < d) (hne : i ≠ j) :
    dist (-axis d i) (axis d j) = 1 := by
  apply sq_unit
  have hneg : -axis d i = scale (-bas d i) := by simp [axis, scale]
  rw [hneg, axis, scale_dist, inner_neg_left, inner_neg_right, inner_neg_left,
    inner_bas hi hi, inner_bas hj hj, inner_bas hi hj]
  norm_num [hne]

private lemma opposite_far (hi : i < d) : 1 < dist (-axis d i) (axis d i) := by
  have hs : dist (-axis d i) (axis d i) ^ 2 = 2 := by
    have hneg : -axis d i = scale (-bas d i) := by simp [axis, scale]
    rw [hneg, axis, scale_dist, inner_neg_left, inner_neg_right, inner_neg_left, inner_bas hi hi]
    norm_num
  nlinarith [dist_nonneg (x := -axis d i) (y := axis d i)]

private noncomputable def axes (d : ℕ) : Finset (Space d) :=
  (Finset.range d).image (axis d)

private lemma axes_mem (hi : i < d) : axis d i ∈ axes d :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)

private lemma axes_card (d : ℕ) : #(axes d) = d := by
  have hi : Set.InjOn (axis d) (Finset.range d) := by
    intro i hi j hj he
    by_contra hne
    have h := axis_unit (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne
    simp [he] at h
  rw [axes, Finset.card_image_of_injOn hi, Finset.card_range]

private lemma axes_unit {x y : Space d} (hx : x ∈ axes d) (hy : y ∈ axes d) (hne : x ≠ y) :
    dist x y = 1 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  exact axis_unit (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    (fun h => hne (congrArg (axis d) h))

private noncomputable def crossPart (d j : ℕ) : Finset (Space d) :=
  axes d ∪ (Finset.range j).image fun i => -axis d i

private lemma cross_count (hj : j ≤ d) :
    #(crossPart d j) = d + j ∧ nonUnit2 (crossPart d j) = 2 * j := by
  induction j with
  | zero =>
    have h : crossPart d 0 = axes d := by simp [crossPart]
    rw [h, axes_card, clique_count _ (fun _ hx _ hy => axes_unit hx hy)]
    simp
  | succ j ih =>
    have hj' : j < d := hj
    have hmem : axis d j ∈ crossPart d j := Finset.mem_union_left _ (axes_mem hj')
    have hu : ∀ z ∈ crossPart d j, z ≠ axis d j → dist (-axis d j) z = 1 := by
      intro z hz hne
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact opposite_unit hj' (Finset.mem_range.mp hi)
          (fun he => hne (congrArg (axis d) he.symm))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        have hij := Finset.mem_range.mp hi
        rw [dist_neg_neg]
        exact axis_unit hj' (hij.trans hj') hij.ne.symm
    have hstep := one_step hmem (opposite_far hj') hu
    have h : crossPart d (j+1) = insert (-axis d j) (crossPart d j) := by
      unfold crossPart
      rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    obtain ⟨hc, hn⟩ := ih hj'.le
    rw [h, hstep.1, hstep.2, hc, hn]
    omega

/-- The diagonal line meets the d unit spheres in two points. -/
private noncomputable def diag (d : ℕ) (s : ℝ) : Space d :=
  WithLp.toLp 2 (fun _ => s)

private lemma diag_inner (d : ℕ) (s t : ℝ) :
    inner ℝ (diag d s) (diag d t) = d * (s * t) := by
  rw [PiLp.inner_apply]
  simp [diag, nsmul_eq_mul, mul_comm t s]

private lemma diag_unit {t : ℝ} (ht : d * t ^ 2 = 2 * t + 1)
    {x : Space d} (hx : x ∈ axes d) : dist (scale (diag d t)) x = 1 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi := Finset.mem_range.mp hi
  have h : inner ℝ (bas d i) (diag d t) = t := by
    rw [bas, dite_eq_left hi, EuclideanSpace.inner_single_left]
    simp [diag]
  apply sq_unit
  rw [dist_comm, axis, scale_dist, inner_bas hi hi, ite_eq_left rfl, h, diag_inner, ← sq, ht]
  ring

private lemma twins (d : ℕ) (hd : 0 < d) :
    ∃ (V : Finset (Space d)) (x : Space d), #V = d + 1 ∧
      (∀ a ∈ V, ∀ b ∈ V, a ≠ b → dist a b = 1) ∧
      #(insert x V) = d + 2 ∧ nonUnit2 (insert x V) = 2 := by
  let a := (1 + √((d : ℝ) + 1)) / d
  let b := (1 - √((d : ℝ) + 1)) / d
  let p := scale (diag d a)
  let q := scale (diag d b)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hroot := Real.sq_sqrt (show 0 ≤ (d : ℝ) + 1 by positivity)
  have ha : d * a ^ 2 = 2 * a + 1 := by
    dsimp [a]
    field_simp
    linarith
  have hb : d * b ^ 2 = 2 * b + 1 := by
    dsimp [b]
    field_simp
    linarith
  have hdq : 1 < dist q p := by
    have hc : d * dist q p ^ 2 = 2 * ((d : ℝ) + 1) := by
      calc
        _ = 2 * (√((d : ℝ) + 1)) ^ 2 := by
          dsimp [q, p]
          rw [scale_dist, diag_inner, diag_inner, diag_inner]
          dsimp [a, b]
          field_simp
          ring
        _ = _ := by rw [hroot]
    by_contra! hle
    have hle' : dist q p ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := q) (y := p)]
    linarith [mul_le_mul_of_nonneg_left hle' hd'.le]
  have hp : p ∉ axes d := by
    intro hm
    have h : dist p p = 1 := diag_unit ha hm
    simp at h
  let V := insert p (axes d)
  have hV : #V = d + 1 := by
    unfold V
    rw [Finset.card_insert_of_notMem hp, axes_card]
  have hVU : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → dist x y = 1 := by
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hne rfl).elim
    · exact diag_unit ha hy
    · rw [dist_comm]
      exact diag_unit ha hx
    · exact axes_unit hx hy hne
  have hstep := one_step (show p ∈ V from Finset.mem_insert_self _ _) hdq
    (fun z hz hne => diag_unit hb ((Finset.mem_insert.mp hz).resolve_left hne))
  refine ⟨V, q, hV, hVU, ?_, ?_⟩
  · rw [hstep.1, hV]
  · rw [hstep.2, clique_count _ hVU, zero_add]

end SmallLower

open SmallLower

/-- In all dimensions the small-cardinality lower bounds follow
from a simplex, two simplices sharing a facet, or part of a cross-polytope. -/
theorem small_exists_points_all (d n : ℕ) (hn : n ≤ 2*d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
      unitDistNum s + (if n ≤ d+1 then 0 else if n = d+2 then 1 else n-d) = n.choose 2 := by
  by_cases hd : d = 0
  · have hn' : n = 0 := by omega
    subst n
    refine ⟨∅, rfl, ?_⟩
    simp [unitDistNum]
  by_cases h : n ≤ d + 2
  · obtain ⟨V, x, hc, hu, hc', hn'⟩ := twins d (by omega)
    by_cases h' : n ≤ d + 1
    · obtain ⟨T, ht, hct⟩ := Finset.exists_subset_card_eq (show n ≤ #V by omega)
      refine ⟨T, hct, ?_⟩
      have hb := unitDistNum_add T
      rw [hct, clique_count T (fun a ha b hb => hu a (ht ha) b (ht hb))] at hb
      rw [ite_eq_left h']
      omega
    · have he : n = d + 2 := by omega
      refine ⟨insert x V, hc'.trans he.symm, ?_⟩
      have hb := unitDistNum_add (insert x V)
      rw [hn', hc', ← he] at hb
      rw [ite_eq_right h', ite_eq_left he]
      omega
  · obtain ⟨hc, he⟩ := cross_count (d := d) (j := n-d) (by omega)
    have hcn : #(crossPart d (n-d)) = n := by omega
    refine ⟨crossPart d (n-d), hcn, ?_⟩
    have hb := unitDistNum_add (crossPart d (n-d))
    rw [he, hcn] at hb
    rw [ite_eq_right (show ¬ n ≤ d+1 by omega), ite_eq_right (show ¬ n = d+2 by omega)]
    omega

#print axioms Erdos1085.small_exists_points_all

end Erdos1085
