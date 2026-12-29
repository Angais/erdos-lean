import ErdosNotes.P1087.FiniteTable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
## Averaging the five-vertex inequality

All sums use independent draws with replacement. To avoid any assumption
about injectivity of the sampled tuple, we apply the graph condition to the
ten pairs of positions. The prohibition on a five-clique applies to repeated
positions too, since an edge from a vertex to itself is absent.

The product weights make the expected gap invariant under permutations.
The two terms of the score then give nonnegative quadratic forms after
conditioning on one vertex and on three vertices respectively.
-/

set_option autoImplicit false

namespace D9

noncomputable section

variable {V : Type} [Fintype V]

/-- Joint mass of an ordered five-tuple of vertices. -/
private def joint (w : V → ℝ) (x : Fin 5 → V) : ℝ :=
  ∏ i, w (x i)

/-- The weighted sum of an integer-valued observable on five draws. -/
private def avg (w : V → ℝ) (F : (Fin 5 → V) → ℤ) : ℝ :=
  ∑ x, joint w x * (F x : ℝ)

omit [Fintype V] in
private theorem joint_nonneg {w : V → ℝ} (hw : ∀ a, 0 ≤ w a) (x : Fin 5 → V) :
    0 ≤ joint w x :=
  Finset.prod_nonneg (fun _ _ => hw _)

private theorem joint_sum {w : V → ℝ} (hw : ∑ a, w a = 1) :
    ∑ x, joint w x = 1 := by
  simpa only [hw, Finset.prod_const_one, joint] using
    (Fintype.prod_sum (κ := fun _ : Fin 5 => V) (fun _ => w)).symm

/-- Reindex all samples, preserving their weights. -/
private theorem avg_perm (w : V → ℝ) (F : (Fin 5 → V) → ℤ) (p : Equiv.Perm (Fin 5)) :
    avg w (fun x => F (x ∘ p)) = avg w F := by
  let e := p.symm.arrowCongr (Equiv.refl V)
  unfold avg
  refine Eq.trans ?_ (Equiv.sum_comp e (fun x => joint w x * (F x : ℝ)))
  refine Finset.sum_congr rfl ?_
  intro x _
  change joint w x * (F (x ∘ p) : ℝ) = joint w (x ∘ p) * (F (x ∘ p) : ℝ)
  rw [show joint w (x ∘ p) = joint w x from Equiv.prod_comp p (fun i => w (x i))]

private theorem avg_orders (w : V → ℝ) (F : (Fin 5 → V) → ℤ)
    (ps : List (Equiv.Perm (Fin 5))) :
    avg w (fun x => (ps.map (fun p : Equiv.Perm (Fin 5) => F (x ∘ p))).sum) = ps.length * avg w F := by
  induction ps with
  | nil => simp [avg]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_comm, ← ih, ← avg_perm w F p]
    simp only [avg, Int.cast_add, mul_add, Finset.sum_add_distrib]

private theorem avg_nonneg_of_orders {w : V → ℝ} (hw : ∀ a, 0 ≤ w a)
    (F : (Fin 5 → V) → ℤ) (ps : List (Equiv.Perm (Fin 5))) (hps : 0 < ps.length)
    (h : ∀ x : Fin 5 → V, 0 ≤ (ps.map (fun p : Equiv.Perm (Fin 5) => F (x ∘ p))).sum) :
    0 ≤ avg w F := by
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos (α := ℝ) |>.mpr hps)
  rw [← avg_orders]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (joint_nonneg hw x) (Int.cast_nonneg (h x))

private def tupleEquiv (V : Type) : (V × V × V × V × V) ≃ (Fin 5 → V) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3, x 4)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

/-- This equality is a form of finite Fubini, used to expose the matrices. -/
private theorem avg_five (w : V → ℝ) (F : (Fin 5 → V) → ℤ) :
    avg w F = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
      w a * w b * w c * w d * w e * (F ![a,b,c,d,e] : ℝ) := by
  unfold avg
  rw [← (tupleEquiv V).sum_comp (fun x => joint w x * (F x : ℝ))]
  simp only [Fintype.sum_prod_type, joint, Fin.prod_univ_five]
  rfl

variable (g : V → V → Bool)

/-- Total product weight of four-tuples spanning at most one edge on the
six pairs of positions. For a probability distribution this is their probability. -/
def sparseProbability (w : V → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, w a * w b * w c * w d *
    (good (g a b) (g a c) (g a d) (g b c) (g b d) (g c d) : ℝ)

def pairTerm (a b c d e : V) : ℤ :=
  P (pair (g a b) (g a c) (g b c)) (pair (g a d) (g a e) (g d e))

private def triTerm (a b c d e : V) : ℤ :=
  T (tri (g a b) (g a c) (g b c)) (tri (g a d) (g b d) (g c d))
    (tri (g a e) (g b e) (g c e))

private def scoreValue (x : Fin 5 → V) : ℤ :=
  pairTerm g (x 0) (x 1) (x 2) (x 3) (x 4) + triTerm g (x 0) (x 1) (x 2) (x 3) (x 4)

private def goodValue (x : Fin 5 → V) : ℤ :=
  good (g (x 0) (x 1)) (g (x 0) (x 2)) (g (x 0) (x 3))
    (g (x 1) (x 2)) (g (x 1) (x 3)) (g (x 2) (x 3))

private def gapValue (x : Fin 5 → V) : ℤ :=
  gapG (fun i j => g (x i) (x j))

/-- Expected one-anchor score. -/
def pairCredit (w : V → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, w a * w b * w c * w d * w e *
    (pairTerm g a b c d e : ℝ)

private def triCredit (w : V → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, w a * w b * w c * w d * w e *
    (triTerm g a b c d e : ℝ)

/-- The independent pairs (b,c) and (d,e) have the same weight function. -/
private theorem avg_pair {w : V → ℝ} (hw : ∀ a, 0 ≤ w a) (hp : PSD P) :
    0 ≤ pairCredit g w := by
  unfold pairCredit
  apply Finset.sum_nonneg
  intro a _
  let f := fun t : V × V => pair (g a t.1) (g a t.2) (g t.1 t.2)
  let W := fun t : V × V => w t.1 * w t.2
  have h := mul_nonneg (hw a) (hp W f)
  simpa only [Fintype.sum_prod_type, Finset.mul_sum, W, f, pairTerm, mul_assoc] using h

/-- After fixing a,b,c the two labels come from independent vertices d and e. -/
private theorem avg_tri {w : V → ℝ} (hw : ∀ a, 0 ≤ w a) (ht : ∀ m, PSD (T m)) :
    0 ≤ triCredit g w := by
  unfold triCredit
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => ?_
  let f := fun t : V => tri (g a t) (g b t) (g c t)
  let m := tri (g a b) (g a c) (g b c)
  have h := mul_nonneg (mul_nonneg (mul_nonneg (hw a) (hw b)) (hw c)) (ht m w f)
  simpa only [Finset.mul_sum, m, f, triTerm, mul_assoc] using h

private theorem avg_score (w : V → ℝ) :
    avg w (scoreValue g) = pairCredit g w + triCredit g w := by
  rw [avg_five]
  change (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, w a * w b * w c * w d * w e *
    ((pairTerm g a b c d e + triTerm g a b c d e : ℤ) : ℝ)) = _
  simp only [Int.cast_add, mul_add, Finset.sum_add_distrib, pairCredit, triCredit]

private theorem avg_good {w : V → ℝ} (hw₁ : ∑ a, w a = 1) :
    avg w (goodValue g) = sparseProbability g w := by
  rw [avg_five]
  change (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, w a * w b * w c * w d * w e *
    (good (g a b) (g a c) (g a d) (g b c) (g b d) (g c d) : ℝ)) = _
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hw₁, mul_one, sparseProbability]

private theorem avg_gap {w : V → ℝ} (hw₁ : ∑ a, w a = 1) :
    avg w (gapValue g) = 16000000 * (64 * sparseProbability g w - 1) -
      64 * avg w (scoreValue g) := by
  have h (x : Fin 5 → V) :
      joint w x * (gapValue g x : ℝ) =
        16000000 * (64 * (joint w x * (goodValue g x : ℝ)) - joint w x) -
          64 * (joint w x * (scoreValue g x : ℝ)) := by
    change joint w x * ((16000000 * (64 * goodValue g x - 1) - 64 * scoreValue g x : ℤ) : ℝ) = _
    push_cast
    ring
  rw [← avg_good g hw₁]
  unfold avg
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, joint_sum hw₁]

/-- The dependencies on the finite matrices are explicit. The pointwise
order average applies to every tuple, including tuples with collisions. -/
theorem credit_le (ht : ∀ m, PSD (T m))
    (hg : ∀ a b, g a b = g b a)
    (hfree : ∀ a b c d e : V,
      ¬ (g a b && g a c && g a d && g a e && g b c && g b d && g b e &&
        g c d && g c e && g d e) = true)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1) :
    pairCredit g w ≤ 16000000 * (sparseProbability g w - 1 / 64) := by
  have hgap : 0 ≤ avg w (gapValue g) := by
    refine avg_nonneg_of_orders hw _ orders (by rw [orders_len]; decide) ?_
    intro x
    exact table_nonneg (fun i j => g (x i) (x j)) (fun i j => hg (x i) (x j))
      (hfree (x 0) (x 1) (x 2) (x 3) (x 4))
  rw [avg_gap g hw₁, avg_score g] at hgap
  linarith only [hgap, avg_tri g hw ht]

theorem weighted_of_psd (hp : PSD P) (ht : ∀ m, PSD (T m))
    (hg : ∀ a b, g a b = g b a)
    (hfree : ∀ a b c d e : V,
      ¬ (g a b && g a c && g a d && g a e && g b c && g b d && g b e &&
        g c d && g c e && g d e) = true)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1) :
    (1 : ℝ) / 64 ≤ sparseProbability g w := by
  linarith only [credit_le g ht hg hfree w hw hw₁, avg_pair g hw hp]

theorem sparse_scale (r : ℝ) (w : V → ℝ) :
    sparseProbability g (fun x => r * w x) = r^4 * sparseProbability g w := by
  simp only [sparseProbability, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Homogeneous form. This allows unnormalized weights and the empty graph. -/
theorem weighted_mass_of_psd (hp : PSD P) (ht : ∀ m, PSD (T m))
    (hg : ∀ a b, g a b = g b a)
    (hfree : ∀ a b c d e : V,
      ¬ (g a b && g a c && g a d && g a e && g b c && g b d && g b e &&
        g c d && g c e && g d e) = true)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a, w a)^4 / 64 ≤ sparseProbability g w := by
  let r := ∑ a, w a
  have hr : 0 ≤ r := Finset.sum_nonneg fun a _ => hw a
  rcases hr.eq_or_lt with hz | hpos
  · have hwz : ∀ a, w a = 0 := by
      intro a
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hw a)).mp hz.symm a (Finset.mem_univ _)
    simp [sparseProbability, hwz]
  · let u : V → ℝ := fun a => r⁻¹ * w a
    have hu : ∀ a, 0 ≤ u a := fun a => mul_nonneg (inv_nonneg.mpr hr) (hw a)
    have hu₁ : ∑ a, u a = 1 := by
      unfold u
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hpos.ne'
    have hwu : (fun a => r * u a) = w := by
      funext a
      rw [show u a = r⁻¹ * w a from rfl, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    calc
      _ = r^4 * ((1 : ℝ)/64) := by change r^4 / 64 = _; ring
      _ ≤ r^4 * sparseProbability g u :=
        mul_le_mul_of_nonneg_left (weighted_of_psd g hp ht hg hfree u hu hu₁) (pow_nonneg hr _)
      _ = sparseProbability g w := by rw [← sparse_scale, hwu]

end
end D9
