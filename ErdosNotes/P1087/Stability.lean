import ErdosNotes.P1087.GraphBound
import ErdosNotes.P1087.Certificate

/-!
# Quantitative stability and equality in the weighted graph inequality

The one-anchor matrix P dominates two rank-one forms. Their means
respectively detect deviations in degree and edges among nonneighbors.
These forms give a quantitative bound for near minimizers and determine
all exact minimizers on the support of the weights.
-/

set_option autoImplicit false

namespace D9

noncomputable section

variable {V : Type} [Fintype V]

/-- Expected one-anchor score bounds two squared biases. -/
private theorem two_biases (W : V → ℝ) (f : V → ℕ) :
    10 * ((∑ b, W b * (zFlag (f b) : ℝ))^2 + (∑ b, W b * (uFlag (f b) : ℝ))^2) ≤
      ∑ b, ∑ c, W b * W c * (P (f b) (f c) : ℝ) := by
  have he (b c : V) :
      W b * W c * (residual (f b) (f c) : ℝ) =
      W b * W c * (P (f b) (f c) : ℝ) -
        10 * (W b * (zFlag (f b) : ℝ) * (W c * (zFlag (f c) : ℝ)) +
              W b * (uFlag (f b) : ℝ) * (W c * (uFlag (f c) : ℝ))) := by
    unfold residual
    push_cast
    ring
  have h := psd_residual W f
  simp_rw [he] at h
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [sq, sq]
  exact sub_nonneg.mp h

variable (g : V → V → Bool)

/-- Total neighbor weight of a vertex. -/
def degreeMass (w : V → ℝ) (a : V) : ℝ :=
  ∑ b, w b * ((g a b).toNat : ℝ)

/-- Total weight of ordered adjacent pairs among the nonneighbors of a. -/
def defectMass (w : V → ℝ) (a : V) : ℝ :=
  ∑ b, ∑ c, w b * w c * (if !g a b && !g a c && g b c then 1 else 0)

def discrepancy (w : V → ℝ) : ℝ :=
  ∑ a, w a * ((4 * degreeMass g w a - 3)^2 + (defectMass g w a)^2)

private theorem z_eval (a b c : Bool) :
    (zFlag (pair a b c) : ℝ) = 2 * ((a.toNat : ℝ) + (b.toNat : ℝ)) - 3 := by
  have h : ∀ i j k : Bool, zFlag (pair i j k) = 2 * ((i.toNat : ℤ) + (j.toNat : ℤ)) - 3 :=
    by decide +kernel
  rw [h]
  push_cast
  rfl

private theorem u_eval (a b c : Bool) :
    (uFlag (pair a b c) : ℝ) = if !a && !b && c then 1 else 0 := by
  have h : ∀ i j k : Bool, uFlag (pair i j k) = if !i && !j && k then 1 else 0 :=
    by decide +kernel
  rw [h]
  split <;> norm_num

private theorem mean_z {w : V → ℝ} (hw₁ : ∑ x, w x = 1) (a : V) :
    (∑ t : V × V, w t.1 * w t.2 *
      (zFlag (pair (g a t.1) (g a t.2) (g t.1 t.2)) : ℝ)) =
    4 * degreeMass g w a - 3 := by
  have he (b c : V) :
      w b * w c * (zFlag (pair (g a b) (g a c) (g b c)) : ℝ) =
        2 * (w b * ((g a b).toNat : ℝ) * w c) +
        2 * (w b * (w c * ((g a c).toNat : ℝ))) - 3 * (w b * w c) := by
    rw [z_eval]
    ring
  rw [Fintype.sum_prod_type, degreeMass]
  simp_rw [he]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hw₁]
  ring

private theorem mean_u (w : V → ℝ) (a : V) :
    (∑ t : V × V, w t.1 * w t.2 *
      (uFlag (pair (g a t.1) (g a t.2) (g t.1 t.2)) : ℝ)) = defectMass g w a := by
  simp only [Fintype.sum_prod_type, defectMass, u_eval]

private theorem discrepancy_le {w : V → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hw₁ : ∑ a, w a = 1) :
    10 * discrepancy g w ≤ pairCredit g w := by
  rw [discrepancy, pairCredit, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := two_biases (fun t : V × V => w t.1 * w t.2)
    (fun t => pair (g a t.1) (g a t.2) (g t.1 t.2))
  rw [mean_z g hw₁, mean_u g] at h
  rw [mul_left_comm]
  simpa only [Fintype.sum_prod_type, Finset.mul_sum, pairTerm, mul_assoc]
    using mul_le_mul_of_nonneg_left h (hw a)

/-- The weighted degree must be near 3/4 and the weight of edges among
nonneighbors must be small whenever the sparse probability is near 1/64. -/
theorem stability (hg : ∀ a b, g a b = g b a)
    (hfree : ∀ a b c d e : V,
      ¬ (g a b && g a c && g a d && g a e && g b c && g b d && g b e &&
        g c d && g c e && g d e) = true)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1) :
    discrepancy g w ≤ 1600000 * (sparseProbability g w - 1 / 64) := by
  linarith only [credit_le g psd_T hg hfree w hw hw₁, discrepancy_le g hw hw₁]

end
end D9
