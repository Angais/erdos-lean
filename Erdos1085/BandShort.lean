import Erdos1085.BandCommon

set_option autoImplicit false

open scoped Finset

namespace Erdos1085

variable {ι : Type*} [Fintype ι]

/-- A symmetric matrix with diagonal one and smaller off-diagonal entries has no
kernel vector of support at most three except zero if every kernel vector sums to zero.
Subtracting the matrix from the all-ones matrix preserves the kernel on that hyperplane.
On a three-element support, the resulting principal block has determinant twice the
product of its three upper-triangular entries, all strictly positive. -/
theorem short_of_sum_zero {M : Matrix ι ι ℝ} (hsymm : ∀ i j, M i j = M j i)
    (hdiag : ∀ i, M i i = 1) (hlt : ∀ i j, i ≠ j → M i j < 1)
    (hker : ∀ x : ι → ℝ, (∀ i, ∑ j, M i j * x j = 0) → ∑ i, x i = 0) :
    ShortFree M := by
  classical
  intro T hT x hx hvan
  have hz := hker x hx
  have row : ∀ i, ∑ j ∈ T, (1 - M i j) * x j = 0 := by
    intro i
    rw [Finset.sum_subset (Finset.subset_univ T)]
    · simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hz, hx, sub_zero]
    · intro j _ hj
      rw [hvan j hj, mul_zero]
  have entry : ∀ i j, i ≠ j → 1 - M i j ≠ 0 :=
    fun i j h => ne_of_gt (sub_pos.mpr (hlt i j h))
  have inT : ∀ i ∈ T, x i = 0 := by
    rcases (show #T = 0 ∨ #T = 1 ∨ #T = 2 ∨ #T = 3 by omega) with ht | ht | ht | ht
    · simp [Finset.card_eq_zero.mp ht]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ht
      rw [← Finset.sum_subset (Finset.subset_univ {i}) (fun j _ hj => hvan j hj),
        Finset.sum_singleton] at hz
      simp [hz]
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp ht
      have ei := row i
      have ej := row j
      simp only [Finset.sum_pair hij, hdiag, sub_self, zero_mul, zero_add, add_zero] at ei ej
      have hxi := (mul_eq_zero.mp ej).resolve_left (entry j i hij.symm)
      have hxj := (mul_eq_zero.mp ei).resolve_left (entry i j hij)
      simp [hxi, hxj]
    · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp ht
      have ei := row i
      have ej := row j
      have ek := row k
      have his : i ∉ ({j, k} : Finset ι) := by simp [hij, hik]
      simp only [Finset.sum_insert his, Finset.sum_pair hjk, hdiag, sub_self, zero_mul,
        zero_add, add_zero, hsymm j i, hsymm k i, hsymm k j] at ei ej ek
      -- Eliminate the other two entries by combining the three rows.
      have hprod : 2 * (1 - M i j) * (1 - M i k) * x i = 0 := by
        linear_combination (1 - M i k) * ej + (1 - M i j) * ek - (1 - M j k) * ei
      have hxi := (mul_eq_zero.mp hprod).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero (entry i j hij)) (entry i k hik))
      rw [hxi, mul_zero, zero_add] at ej ek
      have hxj := (mul_eq_zero.mp ek).resolve_left (entry j k hjk)
      have hxk := (mul_eq_zero.mp ej).resolve_left (entry j k hjk)
      simp [hxi, hxj, hxk]
  funext i
  exact if h : i ∈ T then inT i h else hvan i h

end Erdos1085
