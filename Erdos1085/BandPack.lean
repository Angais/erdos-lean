import Erdos1085.BandSum

/-!
# Equality in the component bound

If a closed block has twice its nullity equal to its order, every component
also has equality. Thus the cubic edge count is preserved by taking unions.
-/

open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {ι : Type*} [Fintype ι]

theorem band_closed_pack {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    (hcomp : ∀ U, IsComp (adjM M) U →
      2 * finrank ℝ (kerOn M U) ≤ #U ∧
      (2 * finrank ℝ (kerOn M U) = #U → deg2 (adjM M) U = 3 * #U))
    (U : Finset ι) (hU : Closed (adjM M) U) :
    2 * finrank ℝ (kerOn M U) ≤ #U ∧
    (2 * finrank ℝ (kerOn M U) = #U → deg2 (adjM M) U = 3 * #U) := by
  refine band_closed_induction hsymm
    (fun m k a => 2 * k ≤ m ∧ (2 * k = m → a = 3 * m)) ?_ hcomp U hU
  rintro m k a n l b t ⟨hm, ha⟩ ⟨hn, hb⟩ ht
  constructor
  · omega
  · intro h
    rw [ha (by omega), hb (by omega), Nat.mul_add]


/-- Component constraints in terms of its order, nullity, and twice its number
of edges. Only nullity deficits 0, 1, and 2 require extra inequalities. -/
def BandBudget (m k b : ℕ) : Prop :=
  2 * k ≤ m ∧
  (2 * k = m → b = 3 * m) ∧
  (2 * k + 1 = m → 3 * m ≤ b + 5 ∨ 8 * m ≤ 3 * b) ∧
  (2 * k + 2 = m → 3 * m ≤ b + 10 ∨ 2 * m + 2 ≤ b)

/-- Lowering the nullity does not invalidate the inequalities. -/
theorem BandBudget.mono {m k b l : ℕ} (h : BandBudget m k b) (hl : l ≤ k) :
    BandBudget m l b := by
  unfold BandBudget at *
  omega

/-- Combining the four allowed low-deficit cases preserves the constraints. -/
theorem BandBudget.add {m k a n l b : ℕ} (h : BandBudget m k a)
    (g : BandBudget n l b) : BandBudget (m + n) (k + l) (a + b) := by
  unfold BandBudget at *
  omega

/-- The same inequalities hold for an arbitrary closed set. -/
theorem band_closed_budget {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    (hcomp : ∀ U, IsComp (adjM M) U →
      BandBudget #U (finrank ℝ (kerOn M U)) (deg2 (adjM M) U))
    (U : Finset ι) (hU : Closed (adjM M) U) :
    BandBudget #U (finrank ℝ (kerOn M U)) (deg2 (adjM M) U) :=
  band_closed_induction hsymm BandBudget (fun h g ht => (h.add g).mono ht) hcomp U hU

end Erdos1085
