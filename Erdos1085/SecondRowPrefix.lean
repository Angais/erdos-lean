import Erdos1085.BandShort
import Erdos1085.SecondRowPrefixCount

/-!
# A rank bound for each low-degree prefix

Restrict the rows to a set S of vertices with at most L − 2 neighbours.
Retain a basis of the columns of the resulting rectangular matrix. Each
retained column has at most L − 1 nonzero entries, whether or not its
index lies in S. Restriction to these columns preserves all linear
relations between rows. In particular any three or fewer rows are
still independent, so they collectively use at least as many columns.
-/

set_option autoImplicit false
open scoped Finset
open Module (finrank)
open Classical

namespace Erdos1085

universe u
variable {ι : Type u} [Fintype ι]

/-- A set of at most three rows must touch at least as many basis columns.
The map to the coordinates in Y is injective. Indeed any relation there
extends first to the retained columns and then to every column. -/
private theorem short_hall {κ : Type*} [Fintype κ]
    {M : Matrix ι ι ℝ} (hsymm : ∀ i j, M i j = M j i)
    (hshort : ShortFree M) {S : Finset ι}
    (N : Matrix S ι ℝ) (hN : ∀ i j, N i j = M i j) {a : κ → ι}
    (hspan : Submodule.span ℝ (Set.range (N.col ∘ a)) =
      Submodule.span ℝ (Set.range N.col))
    (X : Finset ι) (hX : X ⊆ S) (hx3 : #X ≤ 3) (Y : Finset κ)
    (hY : ∀ i ∈ X, ∀ j ∈ (Finset.univ : Finset κ), M i (a j) ≠ 0 → j ∈ Y) :
    #X ≤ #Y := by
  let f : X → S := fun i => ⟨i.val, hX i.property⟩
  let L : Matrix Y X ℝ := Matrix.of fun j i => M i (a j)
  have hinj : Function.Injective L.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have ha : ∀ j : κ, ∑ i : X, M i (a j) * x i = 0 := by
      intro j
      by_cases hj : j ∈ Y
      · exact congrFun hx ⟨j,hj⟩
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hzero : M i (a j) = 0 := by
          by_contra hn
          exact hj (hY i i.property j (Finset.mem_univ j) hn)
        rw [hzero, zero_mul]
    have hall : ∀ t : ι, ∑ i : X, N.col t (f i) * x i = 0 := by
      intro t
      have ht : N.col t ∈ Submodule.span ℝ (Set.range (N.col ∘ a)) := by
        rw [hspan]
        exact Submodule.subset_span (Set.mem_range_self t)
      refine Submodule.span_induction (p := fun v _ => ∑ i : X, v (f i) * x i = 0)
        ?_ ?_ ?_ ?_ ht
      · rintro _ ⟨j, rfl⟩
        simp only [Function.comp_apply, Matrix.col_apply, hN]
        exact ha j
      · simp
      · intro u v _ _ hu hv
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu, hv, add_zero]
      · intro b u _ hu
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu, mul_zero]
    let z : ι → ℝ := fun i => if h : i ∈ X then x ⟨i,h⟩ else 0
    have hz : z = 0 := by
      apply hshort X hx3 z
      · intro t
        rw [← Finset.sum_subset (Finset.subset_univ X) (fun i _ hi => by simp [z,hi]),
          ← Finset.sum_coe_sort X]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hall t)
        rw [hsymm, Matrix.col_apply, hN]
        simp [z, f]
      · intro i hi
        simp [z, hi]
    funext i
    simpa [z] using congrFun hz i.val
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- The columns labelled by S use at most L − 2 off-diagonal entries
and one diagonal. All others omit the diagonal. -/
private theorem prefix_col_bound {M : Matrix ι ι ℝ} {L : ℕ}
    (hsymm : ∀ i j, M i j = M j i)
    (hdegree : ∀ i, #{j : ι | adjM M i j} < L)
    {S : Finset ι} (hS : ∀ i ∈ S, #{j : ι | adjM M i j} + 1 < L) (j : ι) :
    #{i ∈ S | M i j ≠ 0} < L := by
  let A : Finset ι := {i : ι | adjM M j i}
  have away : ∀ i, M i j ≠ 0 → i ≠ j → i ∈ A := by
    intro i hi hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne, by rwa [hsymm]⟩
  by_cases hj : j ∈ S
  · have hs : {i ∈ S | M i j ≠ 0} ⊆ insert j A := by
      intro i hi
      by_cases h : i = j
      · exact Finset.mem_insert.mpr (.inl h)
      · exact Finset.mem_insert_of_mem (away i (Finset.mem_filter.mp hi).2 h)
    exact lt_of_le_of_lt ((Finset.card_le_card hs).trans (Finset.card_insert_le j A)) (hS _ hj)
  · refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdegree j)
    intro i hi
    obtain ⟨hiS, hn⟩ := Finset.mem_filter.mp hi
    exact away i hn (fun h => hj (h ▸ hiS))

/-- Extract a support pattern on a column basis of the restricted matrix. -/
private theorem prefix_pattern {M : Matrix ι ι ℝ} {L : ℕ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hlt : ∀ i j, i ≠ j → M i j < 1)
    (hdegree : ∀ i, #{j : ι | adjM M i j} < L)
    (hker : ∀ x : ι → ℝ, (∀ i, ∑ j, M i j * x j = 0) → ∑ i, x i = 0)
    (S : Finset ι) (hS : ∀ i ∈ S, #{j : ι | adjM M i j} + 1 < L) :
    ∃ (κ : Type u) (T : Finset κ) (R : ι → κ → Prop),
      #T = finrank ℝ (Submodule.span ℝ ((fun i : ι => M i) '' (S : Set ι))) ∧
      (∀ j ∈ T, #{i ∈ S | R i j} < L) ∧
      (∀ X ⊆ S, #X ≤ 3 → ∀ Y : Finset κ, (∀ i ∈ X, ∀ j ∈ T, R i j → j ∈ Y) → #X ≤ #Y) := by
  let N : Matrix S ι ℝ := Matrix.of fun i j => M i j
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ N.col
  let : Fintype κ := Fintype.ofInjective a ha
  have row_range : Set.range N.row = (fun i : ι => M i) '' (S : Set ι) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩, rfl⟩
  have dim : #(Finset.univ : Finset κ) =
      finrank ℝ (Submodule.span ℝ ((fun i : ι => M i) '' (S : Set ι))) := by
    rw [Finset.card_univ, ← finrank_span_eq_card hli, hspan, ← N.rank_eq_finrank_span_cols,
      N.rank_eq_finrank_span_row, row_range]
  refine ⟨κ, Finset.univ, fun i j => M i (a j) ≠ 0, dim, ?_,
    short_hall hsymm (short_of_sum_zero hsymm hdiag hlt hker) N (fun _ _ => rfl) hspan⟩
  intro j _
  convert prefix_col_bound hsymm hdegree hS (a j) using 1
  congr 1
  ext i
  simp

/-- Among rows of positive degree deficit, rank captures at least a
fraction 2/L of every subset. -/
theorem prefix_global {M : Matrix ι ι ℝ} {L : ℕ} (hL : 4 ≤ L)
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hlt : ∀ i j, i ≠ j → M i j < 1)
    (hdegree : ∀ i, #{j : ι | adjM M i j} < L)
    (hker : ∀ x : ι → ℝ, (∀ i, ∑ j, M i j * x j = 0) → ∑ i, x i = 0)
    (S : Finset ι) (hS : ∀ i ∈ S, #{j : ι | adjM M i j} + 1 < L) :
    2 * #S ≤ L * finrank ℝ (Submodule.span ℝ ((fun i : ι => M i) '' (S : Set ι))) := by
  obtain ⟨κ, T, R, hdim, hcol, hsmall⟩ := prefix_pattern hsymm hdiag hlt hdegree hker S hS
  rw [← hdim]
  exact count_prefix_global hL S T R hcol hsmall

/-- At L = 5, counting doubletons as well improves the rank fraction
to seven sixteenths. -/
theorem second_prefix_strong {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hlt : ∀ i j, i ≠ j → M i j < 1)
    (hdegree : ∀ i, #{j : ι | adjM M i j} ≤ 4)
    (hker : ∀ x : ι → ℝ, (∀ i, ∑ j, M i j * x j = 0) → ∑ i, x i = 0)
    (S : Finset ι) (hS : ∀ i ∈ S, #{j : ι | adjM M i j} ≤ 3) :
    7 * #S ≤ 16 * finrank ℝ (Submodule.span ℝ ((fun i : ι => M i) '' (S : Set ι))) := by
  obtain ⟨κ, T, R, hdim, hcol, hsmall⟩ := prefix_pattern (L := 5) hsymm hdiag hlt
    (fun i => Nat.lt_succ_of_le (hdegree i)) hker S
    (fun i hi => Nat.succ_lt_succ (Nat.lt_succ_of_le (hS i hi)))
  rw [← hdim]
  exact second_count_prefix S T R (fun j hj => Nat.le_of_lt_succ (hcol j hj)) hsmall

/-- The weaker form used in the basic counting argument. -/
theorem second_prefix {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hlt : ∀ i j, i ≠ j → M i j < 1)
    (hdegree : ∀ i, #{j : ι | adjM M i j} ≤ 4)
    (hker : ∀ x : ι → ℝ, (∀ i, ∑ j, M i j * x j = 0) → ∑ i, x i = 0)
    (S : Finset ι) (hS : ∀ i ∈ S, #{j : ι | adjM M i j} ≤ 3) :
    2 * #S ≤ 5 * finrank ℝ (Submodule.span ℝ ((fun i : ι => M i) '' (S : Set ι))) := by
  have := second_prefix_strong hsymm hdiag hlt hdegree hker S hS
  omega

end Erdos1085

#print axioms Erdos1085.prefix_global
#print axioms Erdos1085.second_prefix_strong
#print axioms Erdos1085.second_prefix
