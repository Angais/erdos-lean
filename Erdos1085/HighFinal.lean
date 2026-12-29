import Erdos1085.HighBasis
import Erdos1085.HighCap
import Erdos1085.HighCapCount
import Erdos1085.HighCapPrincipal
import Erdos1085.HighCounts
import Erdos1085.HighFinalArith
import Erdos1085.HighStrongPair
import Erdos1085.HighTail
import Erdos1085.SecondRowTriple

/-!
# A uniform sparse matrix bound by averaging over thresholds

Choose a basis maximizing the number of singleton columns. A one-row
exchange controls the sum of the capped degrees at any pair of positions
used in a row expansion. Apply the principal submatrix count at every
cutoff and average. This removes any upper bound on the slope.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)

namespace Erdos1085
open High SecondRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- At the higher slopes, a distance matrix whose kernel sums to zero
forces the cardinality to lie strictly below the transition point. -/
theorem high_nonsphere_transition (P : Finset E) {L e : ℕ} (hL : 3 ≤ L)
    (hd : 2 * (finrank ℝ E + 2) ≤ 3 * L + 4)
    (hfirst : 2 * (finrank ℝ E + 2) + 20 < 4*L + 3*e)
    (hlast : 16*L + 9*finrank ℝ E + 63 < L*finrank ℝ E + 9*e)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < L)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    2 * #P < L * finrank ℝ E + e := by
  by_contra! hbad
  obtain ⟨hsymm,hdiag,hlt⟩ := matrix_data P
  have hshort := short_of_sum_zero hsymm hdiag hlt hker
  let : DecidableEq P := fun i j => Classical.propDecidable (i = j)
  let M := distM P
  have hrow : ∀ i, #(row M i) ≤ L := fun i => by
    rw [row_size hdiag]
    exact hdegree i
  obtain ⟨B,c,hli,hspan,hexp,hswap⟩ := high_basis M
  have hfree : Free M B := restrict_short hshort hspan
  have hr := card_le_dim hli
  have hp : #(singles M B) ≤ #B :=
    (singleton_bound hfree).trans (Finset.card_filter_le _ _)
  obtain ⟨_,h3,hq,_,_⟩ := high_counts hfree hrow
  rw [Fintype.card_coe] at h3
  have hp' := cap_singletons hL hr hfirst hbad hp h3 hq
  obtain ⟨hc1,hc2⟩ := high_cap hfree hrow hp' (by omega)
  refine cap_impossible hr hlast hbad hp' h3 hc1 hc2 ?_
  refine high_tail B (Finset.univ \ B) (cap M B L) (u M B) hL
    (fun _ _ => min_le_left _ _) (cap_outside hsymm hrow B) ?_
  intro s _ _
  refine high_cap_count hrow (high_cap_principal hsymm hdiag hlt hexp ?_)
  intro v _ hv
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  by_contra hne
  obtain ⟨hi',hi''⟩ := Finset.mem_inter.mp hi
  obtain ⟨hj',hj''⟩ := Finset.mem_inter.mp hj
  have ei : s < cap M B L i := (Finset.mem_filter.mp hi'').2
  have ej : s < cap M B L j := (Finset.mem_filter.mp hj'').2
  have eh := high_strong_pair hfree hrow hexp hswap v i j hi' hj' hne
  omega

/-- Uniform high-slope estimate, including the boundary in dimension 30. -/
theorem high_nonsphere30 (P : Finset E) {L : ℕ} (hd : 30 ≤ finrank ℝ E)
    (h24 : 24 ≤ L) (hL : 2 * (finrank ℝ E + 2) ≤ 3 * L)
    (hdegree : ∀ i, #{j : P | adjM (distM P) i j} < L)
    (hker : ∀ x : P → ℝ, (∀ i, ∑ j, distM P i j * x j = 0) → ∑ i, x i = 0) :
    2 * #P < L * finrank ℝ E :=
  high_nonsphere_transition P (by omega) (by omega) (by omega)
    (cap_last hd h24) hdegree hker

#print axioms high_nonsphere30

end Erdos1085
