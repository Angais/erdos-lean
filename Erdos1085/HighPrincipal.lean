import Erdos1085.HighAvgDefs

/-!
# Counting a principal block on selected positions

Each row on this block is a multiple of one of the retained rows.
Its retained position and the sign of the multiplier determine the row
index, by symmetry and the strict off-diagonal bound. This gives an
injection into two copies of the retained positions.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085.High
open Erdos1085.SecondRow

variable {ι : Type*} {M : Matrix ι ι ℝ} {B I Q : Finset ι} {c : ι → ι → ℝ}

/-- A nonzero summand in a column of the block uses a selected position. -/
private lemma summand_mem {v i j : ι} (hcol : ∀ j ∈ Q, col M B j ⊆ I)
    (hi : i ∈ B) (hj : j ∈ Q) (hne : c v i * M i j ≠ 0) :
    i ∈ supp B c v ∩ I := by
  obtain ⟨hc, hm⟩ := mul_ne_zero_iff.mp hne
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hi, hc⟩,
    hcol j hj (Finset.mem_filter.mpr ⟨hi, hm⟩)⟩

/-- The diagonal entry supplies a retained position. The incidence
estimate ensures that no other position contributes on the entire block. -/
private lemma principal_factor (hdiag : ∀ i, M i i = 1)
    (hexp : ∀ v j, M v j = ∑ i ∈ B, c v i * M i j)
    (hcol : ∀ j ∈ Q, col M B j ⊆ I)
    (hinc : ∀ v ∈ Q, #(supp B c v ∩ I) ≤ 1) (v : Q) :
    ∃ i : I, ∀ j ∈ Q, M v j = c v i * M i j := by
  have hn : ∑ i ∈ B, c v i * M i v ≠ 0 := by
    rw [← hexp, hdiag]
    exact one_ne_zero
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have him := summand_mem hcol hi v.property hne
  refine ⟨⟨i, (Finset.mem_inter.mp him).2⟩, ?_⟩
  intro j hj
  rw [hexp]
  refine Finset.sum_eq_single_of_mem i hi ?_
  intro k hk hki
  by_contra hn'
  exact hki (Finset.card_le_one.mp (hinc v v.property) k (summand_mem hcol hk hj hn') i him)

/-- Two multipliers of the same sign coincide when the two diagonal
entries are one and the two off-diagonal entries agree. -/
private lemma same_factor {x y s t : ℝ} (hx : x * s = 1) (hy : y * t = 1)
    (hxy : x * t = y * s) (hsg : 0 < x ↔ 0 < y) : x = y := by
  have hsq : x ^ 2 = y ^ 2 := by
    calc
      x ^ 2 = x * x * (y * t) := by rw [hy, mul_one, sq]
      _ = (x * t) * (x * y) := by ring
      _ = (y * s) * (x * y) := by rw [hxy]
      _ = y * y * (x * s) := by ring
      _ = y ^ 2 := by rw [hx, mul_one, sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  by_cases hy' : 0 < y
  · linarith only [h, hy', hsg.mpr hy']
  · linarith only [h, hy', mt hsg.mp hy']

/-- If every column in Q uses only positions from I and every row in
Q uses at most one position from I in its expansion, Q has size at
most twice that of I. -/
theorem principal_block_count (hsymm : ∀ i j, M i j = M j i)
    (hdiag : ∀ i, M i i = 1) (hlt : ∀ i j, i ≠ j → M i j < 1)
    (hexp : ∀ v j, M v j = ∑ i ∈ B, c v i * M i j)
    (hcol : ∀ j ∈ Q, col M B j ⊆ I)
    (hinc : ∀ v ∈ Q, #(supp B c v ∩ I) ≤ 1) :
    #Q ≤ 2 * #I := by
  choose f hf using principal_factor hdiag hexp hcol hinc
  let code : Q → I × Bool := fun v => (f v, decide (0 < c v (f v)))
  have hinj : Function.Injective code := by
    intro v w h
    have hi : f v = f w := congrArg Prod.fst h
    have hsg : decide (0 < c v (f v)) = decide (0 < c w (f w)) := congrArg Prod.snd h
    rw [hi, decide_eq_decide] at hsg
    have hv := hf v
    rw [hi] at hv
    have he : c v (f w) = c w (f w) := same_factor
      ((hv v v.property).symm.trans (hdiag v))
      ((hf w w w.property).symm.trans (hdiag w))
      ((hv w w.property).symm.trans ((hsymm v w).trans (hf w v v.property))) hsg
    apply Subtype.ext
    by_contra hne
    have hvw := hv w w.property
    rw [he, ← hf w w w.property, hdiag] at hvw
    exact (hlt v w hne).ne hvw
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.mul_comm] using
    Fintype.card_le_of_injective code hinj

/-- Among the doubletons supported entirely on good positions, those
active on at most six singleton columns number at most twice the number
of good positions. -/
theorem high_principal [Fintype ι] {t : ℕ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hlt : ∀ i j, i ≠ j → M i j < 1)
    (hexp : ∀ v j, M v j = ∑ i ∈ B, c v i * M i j)
    (hinc : ∀ v, u M B v ≤ 6 → #(supp B c v ∩ goodAt M B t) ≤ 1) :
    #((columnsAt M B t).filter fun v => u M B v ≤ 6) ≤ 2 * #(goodAt M B t) :=
  principal_block_count hsymm hdiag hlt hexp
    (fun _ hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
    (fun v hv => hinc v (Finset.mem_filter.mp hv).2)

#print axioms high_principal

end Erdos1085.High
