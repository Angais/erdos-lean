import Erdos1085.BandCommon
import Erdos1085.UpperBound

/-!
Peeling a vertex incident with at least L exceptional pairs preserves
a lower bound of slope L on the number of such pairs. We count ordered pairs, as
in the definitions imported from Moreno Ruiz's formalization.
-/

set_option autoImplicit false

open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E]

open Classical in
/-- Splitting off the row and column of a point counts its neighbours twice. -/
private lemma nonUnit2_erase {P : Finset E} {p : E} (hp : p ∈ P) :
    nonUnit2 P = nonUnit2 (P.erase p) + 2 * #{q ∈ P | q ≠ p ∧ dist p q ≠ 1} := by
  let F : E → E → ℕ := fun x y => if y ≠ x ∧ dist x y ≠ 1 then 1 else 0
  have hsymm (x y : E) : F x y = F y x := by
    simp only [F, ne_comm (a := y) (b := x), dist_comm y x]
  have hcount (S : Finset E) : nonUnit2 S = ∑ x ∈ S, ∑ y ∈ S, F x y := by
    unfold nonUnit2 dnum
    simp only [Finset.card_filter, F, Ne]
  have hrow (x : E) : ∑ y ∈ P, F x y = ∑ y ∈ P.erase p, F x y + F p x := by
    rw [hsymm p x, Finset.sum_erase_add _ _ hp]
  rw [hcount, hcount, ← Finset.sum_erase_add P _ hp, Finset.sum_congr rfl fun x _ => hrow x,
    Finset.sum_add_distrib, Finset.card_filter]
  have hdiag : F p p = 0 := by simp [F]
  have hy : ∑ y ∈ P.erase p, F p y = ∑ y ∈ P, F p y := by
    simpa only [hdiag, add_zero] using Finset.sum_erase_add P (F p) hp
  rw [hy, add_assoc, two_mul]

open Classical in
/-- The support graph of the matrix uses the same neighbours as the distance count. -/
private lemma degree_distM {P : Finset E} (p : P) :
    #{q : P | adjM (distM P) p q} = #{q ∈ P | q ≠ (p : E) ∧ dist (p : E) q ≠ 1} := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_coe_sort P]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h : adjM (distM P) p q ↔ ((q : E) ≠ p ∧ dist (p : E) q ≠ 1) := by
    unfold adjM
    rw [distM_ne_zero]
    refine and_congr_left' ?_
    rw [ne_comm, Ne, Ne, Subtype.ext_iff]
  simp only [h]

open Classical in
/-- Delete vertices of high degree. The additive constants do not change. -/
theorem peel_general (L A B : ℕ)
    (hbase : ∀ Q : Finset E, (∀ i, #{j : Q | adjM (distM Q) i j} < L) →
      2 * L * #Q + A ≤ nonUnit2 Q + B)
    (P : Finset E) : 2 * L * #P + A ≤ nonUnit2 P + B := by
  induction P using Finset.strongInduction with
  | H P ih =>
    by_cases h : ∀ i, #{j : P | adjM (distM P) i j} < L
    · exact hbase P h
    push Not at h
    obtain ⟨p, hp⟩ := h
    rw [degree_distM p] at hp
    have hred := ih _ (Finset.erase_ssubset p.property)
    have hcard := Finset.card_erase_add_one p.property
    rw [nonUnit2_erase p.property, ← hcard, Nat.mul_add, Nat.mul_one]
    omega

/-- It suffices to prove the first bound for subcubic support graphs. -/
theorem peel_bound (d : ℕ)
    (hbase : ∀ Q : Finset E, SubcubicM (distM Q) → 8 * #Q ≤ nonUnit2 Q + 14 * d)
    (P : Finset E) : 8 * #P ≤ nonUnit2 P + 14 * d :=
  peel_general 4 0 (14 * d) (fun Q h => hbase Q (fun i => Nat.le_of_lt_succ (h i))) P

end Erdos1085
