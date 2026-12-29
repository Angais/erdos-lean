import ErdosNotes.P789.Residues
import ErdosNotes.P789.Threshold

/-!
# Parity reduction for the finite lower bounds

Dividing a nonzero host by its common power of two preserves all the
properties needed here. Once some term is odd, we can either use a
large residue class of odd integers or append an odd term to a strong
subset of the even integers.
-/

set_option autoImplicit false

namespace Erdos789
open Finset

/-- A host with a strong subset of size exactly k. -/
def HasStrong (A : Finset ℤ) (k : ℕ) : Prop :=
  ∃ B ⊆ A, B.card = k ∧ Strong B

theorem HasStrong.mono {A A' : Finset ℤ} {k : ℕ} (h : HasStrong A k) (hs : A ⊆ A') :
    HasStrong A' k := by
  obtain ⟨B, hb, hsize, hstrong⟩ := h
  exact ⟨B, hb.trans hs, hsize, hstrong⟩

theorem HasStrong.scale {A : Finset ℤ} {k : ℕ} (h : HasStrong A k) (d : ℤ)
    (hd : d ≠ 0) : HasStrong (A.image (d * ·)) k := by
  have hf : Function.Injective (d * ·) := fun _ _ he => mul_left_cancel₀ hd he
  obtain ⟨B, hb, hc, hB⟩ := h
  refine ⟨B.image (d * ·), image_subset_image hb,
    (card_image_of_injective B hf).trans hc, ?_⟩
  intro T ht S hs he
  obtain ⟨U, hu, rfl⟩ := subset_image_iff.mp ht
  obtain ⟨V, hv, rfl⟩ := subset_image_iff.mp hs
  rw [card_image_of_injective _ hf, card_image_of_injective _ hf]
  rw [sum_image hf.injOn, sum_image hf.injOn] at he
  change ∑ x ∈ U, d * x = ∑ x ∈ V, d * x at he
  rw [← mul_sum, ← mul_sum] at he
  exact hB U hu V hv (mul_left_cancel₀ hd he)

private theorem even_sum {B : Finset ℤ} (hb : ∀ x ∈ B, x % 2 = 0) :
    (∑ z ∈ B, z) % 2 = 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B hx ih =>
    rw [sum_insert hx, Int.add_emod, hb x (mem_insert_self _ _),
      ih (fun z hz => hb z (mem_insert_of_mem hz))]
    rfl

theorem Strong.append_odd {B : Finset ℤ} (h : Strong B)
    (hb : ∀ x ∈ B, x % 2 = 0) (y : ℤ) (hy : y % 2 = 1) : Strong (insert y B) := by
  intro T ht S hs he
  have step (R : Finset ℤ) (hr : R ⊆ insert y B) :
      ((∑ z ∈ R.erase y, z) % 2 = 0) ∧
      (((∑ z ∈ R, z) = ∑ z ∈ R.erase y, z ∧ R.card = (R.erase y).card) ∨
       ((∑ z ∈ R, z) = y + ∑ z ∈ R.erase y, z ∧ R.card = (R.erase y).card + 1)) := by
    refine ⟨even_sum (fun z hz => hb z (subset_insert_iff.mp hr hz)), ?_⟩
    by_cases hmem : y ∈ R
    · exact .inr ⟨(add_sum_erase R (fun z => z) hmem).symm, (card_erase_add_one hmem).symm⟩
    · exact .inl (by rw [erase_eq_of_notMem hmem]; exact ⟨rfl, rfl⟩)
  have hT := step T ht
  have hS := step S hs
  have hcard := h (T.erase y) (subset_insert_iff.mp ht)
    (S.erase y) (subset_insert_iff.mp hs) (by omega)
  omega

/-- To prove a lower bound on nonzero hosts it suffices to treat the
case where at least one entry is odd. Descent uses any host element. -/
theorem normalize {n k : ℕ} (hn : 0 < n)
    (base : ∀ A : Finset ℤ, 0 ∉ A → n ≤ A.card → (∃ x ∈ A, x % 2 = 1) → HasStrong A k)
    (A : Finset ℤ) (ha : 0 ∉ A) (hc : n ≤ A.card) : HasStrong A k := by
  have aux (m : ℕ) : ∀ (P : Finset ℤ) (x : ℤ), x ∈ P → x.natAbs = m →
      0 ∉ P → n ≤ P.card → HasStrong P k := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro P x hx hx' hp hpc
      by_cases hodd : ∃ y ∈ P, y % 2 = 1
      · exact base P hp hpc hodd
      have half (y : ℤ) (hy : y ∈ P) : 2 * (y / 2) = y := by
        have hne : y % 2 ≠ 1 := fun h => hodd ⟨y, hy, h⟩
        omega
      let Q := P.image (· / 2)
      have him : Q.image (2 * ·) = P := by
        ext t
        constructor
        · intro ht
          obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
          rwa [half v hv]
        · intro ht
          exact mem_image.mpr ⟨_, mem_image_of_mem (· / 2) ht, half t ht⟩
      have hq : 0 ∉ Q := by
        intro h0
        apply hp
        rw [← him]
        exact mem_image.mpr ⟨0, h0, by decide⟩
      have hqc : n ≤ Q.card := hpc.trans (by rw [← him]; exact card_image_le)
      have hx0 : x ≠ 0 := fun h => hp (h ▸ hx)
      have hlt : (x / 2).natAbs < m := by have := half x hx; omega
      have hsmall := ih _ hlt Q (x / 2) (mem_image_of_mem _ hx) rfl hq hqc
      exact him ▸ hsmall.scale 2 (by decide)
  obtain ⟨x, hx⟩ := card_pos.mp (hn.trans_le hc)
  exact aux _ A x hx rfl ha hc

/-- A guarantee for positive hosts extends to arbitrary nonzero hosts
by restricting to one sign and negating as necessary. -/
theorem one_sign {n k : ℕ}
    (h : ∀ A : Finset ℤ, (∀ x ∈ A, 0 < x) → n ≤ A.card → HasStrong A k)
    (A : Finset ℤ) (ha : 0 ∉ A) (hc : 2 * n - 1 ≤ A.card) :
    HasStrong A k := by
  let P := A.filter (fun x => 0 < x)
  let N := A.filter (fun x => ¬0 < x)
  have hsum : P.card + N.card = A.card := card_filter_add_card_filter_not _
  by_cases hp : n ≤ P.card
  · have h : HasStrong P k := h P (fun _ hx => (mem_filter.mp hx).2) hp
    exact h.mono (filter_subset _ _)
  have hf : Function.Injective ((-1 : ℤ) * ·) := fun _ _ he => mul_left_cancel₀ (by decide : (-1 : ℤ) ≠ 0) he
  have hn : HasStrong (N.image (-1 * ·)) k := by
    apply h
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hyA, hy'⟩ := mem_filter.mp hy
      have hne : y ≠ 0 := fun h => ha (h ▸ hyA)
      omega
    · rw [card_image_of_injective _ hf]
      omega
  have hn' := hn.scale (-1) (by decide)
  rw [image_image] at hn'
  simp only [Function.comp_def, neg_one_mul, neg_neg, image_id'] at hn'
  exact hn'.mono (filter_subset _ _)

/-- Six elements of one sign suffice for a strong four-set. -/
theorem nonzero_four (A : Finset ℤ) (ha : 0 ∉ A) (hc : 11 ≤ A.card) :
    HasStrong A 4 :=
  one_sign (n := 6) six_four A ha hc

/-- If r odd elements of one class modulo four suffice for a strong
(k+1)-set, then at most 2(r−1) odd elements need be discarded to reduce
the problem to finding a strong k-set in the even part. -/
theorem parity_step {n k r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (small : ∀ A : Finset ℤ, 0 ∉ A → n ≤ A.card → HasStrong A k)
    (odd : ∀ A : Finset ℤ, r ≤ A.card → ∀ c : ℤ, c = 1 ∨ c = 3 →
      (∀ x ∈ A, x % 4 = c) → HasStrong A (k + 1))
    (A : Finset ℤ) (ha : 0 ∉ A) (hc : n + 2 * (r - 1) ≤ A.card) :
    HasStrong A (k + 1) := by
  refine normalize (n := n + 2 * (r - 1)) (by omega) ?_ A ha hc
  intro P hp hpc ho
  let E := P.filter (fun x => x % 2 = 0)
  by_cases he : n ≤ E.card
  · obtain ⟨B, hb, hbc, hB⟩ := small E (fun h => hp (mem_filter.mp h).1) he
    obtain ⟨x, hx, hx'⟩ := ho
    have even : ∀ y ∈ B, y % 2 = 0 := fun y hy => (mem_filter.mp (hb hy)).2
    have hxB : x ∉ B := fun h => by have := even x h; omega
    exact ⟨insert x B, insert_subset hx (hb.trans (filter_subset _ _)),
      by rw [card_insert_of_notMem hxB, hbc], hB.append_odd even x hx'⟩
  let O := P.filter (fun x => ¬x % 2 = 0)
  let U := O.filter (fun x => x % 4 = 1)
  let V := O.filter (fun x => ¬x % 4 = 1)
  have hsum : E.card + O.card = P.card := card_filter_add_card_filter_not _
  have hsum' : U.card + V.card = O.card := card_filter_add_card_filter_not _
  by_cases hu : r ≤ U.card
  · exact (odd U hu 1 (.inl rfl) (fun x hx => (mem_filter.mp hx).2)).mono
      ((filter_subset _ _).trans (filter_subset _ _))
  apply (odd V (by omega) 3 (.inr rfl) ?_).mono
    ((filter_subset _ _).trans (filter_subset _ _))
  intro x hx
  obtain ⟨hxo, hx'⟩ := mem_filter.mp hx
  have := (mem_filter.mp hxo).2
  omega

theorem nonzero_five (A : Finset ℤ) (ha : 0 ∉ A) (hc : 21 ≤ A.card) :
    HasStrong A 5 :=
  parity_step (n := 11) (r := 6) (k := 4) (by decide) (by decide)
    nonzero_four six_five A ha hc

/-- Removing zero costs at most one element, and a strong set is separating
under the nonempty-subset convention of the conjecture. -/
theorem lower_of_nonzero {n k : ℕ}
    (h : ∀ A : Finset ℤ, 0 ∉ A → n ≤ A.card → HasStrong A k)
    {m : ℕ} (hm : n + 1 ≤ m) : k ≤ subsetSumThreshold m := by
  have hbd : BddAbove {b | IsSubsetSumSeparatingCard m b} := by
    refine ⟨m, ?_⟩
    intro b hb
    let P := Ico (0 : ℤ) m
    have hc : P.card = m := by simp [P, Int.card_Ico]
    obtain ⟨B, hs, hc', _⟩ := hb P hc
    exact hc'.trans ((card_le_card hs).trans hc.le)
  apply le_csSup hbd
  intro A hc
  have hc' : n ≤ (A.erase 0).card := by
    rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨B, hb, hbc, hB⟩ := h (A.erase 0) (notMem_erase _ _) hc'
  exact ⟨B, hb.trans (erase_subset _ _), hbc.ge,
    fun T ht S hs _ _ => hB T ht S hs⟩

end Erdos789
