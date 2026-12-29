import ErdosNotes.P789.Mixed
import ErdosNotes.P789.Parity
import Mathlib.Data.Finset.Sort

/-!
# Reduction of the ten-positive lemma to five terms of each parity

After removing common factors of two, six even terms give four strong
terms to which we can append any odd term. Six odd terms already give
five strong terms. Thus only five even and five odd terms need to be
considered. We sort the two classes separately.
-/

set_option autoImplicit false

namespace Erdos789
open Finset

/-- A counterexample with five even terms followed by five odd terms.
The even terms cannot contain a strong four-set. -/
def OddEvenBad (x : ℕ → ℤ) : Prop :=
  (∀ i < 10, 0 < x i) ∧
  (∀ i < 5, x i % 2 = 0) ∧
  (∀ i, 5 ≤ i → i < 10 → x i % 2 = 1) ∧
  (∀ i < 5, ∀ j < 5, i < j → x i < x j) ∧
  (∀ i, 5 ≤ i → i < 10 → ∀ j < 10, i < j → x i < x j) ∧
  (∀ B ⊆ ((Finset.range 5).image x), B.card = 4 → ¬Strong B) ∧
  (∀ B ⊆ ((Finset.range 10).image x), B.card = 5 → ¬Strong B)

private theorem sort_five (P : Finset ℤ) (hp : P.card = 5) :
    ∃ f : ℕ → ℤ, (∀ i < 5, f i ∈ P) ∧ ∀ i < 5, ∀ j < 5, i < j → f i < f j := by
  let f (i : ℕ) := if h : i < 5 then P.orderEmbOfFin hp ⟨i, h⟩ else 0
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    rw [show f i = P.orderEmbOfFin hp ⟨i, hi⟩ by simp [f, hi]]
    exact P.orderEmbOfFin_mem hp _
  · intro i hi j hj hij
    simp only [f, dite_eq_left hi, dite_eq_left hj]
    exact (P.orderEmbOfFin hp).strictMono (show (⟨i, hi⟩ : Fin 5) < ⟨j, hj⟩ from hij)

private theorem ten_odd_present (cert : ∀ x, ¬OddEvenBad x)
    (A : Finset ℤ) (hpos : ∀ x ∈ A, 0 < x) (hc : 10 ≤ A.card)
    (hodd : ∃ y ∈ A, y % 2 = 1) : HasStrong A 5 := by
  obtain ⟨y, hy, hy'⟩ := hodd
  let E := A.filter fun x => x % 2 = 0
  let O := A.filter fun x => ¬x % 2 = 0
  have heA : E ⊆ A := filter_subset _ _
  have hoA : O ⊆ A := filter_subset _ _
  have even (x : ℤ) (hx : x ∈ E) : x % 2 = 0 := (mem_filter.mp hx).2
  have odd (x : ℤ) (hx : x ∈ O) : x % 2 = 1 := by
    have := (mem_filter.mp hx).2
    omega
  have hs : E.card + O.card = A.card := card_filter_add_card_filter_not _
  by_contra hbad
  have h4 (B : Finset ℤ) (hb : B ⊆ E) (hcB : B.card = 4) (hB : Strong B) : False := by
    have hyB : y ∉ B := fun h => by have := even y (hb h); omega
    exact hbad ⟨insert y B, insert_subset hy (hb.trans heA),
      by rw [card_insert_of_notMem hyB, hcB], hB.append_odd (fun z hz => even z (hb hz)) y hy'⟩
  have he6 : ¬6 ≤ E.card := by
    intro h
    obtain ⟨B, hb, hcB, hB⟩ := six_four E (fun x hx => hpos x (heA hx)) h
    exact h4 B hb hcB hB
  have ho6 : ¬6 ≤ O.card := by
    intro h
    have : HasStrong O 5 := six_positive_odd O (fun x hx => hpos x (hoA hx)) odd h
    exact hbad (this.mono hoA)
  obtain ⟨f, hf, hfmono⟩ := sort_five E (by omega)
  obtain ⟨g, hg, hgmono⟩ := sort_five O (by omega)
  let x (i : ℕ) := if i < 5 then f i else g (i - 5)
  have he (i : ℕ) (hi : i < 5) : x i ∈ E := by
    simpa only [x, ite_eq_left hi] using hf i hi
  have ho (i : ℕ) (hi : 5 ≤ i) (hi' : i < 10) : x i ∈ O := by
    simpa only [x, ite_eq_right (not_lt.mpr hi)] using hg (i-5) (by omega)
  have hA (i : ℕ) (hi : i < 10) : x i ∈ A := by
    rcases lt_or_ge i 5 with h | h
    · exact heA (he i h)
    · exact hoA (ho i h hi)
  apply cert x
  refine ⟨fun i hi => hpos _ (hA i hi), fun i hi => even _ (he i hi),
    fun i hi hi' => odd _ (ho i hi hi'), ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    simpa only [x, ite_eq_left hi, ite_eq_left hj] using hfmono i hi j hj hij
  · intro i hi hi' j hj hij
    have hj' : 5 ≤ j := by omega
    simp only [x, ite_eq_right (not_lt.mpr hi), ite_eq_right (not_lt.mpr hj')]
    exact hgmono (i-5) (by omega) (j-5) (by omega) (by omega)
  · intro B hb hcB
    exact h4 B (hb.trans (image_subset_iff.mpr fun i hi => he i (mem_range.mp hi))) hcB
  · intro B hb hcB hB
    exact hbad ⟨B, hb.trans (image_subset_iff.mpr fun i hi => hA i (mem_range.mp hi)), hcB, hB⟩

/-- It suffices to rule out the sorted mixed counterexamples. Descent
on one positive element removes common factors of two. -/
theorem ten_positive_five (cert : ∀ x, ¬OddEvenBad x) (A : Finset ℤ)
    (hpos : ∀ x ∈ A, 0 < x) (hc : 10 ≤ A.card) :
    ∃ B ⊆ A, B.card = 5 ∧ Strong B := by
  have aux (m : ℕ) : ∀ (P : Finset ℤ) (x : ℤ), x ∈ P → x.natAbs = m →
      (∀ y ∈ P, 0 < y) → 10 ≤ P.card → HasStrong P 5 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro P x hx hx' hp hpc
      by_cases hodd : ∃ y ∈ P, y % 2 = 1
      · exact ten_odd_present cert P hp hpc hodd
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
      have hq : ∀ y ∈ Q, 0 < y := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
        have := hp z hz
        have := half z hz
        omega
      have hqc : 10 ≤ Q.card := hpc.trans (by rw [← him]; exact card_image_le)
      have hlt : (x / 2).natAbs < m := by
        have := hp x hx
        omega
      have hsmall := ih _ hlt Q (x / 2) (mem_image_of_mem _ hx) rfl hq hqc
      exact him ▸ hsmall.scale 2 (by decide)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
  exact aux _ A x hx rfl hpos hc

#print axioms ten_positive_five
end Erdos789
