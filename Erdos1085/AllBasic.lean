import Erdos1085.SmallUpper
import Erdos1085.SmallLower
import Erdos1085.GeneralLower
import Erdos1085.Main

/-!
# Translating the two linear bounds into a single exact count

For fixed d and n the layer h is the quotient n / (2d). Both
supporting lines apply throughout the layer. The lower construction
achieves one of them, including the endpoints.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

/-- Exceptional pairs in the optimal even-dimensional spherical configuration. -/
def lenzLoss (d n : ℕ) : ℕ :=
  let h := n / (2*d)
  max ((4*h)*n - h*(4*h+3)*d) ((4*h+1)*n - (h+1)*(4*h+1)*d)

/-- The unrestricted formula allows the simplex and its reflection near d. -/
def exactLoss (d n : ℕ) : ℕ :=
  if n ≤ d + 1 then 0 else if n = d + 2 then 1 else lenzLoss d n

/-- Integer division chooses a layer containing the required cardinality. -/
theorem layer_range {d n : ℕ} (hd : 0 < d) :
    2 * (n / (2*d)) * d ≤ n ∧ n < (2 * (n / (2*d)) + 2) * d := by
  have ha := Nat.div_mul_le_self n (2*d)
  have hb := Nat.mod_add_div n (2*d)
  have hc := Nat.mod_lt n (show 0 < 2*d by omega)
  constructor <;> linarith only [ha, hb, hc]

theorem layer_pos {d n : ℕ} (hd : 0 < d) (hn : 2*d ≤ n) : 1 ≤ n / (2*d) := by
  apply (Nat.le_div_iff_mul_le (by omega)).2
  simpa using hn

theorem exactLoss_small {d n : ℕ} (hn : n < 2*d) :
    exactLoss d n = (if n ≤ d + 1 then 0 else if n = d + 2 then 1 else n-d) := by
  simp [exactLoss, lenzLoss, Nat.div_eq_of_lt hn]

theorem exactLoss_large {d n : ℕ} (hd : 3 ≤ d) (hn : 2*d ≤ n) :
    exactLoss d n = lenzLoss d n := by
  unfold exactLoss
  split_ifs <;> omega

/-- Translate a maximum in unordered-pair form into a pure Mathlib statement.
The count conversion is the one in Moreno Ruiz's original statement. -/
theorem ordered_maximum (d n a : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d)) → Prop)
    (hu : ∀ s, #s = n → S s → unitDistNum s + a ≤ n.choose 2)
    (hl : ∃ s, #s = n ∧ S s ∧ unitDistNum s + a = n.choose 2) :
    IsGreatest {m : ℕ | ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧ S s ∧
        m = ((s ×ˢ s).filter (fun p => dist p.1 p.2 = 1)).card}
      (2 * (n.choose 2 - a)) := by
  have key : ∀ s : Finset (EuclideanSpace ℝ (Fin d)),
      ((s ×ˢ s).filter (fun p => dist p.1 p.2 = 1)).card = 2 * unitDistNum s := by
    intro s
    rw [two_mul_unitDistNum, dnum_eq_card]
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      exact ⟨⟨hx, hy, fun e => by simp [e] at h⟩, h⟩
    · rintro ⟨⟨hx, hy, _⟩, h⟩
      exact ⟨⟨hx, hy⟩, h⟩
  constructor
  · obtain ⟨s, hs, hp, he⟩ := hl
    exact ⟨s, hs, hp, by rw [key]; omega⟩
  · rintro _ ⟨s, hs, hp, rfl⟩
    have := hu s hs hp
    rw [key]
    omega

/-- Two upper bounds imply their maximum as a lower bound on losses. -/
theorem loss_upper {E : Type*} [MetricSpace E] {s : Finset E} {d n : ℕ}
    (hs : #s = n) (h : ℕ) (hh : h = n / (2*d))
    (ha : unitDistNum s + (4*h)*n ≤ n.choose 2 + h*(4*h+3)*d)
    (hb : unitDistNum s + (4*h+1)*n ≤ n.choose 2 + (h+1)*(4*h+1)*d) :
    unitDistNum s + lenzLoss d n ≤ n.choose 2 := by
  have hu := unitDistNum_le_choose s
  rw [hs] at hu
  unfold lenzLoss
  rw [← hh]
  dsimp only
  omega

/-- If either supporting line is attained, then the matching lower
bound follows in the formula with the maximum. -/
theorem loss_lower {E : Type*} [MetricSpace E] {s : Finset E} {d n : ℕ}
    (h : ℕ) (hh : h = n / (2*d))
    (he : unitDistNum s + (4*h)*n = n.choose 2 + h*(4*h+3)*d ∨
      unitDistNum s + (4*h+1)*n = n.choose 2 + (h+1)*(4*h+1)*d) :
    n.choose 2 ≤ unitDistNum s + lenzLoss d n := by
  unfold lenzLoss
  rw [← hh]
  dsimp only
  omega

/-- The known small-cardinality formula in every dimension. -/
theorem small_exact (d n : ℕ) (hn : n ≤ 2*d) :
    f d n + (if n ≤ d+1 then 0 else if n = d+2 then 1 else n-d) = n.choose 2 := by
  obtain ⟨s, hs, he⟩ := small_exists_points_all d n hn
  have hl := unitDistNum_le_f s hs
  have hu : f d n ≤ unitDistNum s := f_le fun t ht => by
    have h := short_upper_general t
    rw [ht, finrank_euclideanSpace_fin] at h
    omega
  omega

end Erdos1085
