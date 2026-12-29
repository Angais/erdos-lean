import Erdos1011.Code

/-!
# A cutoff two colors lower

The height at k is the first order supporting a triangle-free graph
needing at least k colors. We compute this by finite Boolean tests, with
a proved stopping bound. Only the height at r−2 is used to compute the
threshold at r.
-/

namespace Erdos1011
open SimpleGraph

def Feasible (k m : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin m), G.CliqueFree 3 ∧ k ≤ G.chromaticNumber

instance feasible_decidable (k m : ℕ) : Decidable (Feasible k m) := by
  let test (e : Bits m) :
      Decidable ((Code.graph e).CliqueFree 3 ∧ (0 < k → ¬(Code.graph e).Colorable (k-1))) := by
    letI := Code.triangleTest (Code.graph e)
    letI := Code.paintTest (Code.graph e) (k-1)
    infer_instance
  letI := test
  apply decidable_of_iff (∃ e : Bits m, (Code.graph e).CliqueFree 3 ∧
    (0 < k → ¬(Code.graph e).Colorable (k-1)))
  constructor
  · rintro ⟨e,ht,hc⟩
    refine ⟨Code.graph e,ht,?_⟩
    by_cases h : 0 < k
    · exact (color_threshold h).mpr (hc h)
    · simp [Nat.eq_zero_of_not_pos h]
  · rintro ⟨G,ht,hc⟩
    obtain ⟨x,hx⟩ := Code.onto (⟨G,∅,∅,∅,∅⟩ : Row m)
    have he : Code.graph x.1 = G := congrArg Row.core hx
    refine ⟨x.1,he.symm ▸ ht,fun h => ?_⟩
    rw [he]
    exact (color_threshold h).mp hc

theorem feasible_exists (k : ℕ) : ∃ m, Feasible k m :=
  ⟨2^k-1,exists_witness k⟩

def height (k : ℕ) := Nat.find (feasible_exists k)

theorem height_spec (k : ℕ) : Feasible k (height k) := Nat.find_spec _

theorem height_min {k m : ℕ} (h : Feasible k m) : height k ≤ m :=
  Nat.find_min' (feasible_exists k) h

theorem height_bound (k : ℕ) : height k ≤ 2^k-1 := height_min (exists_witness k)

def cutoff (r : ℕ) : ℕ := 7 * (height (r-2) + 1)

theorem threshold_envelope {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    IsLeast (thresholds r n) (envelope r n (cutoff r)) := by
  obtain ⟨W,ht,hc⟩ := height_spec (r-2)
  exact threshold_with_witness hr n W ht hc

end Erdos1011
