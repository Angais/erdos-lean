import ErdosNotes.P1087.Upper
import ErdosNotes.P1087.Lenz
import ErdosNotes.P1087.Normalization

/-!
The extremal proportion for the dimension-nine variant of Erdős 1087.
-/

namespace D9

noncomputable section

open Filter Topology

/-- The possible numbers of unordered degenerate four-sets in an
injectively labelled n-point configuration in Euclidean nine-space. -/
def attainable (n : ℕ) : Set ℕ :=
  {z | ∃ X : Fin n → EuclideanSpace ℝ (Fin 9),
    Function.Injective X ∧ degenerateCount X = z}

private theorem bounded_attainable (n : ℕ) : BddAbove (attainable n) := by
  refine ⟨n.choose 4, ?_⟩
  rintro z ⟨X, _, rfl⟩
  unfold degenerateCount
  exact (Finset.card_filter_le _ _).trans (by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])

/-- The extremal count. Attainment is proved below. -/
def F9 (n : ℕ) : ℕ := sSup (attainable n)

theorem attains_F9 (n : ℕ) :
    ∃ X : Fin n → EuclideanSpace ℝ (Fin 9),
      Function.Injective X ∧ degenerateCount X = F9 n := by
  have hn : (attainable n).Nonempty := by
    let x := fun i : Fin n => (EuclideanSpace.equiv (Fin 9) ℝ).symm (fun _ => (i.val : ℝ))
    refine ⟨degenerateCount x, x, ?_, rfl⟩
    intro i j h
    have he := (EuclideanSpace.equiv (Fin 9) ℝ).symm.injective h
    exact Fin.ext (Nat.cast_injective (R := ℝ) (congrFun he 0))
  exact Nat.sSup_mem hn (bounded_attainable n)

theorem le_F9 {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 9))
    (hX : Function.Injective X) : degenerateCount X ≤ F9 n :=
  le_csSup (bounded_attainable n) (show degenerateCount X ∈ attainable n from ⟨X, hX, rfl⟩)

/-- The exact limiting proportion. The original problem is planar.
This theorem concerns the higher-dimensional question in dimension nine. -/
theorem limit_F9 :
    Tendsto (fun n : ℕ => (F9 n : ℝ) / (n.choose 4 : ℝ)) atTop
      (𝓝 (1 - (3 * p4^2 - 2 * p4^3))) := by
  change Tendsto _ _ (𝓝 (1 - m4))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨A, hA⟩ := rainbow_lower (ε/3) hδ
  obtain ⟨B, hB⟩ := lenz (ε/3) hδ
  obtain ⟨C, hC⟩ := exists_nat_gt (6 / (ε/3))
  refine ⟨4 + A + B + C, ?_⟩
  intro n hn
  have h4 : 4 ≤ n := by omega
  have h6 : 6/(n:ℝ) < ε/3 := by
    have hnp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hnp, mul_comm]
    exact (div_lt_iff₀ hδ).mp (hC.trans_le (Nat.cast_le.mpr (by omega)))
  have hclose (X : Fin n → EuclideanSpace ℝ (Fin 9)) :
      |(degenerateCount X : ℝ) / (n.choose 4 : ℝ) - (1 - rho X)| < ε / 3 := by
    have h := degenerate_close X (by simpa only [Fintype.card_fin] using h4)
    simp only [degenerateProportion, Fintype.card_fin] at h
    exact h.trans_lt h6
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨X,hX,hρ⟩ := hB n (by omega)
    have hle : (degenerateCount X : ℝ) / (n.choose 4 : ℝ) ≤
        (F9 n : ℝ) / (n.choose 4 : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_F9 X hX)) (by positivity)
    have hl := (abs_lt.mp (hclose X)).1
    linarith only [hle, hl, hρ, hε]
  · obtain ⟨X,hX,he⟩ := attains_F9 n
    have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 9)) ≤ 9 := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hρ := hA n (by omega) hd X hX
    have hu := (abs_lt.mp (hclose X)).2
    rw [he] at hu
    linarith only [hu, hρ, hε]

end
end D9
