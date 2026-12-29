import ErdosNotes.P1087.Integration
import ErdosNotes.P1087.Certificate
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Sharp lower bound for sparse samples in a five-clique-free graph

The theorem `weighted` is homogeneous and uses an explicit Boolean graph.
The theorem `weighted_cliqueFree` uses the ordinary Mathlib graph predicate.
The uniformly weighted complete graph on four vertices attains equality.
-/

namespace D9

set_option autoImplicit false

noncomputable section
variable {V : Type}

/-- Boolean form of the adjacency relation, for the finite inequality. -/
def edgeBit (G : SimpleGraph V) (a b : V) : Bool := by
  classical
  exact decide (G.Adj a b)

@[simp] theorem edgeBit_eq_true (G : SimpleGraph V) (a b : V) :
    edgeBit G a b = true ↔ G.Adj a b := by
  classical
  simp [edgeBit]

theorem edgeBit_symm (G : SimpleGraph V) (a b : V) :
    edgeBit G a b = edgeBit G b a := by
  rw [Bool.eq_iff_iff, edgeBit_eq_true, edgeBit_eq_true, G.adj_comm]

/-- A tuple violating the ten-bit test would define a copy of the complete
graph, since its ten edges already force the five positions to be distinct. -/
theorem no_complete_tuple (G : SimpleGraph V) (hG : G.CliqueFree 5)
    (a b c d e : V) :
    ¬ (edgeBit G a b && edgeBit G a c && edgeBit G a d && edgeBit G a e &&
       edgeBit G b c && edgeBit G b d && edgeBit G b e &&
       edgeBit G c d && edgeBit G c e && edgeBit G d e) = true := by
  intro h
  simp only [Bool.and_eq_true, edgeBit_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hae⟩, hbc⟩, hbd⟩, hbe⟩, hcd⟩, hce⟩, hde⟩ := h
  let x : Fin 5 → V := ![a, b, c, d, e]
  have hadj : ∀ i j, i ≠ j → G.Adj (x i) (x j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hij rfl) | assumption | exact SimpleGraph.Adj.symm (by assumption)
  have hc : (SimpleGraph.completeGraph (Fin 5)).Copy G :=
    ⟨⟨x, fun {i j} hij => hadj i j hij.ne⟩,
      fun i j heq => Classical.byContradiction fun hij => (hadj i j hij).ne heq⟩
  exact (SimpleGraph.cliqueFree_iff_isEmpty_copy_top_fin.mp hG).elim hc

/-- Equality in the bound for the balanced complete four-partite example,
represented by the four vertices of a uniformly weighted complete graph. -/
theorem sharp_example :
    sparseProbability (fun i j : Fin 4 => decide (i ≠ j)) (fun _ => 1/4) = 1/64 := by
  have heq : ∀ a b c d : Fin 4,
      good (decide (a ≠ b)) (decide (a ≠ c)) (decide (a ≠ d))
           (decide (b ≠ c)) (decide (b ≠ d)) (decide (c ≠ d)) =
        if a = b ∧ a = c ∧ a = d then 1 else 0 := by decide +kernel
  unfold sparseProbability
  simp only [heq, ite_and]
  simp [apply_ite, Finset.sum_ite_eq, Finset.mem_univ]
  norm_num

theorem sharp_graph :
    (SimpleGraph.completeGraph (Fin 4)).CliqueFree 5 ∧
    (∑ _ : Fin 4, (1 : ℝ) / 4) = 1 ∧
    sparseProbability (edgeBit (SimpleGraph.completeGraph (Fin 4))) (fun _ => 1/4) = 1/64 := by
  refine ⟨?_, ?_, ?_⟩
  · apply SimpleGraph.cliqueFree_of_card_lt
    simp
  · norm_num
  · have h : edgeBit (SimpleGraph.completeGraph (Fin 4)) =
        fun i j : Fin 4 => decide (i ≠ j) := by
      funext i j
      rw [Bool.eq_iff_iff, edgeBit_eq_true, decide_eq_true_eq]
      rfl
    rw [h]
    exact sharp_example

variable [Fintype V]

/-- At least a 1/64 share of the total mass of ordered four-tuples
spans at most one edge on its six pairs of positions. -/
theorem weighted (g : V → V → Bool) (hg : ∀ a b, g a b = g b a)
    (hfree : ∀ a b c d e : V,
      ¬ (g a b && g a c && g a d && g a e && g b c && g b d && g b e &&
        g c d && g c e && g d e) = true)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a, w a)^4 / 64 ≤ sparseProbability g w :=
  weighted_mass_of_psd g psd_P psd_T hg hfree w hw

/-- Four independent samples from any probability distribution on a
finite K₅-free simple graph span at most one edge with probability at
least 1/64. Samples may coincide. -/
theorem weighted_cliqueFree (G : SimpleGraph V) (hG : G.CliqueFree 5)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1) :
    (1 : ℝ) / 64 ≤ sparseProbability (edgeBit G) w :=
  weighted_of_psd _ psd_P psd_T (edgeBit_symm G) (no_complete_tuple G hG) w hw hw₁

end
end D9
