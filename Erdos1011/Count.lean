import Erdos1011.Model

/-!
# Counting edges in the completed extension

The count is the sum of four terms. They come from the core, the two
families of labels and the disjoint pairs of opposite labels.
-/

namespace Erdos1011

open SimpleGraph Finset Sum

variable {V C L R : Type}

open scoped Classical in
noncomputable def flag (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem flag_false : flag False = 0 := by simp [flag]

private theorem oriented [Fintype V] (G : SimpleGraph V) :
    (∑ x, ∑ y, flag (G.Adj x y)) = 2 * G.edgeSet.ncard := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  rw [← G.card_neighborFinset_eq_degree x, neighborFinset_eq_filter, card_filter]
  exact sum_congr rfl fun y _ => by simp [flag]

private theorem count_mem [Fintype C] (A : Finset C) :
    (∑ a, flag (a ∈ A)) = A.card := by
  classical
  have hh : univ.filter (fun a => a ∈ A) = A := by ext; simp
  calc
    _ = #(univ.filter (fun a => a ∈ A)) := by
      rw [card_filter]
      exact sum_congr rfl fun a _ => by simp [flag]
    _ = _ := congrArg Finset.card hh

variable [Fintype C] [Fintype L] [Fintype R]

noncomputable def total (F : SimpleGraph C) (l : L → Finset C) (r : R → Finset C) :=
  F.edgeSet.ncard + (∑ x, (l x).card) + (∑ y, (r y).card) +
    ∑ x, ∑ y, flag (Disjoint (l x) (r y))

theorem count_completed (F : SimpleGraph C) (l : L → Finset C) (r : R → Finset C) :
    (completed F l r).edgeSet.ncard = total F l r := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [← oriented]
  change (∑ x, ∑ y, flag (link F l r x y)) = _
  simp only [Fintype.sum_sum_type, link, flag_false, sum_const_zero, sum_add_distrib]
  rw [oriented F, sum_comm (s := (univ : Finset C)) (t := (univ : Finset L))]
  rw [sum_comm (s := (univ : Finset C)) (t := (univ : Finset R))]
  rw [sum_comm (s := (univ : Finset R)) (t := (univ : Finset L))]
  simp only [count_mem, total]
  ring

/-- Transport along an equivalence preserves the edge count. -/
theorem ncard_iso {W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  rw [← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact f.card_edgeFinset_eq

theorem flag_le_one (p : Prop) : flag p ≤ 1 := by
  unfold flag
  split <;> decide

end Erdos1011
