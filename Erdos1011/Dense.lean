import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open SimpleGraph Finset

/-!
A dense edge in a graph with the maximum number of edges at a given
chromatic threshold. The comparison graph is the disjoint union of a
triangle-free witness and a balanced complete bipartite graph.
-/

namespace Erdos1011

/-- Transport a witness to the prescribed vertex set. -/
theorem realise_on_fin {V : Type} [Fintype V] {n k m : ℕ} (F : SimpleGraph V)
    (ht : F.CliqueFree 3) (hc : k ≤ F.chromaticNumber)
    (he : m ≤ F.edgeSet.ncard) (hn : Fintype.card V = n) :
    ∃ U : SimpleGraph (Fin n), U.CliqueFree 3 ∧ k ≤ U.chromaticNumber ∧ m ≤ U.edgeSet.ncard := by
  let e : V ≃ Fin n := Fintype.equivOfCardEq (by simpa using hn)
  let f := Iso.map e F
  refine ⟨F.map e, ht.comap f.isContained', hc.trans (chromaticNumber_mono_of_hom f.toHom), ?_⟩
  exact he.trans_eq (by simpa only [Nat.card_coe_set_eq] using Nat.card_congr f.mapEdgeSet)

private lemma bipartite_sum_free {h a b : ℕ} {H : SimpleGraph (Fin h)} (hH : H.CliqueFree 3) :
    (H ⊕g completeBipartiteGraph (Fin a) (Fin b)).CliqueFree 3 := by
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp hs
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> rcases z with z | (z | z) <;>
    simp at hxy hxz hyz
  exact hH _ (is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

/-- The comparison graph contributes at least the edges across its two extra parts. -/
private lemma comparison {n h r a b : ℕ} (H : SimpleGraph (Fin h)) (hn : h + (a + b) = n)
    (hH : H.CliqueFree 3) (hc : r ≤ H.chromaticNumber) :
    ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧ r ≤ F.chromaticNumber ∧
      a * b ≤ F.edgeSet.ncard := by
  let B := completeBipartiteGraph (Fin a) (Fin b)
  refine realise_on_fin (H ⊕g B) (bipartite_sum_free hH)
    (hc.trans chromaticNumber_le_sum_left) ?_ (by simpa using hn)
  have he : B.edgeSet.ncard = a * b := by
    simp [B, Set.ncard_def, encard_edgeSet_completeBipartiteGraph,
      ENat.card_eq_coe_fintype_card]
  rw [← Nat.card_coe_set_eq, Nat.card_congr edgeSetSumEquiv, Nat.card_sum,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, he]
  exact Nat.le_add_left _ _

private lemma sum_src {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → ℕ) :
    (∑ i, ∑ _j ∈ G.neighborFinset i, f i) = ∑ i, G.degree i * f i := by
  simp

private lemma sum_dst {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → ℕ) :
    (∑ i, ∑ j ∈ G.neighborFinset i, f j) = ∑ i, G.degree i * f i := by
  rw [← sum_src]
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  exact if_congr (G.adj_comm j i) rfl rfl

/-- A bound on every adjacent degree sum also bounds the total edge count.
Summing over ordered adjacent pairs counts each degree square twice. -/
lemma degree_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (he : 0 < G.edgeSet.ncard)
    (hd : ∀ i j, G.Adj i j → G.degree i + G.degree j + m ≤ n) :
    4 * G.edgeSet.ncard + n * m ≤ n ^ 2 := by
  have hs : ∑ i, G.degree i = 2 * G.edgeSet.ncard := by
    rw [← Set.fintypeCard_eq_ncard, card_edgeSet, sum_degrees_eq_twice_card_edges]
  have hsum : (∑ i, ∑ j ∈ G.neighborFinset i, (G.degree i + G.degree j + m)) ≤
      ∑ i, ∑ _j ∈ G.neighborFinset i, n :=
    sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ hd i j (by simpa using hj)
  simp_rw [sum_add_distrib] at hsum
  rw [sum_src G (fun i ↦ G.degree i), sum_dst G (fun i ↦ G.degree i), sum_src G (fun _ ↦ m),
    sum_src G (fun _ ↦ n), ← sum_mul, ← sum_mul, hs] at hsum
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ G.degree i)
  rw [hs, card_univ, Fintype.card_fin, Nat.cast_id] at hcs
  simp_rw [sq] at hcs
  apply Nat.le_of_mul_le_mul_left _ he
  linarith only [hcs, Nat.mul_le_mul_left n hsum]

/-- Every maximum-edge graph in the class has an adjacent pair whose degree
sum falls short of its order by at most twice the order of the witness plus one. -/
theorem exists_dense_edge {n h r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin h)) (hn : h + 2 ≤ n) (hH : H.CliqueFree 3)
    (hc : r ≤ H.chromaticNumber)
    (hg : ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → r ≤ F.chromaticNumber →
      F.edgeSet.ncard ≤ G.edgeSet.ncard) :
    ∃ u v, G.Adj u v ∧ n ≤ G.degree u + G.degree v + 2 * h + 1 := by
  let a := (n - h) / 2
  let b := n - h - a
  have hparts : h + (a + b) = n := by omega
  obtain ⟨F, ht, hr, hF⟩ := comparison H hparts hH hc
  have hcount := hF.trans (hg F ht hr)
  have hpos := (Nat.mul_pos (show 0 < a by omega) (show 0 < b by omega)).trans_le hcount
  by_contra hbad
  have hd := degree_bound G (2 * h + 2) hpos (by
    intro i j hij
    have : ¬ n ≤ G.degree i + G.degree j + 2 * h + 1 := fun hle ↦ hbad ⟨i, j, hij, hle⟩
    omega)
  have arithmetic : ∀ a b h n E : ℕ, 0 < a → (b = a ∨ b = a + 1) → h + (a + b) = n →
      a * b ≤ E → 4 * E + n * (2 * h + 2) ≤ n ^ 2 → False := by
    rintro a b h n E ha (rfl | rfl) rfl h₁ h₂ <;> nlinarith
  exact arithmetic a b h n _ (by omega) (by omega) hparts hcount hd

end Erdos1011
