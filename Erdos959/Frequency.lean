/-
The definitions of the extremal quantity adapt the problem statement from
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/959.lean
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See third-party/Apache-2.0.txt.

This file replaces the original imports and plane notation and adds a
certificate theorem for finite lower bounds.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold

/-!
For Erdős 959, convert a table of distance labels to a lower bound for
the largest multiplicity gap. The real geometric hypotheses are separated
from a decidable finite count.
-/

namespace Erdos959

/-- One oriented representative for each unordered pair of indices. -/
def indexPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.filter (fun ij => ij.1 < ij.2) (Finset.univ ×ˢ Finset.univ)

/-- A list representation useful for evaluating finite certificates. -/
def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n ×ˢ List.finRange n).filter (fun ij => decide (ij.1 < ij.2))

def codes {n : ℕ} (label : Fin n → Fin n → ℕ) : List ℕ :=
  (orderedPairs n).map fun ij => label ij.1 ij.2

/-- The distinguished label occurs at least E times, is represented alongside
another label and the remaining labels have frequencies at most M. -/
def grain {n : ℕ} (label : Fin n → Fin n → ℕ) (U E M : ℕ) : Bool :=
  let xs := codes label
  decide (0 < E ∧ E ≤ xs.count U ∧ xs.count U < xs.length) &&
    xs.all (fun a => (a == U) || decide (xs.count a ≤ M))

noncomputable section

def Q {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (x i - x j)^2 + (y i - y j)^2

/-- The following quantities use the conventions of Formal Conjectures,
ErdosProblems/959.lean (The Formal Conjectures Authors, Apache-2.0). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def distanceValues {n : ℕ} (P : Fin n → Plane) : Finset ℝ :=
  Finset.image (fun i => dist (P i.1) (P i.2)) (indexPairs n)

def frequency {n : ℕ} (P : Fin n → Plane) (d : ℝ) : ℕ :=
  Finset.card (Finset.filter (fun i => dist (P i.1) (P i.2) = d) (indexPairs n))

def runnerUpFrequency {n : ℕ} (P : Fin n → Plane) (d : ℝ) : ℕ :=
  Finset.sup ((distanceValues P).erase d) (frequency P)

def multiplicityGap {n : ℕ} (P : Fin n → Plane) : ℕ :=
  Finset.sup (distanceValues P) (fun d => frequency P d - runnerUpFrequency P d)

def Admissible {n : ℕ} (P : Fin n → Plane) : Prop :=
  Function.Injective P ∧ 2 ≤ Finset.card (distanceValues P)

def AttainableGap (n g : ℕ) : Prop :=
  ∃ P : Fin n → Plane, Admissible P ∧ multiplicityGap P = g

def extremalGap (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (AttainableGap n) (n.choose 2)


variable {n : ℕ}

private theorem toSet_pairs (n : ℕ) :
    (orderedPairs n).toFinset = indexPairs n := by
  ext ⟨i,j⟩
  simp [orderedPairs, indexPairs]

private theorem pair_nodup (n : ℕ) : (orderedPairs n).Nodup :=
  List.Nodup.filter _ ((List.nodup_finRange n).product (List.nodup_finRange n))

private theorem mem_code (L : Fin n → Fin n → ℕ) (u : ℕ) :
    u ∈ codes L ↔ ∃ ij ∈ indexPairs n, L ij.1 ij.2 = u := by
  rw [← toSet_pairs]
  simp only [codes, List.mem_map, List.mem_toFinset]

private theorem count_code (L : Fin n → Fin n → ℕ) (u : ℕ) :
    (codes L).count u =
      ((indexPairs n).filter fun ij => L ij.1 ij.2 = u).card := by
  rw [codes, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ (pair_nodup n)),
      List.toFinset_filter, toSet_pairs]
  simp

private theorem extremal_ge (P : Fin n → Plane) (hp : Admissible P) :
    multiplicityGap P ≤ extremalGap n := by
  classical
  apply Nat.le_findGreatest (P := AttainableGap n)
  · apply Finset.sup_le
    intro d _
    have hcard : (indexPairs n).card = n.choose 2 := by
      rw [indexPairs, Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]
    exact (Nat.sub_le _ _).trans ((Finset.card_filter_le _ _).trans hcard.le)
  · exact ⟨P, hp, rfl⟩

private def xy (x y : Fin n → ℝ) (i : Fin n) : Plane :=
  WithLp.toLp 2 (fun t => if t = 0 then x i else y i)

private theorem dist_sq (x y : Fin n → ℝ) (i j : Fin n) :
    dist (xy x y i) (xy x y j) ^ 2 = Q x y i j := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [xy, Q, Real.dist_eq, sq_abs]

/-- A proof that the supplied labels count a large gap suffices even if
distinct lengths sometimes use the same label. The distinguished label
must correspond to unit distance, and equal distances must share labels. -/
theorem gap_of_labels {n U E M : ℕ} (label : Fin n → Fin n → ℕ)
    (h : ∃ x y : Fin n → ℝ,
      (∀ i j, i < j → Q x y i j ≠ 0) ∧
      (∀ i j, i < j → label i j = U → Q x y i j = 1) ∧
      (∀ i j k l, i < j → k < l → Q x y i j = Q x y k l → label i j = label k l))
    (hgrain : grain label U E M = true) : E - M ≤ extremalGap n := by
  classical
  obtain ⟨x, y, hne, hunit, heq⟩ := h
  let P := xy x y
  let d : Fin n × Fin n → ℝ := fun ij => dist (P ij.1) (P ij.2)
  let c : Fin n × Fin n → ℕ := fun ij => label ij.1 ij.2
  have inj : Function.Injective P := by
    have neq : ∀ i j, i < j → P i ≠ P j := by
      intro i j hij hp
      apply hne i j hij
      rw [← dist_sq]
      change dist (P i) (P j) ^ 2 = 0
      rw [hp, dist_self, zero_pow (by decide : 2 ≠ 0)]
    intro i j hp
    exact (lt_trichotomy i j).elim (fun h => (neq _ _ h hp).elim)
      (fun h => h.elim id fun h => (neq _ _ h hp.symm).elim)
  have distinguished : ∀ ij ∈ indexPairs n, c ij = U → d ij = 1 := by
    intro ij hij hc
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [one_pow]
    exact (dist_sq x y _ _).trans (hunit _ _ (Finset.mem_filter.mp hij).2 hc)
  have same : ∀ ij ∈ indexPairs n, ∀ kl ∈ indexPairs n, d ij = d kl → c ij = c kl := by
    intro ij hij kl hkl hd
    apply heq _ _ _ _ (Finset.mem_filter.mp hij).2 (Finset.mem_filter.mp hkl).2
    rw [← dist_sq, ← dist_sq]
    exact congrArg (· ^ 2) hd
  simp only [grain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hgrain
  obtain ⟨⟨hpos, hcount, hlt⟩, hcap⟩ := hgrain
  have hU := List.count_pos_iff.mp (hpos.trans_le hcount)
  obtain ⟨p, hp, hcp⟩ := (mem_code label U).mp hU
  have hdp := distinguished p hp hcp
  have hu : (1 : ℝ) ∈ distanceValues P := Finset.mem_image.mpr ⟨p, hp, hdp⟩
  have ad : Admissible P := by
    refine ⟨inj, Finset.one_lt_card.mpr ?_⟩
    have hex : ∃ t ∈ codes label, U ≠ t := by
      by_contra hn
      apply (ne_of_lt hlt)
      exact List.count_eq_length.mpr (fun t ht =>
        Classical.byContradiction (fun h0 => hn ⟨t, ht, h0⟩))
    obtain ⟨t, ht, hne'⟩ := hex
    obtain ⟨q, hq, hcq⟩ := (mem_code label t).mp ht
    refine ⟨1, hu, d q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
    intro he
    exact hne' (hcp.symm.trans ((same p hp q hq (hdp.trans he)).trans hcq))
  have win : E ≤ frequency P 1 := by
    rw [count_code] at hcount
    apply hcount.trans
    apply Finset.card_le_card
    intro ij hij
    obtain ⟨hij', hc⟩ := Finset.mem_filter.mp hij
    exact Finset.mem_filter.mpr ⟨hij', distinguished ij hij' hc⟩
  have runner : runnerUpFrequency P 1 ≤ M := by
    apply Finset.sup_le
    intro a ha
    obtain ⟨ha', ha''⟩ := Finset.mem_erase.mp ha
    obtain ⟨q, hq, hdq⟩ := Finset.mem_image.mp ha''
    have hac : c q ≠ U := fun hc => ha' (hdq.symm.trans (distinguished q hq hc))
    have cap := (hcap (c q) ((mem_code label _).mpr ⟨q,hq,rfl⟩)).resolve_left hac
    rw [count_code] at cap
    apply le_trans _ cap
    apply Finset.card_le_card
    intro ij hij
    obtain ⟨hij', he⟩ := Finset.mem_filter.mp hij
    exact Finset.mem_filter.mpr ⟨hij', same ij hij' q hq (he.trans hdq.symm)⟩
  apply le_trans _ (extremal_ge P ad)
  refine Finset.le_sup_of_le (f := fun d => frequency P d - runnerUpFrequency P d) hu ?_
  exact (Nat.sub_le_sub_right win M).trans (Nat.sub_le_sub_left runner _)


end
end Erdos959
