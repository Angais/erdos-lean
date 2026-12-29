/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Erdos1011.Reduction
import Erdos1011.Seven

/-!
# Thresholds for all orders

The definition of `thresholds`, the vacuous case and part of the proof
for at most two colors come from Google DeepMind's Formal Conjectures
file `FormalConjectures/ErdosProblems/1011.lean` (Apache 2.0). Changes
include replacing the problem placeholder by a formula, extending the
small-color cases and proving the unrestricted least-threshold statement.
-/

namespace Erdos1011

open SimpleGraph

/-- Edge thresholds that force a triangle in every $n$-vertex graph of chromatic number at least
$r$. -/
def thresholds (r n : ℕ) : Set ℕ :=
  {m | ∀ G : SimpleGraph (Fin n),
    m ≤ G.edgeSet.ncard → r ≤ G.chromaticNumber → ¬ G.CliqueFree 3}

/-- If $r>n$, no $n$-vertex graph has chromatic number at least $r$, so $f_r(n)=0$. -/
theorem threshold_of_lt {n r : ℕ} (h : n < r) : IsLeast (thresholds r n) 0 := by
  refine ⟨fun G _ hG ↦ ?_, fun _ _ ↦ Nat.zero_le _⟩
  have hcard : G.chromaticNumber ≤ ↑n := by
    simpa using G.chromaticNumber_le_card
  exact (h.not_ge (by exact_mod_cast hG.trans hcard)).elim

theorem small_colors {r n : ℕ} (h : r ≤ 2) (hr : r ≤ n) :
    IsLeast (thresholds r n) (n ^ 2 / 4 + 1) := by
  classical
  have ht : (turanGraph n 2).edgeFinset.card = n ^ 2 / 4 := turanNumber_two
  have bound (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 3) : G.edgeSet.ncard ≤ n ^ 2 / 4 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, ← ht]
    simpa using hg.card_edgeFinset_le (r := 2)
  constructor
  · intro G hm _ hg
    exact (Nat.not_succ_le_self _) (hm.trans (bound G hg))
  · intro m hm
    by_contra! hlt
    by_cases hn : 2 ≤ n
    · have he : (turanGraph n 2).edgeSet.ncard = n ^ 2 / 4 := by
        rwa [← coe_edgeFinset, Set.ncard_coe_finset]
      have hadj : (turanGraph n 2).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        change (0 : ℕ) % 2 ≠ 1 % 2
        decide
      exact hm (turanGraph n 2) (by omega)
        ((Nat.cast_le.mpr h).trans (two_le_chromaticNumber_of_adj hadj))
        (turanGraph_cliqueFree (by decide : 0 < 2))
    · have hzero : n^2/4 = 0 := by
        rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> decide
      exact hm ⊤ (by omega) (by simpa [chromaticNumber_top] using hr)
        (cliqueFree_of_card_lt (by simp; omega))

variable {r n limit : ℕ}

/-- The bound may use any triangle-free witness two colors lower. -/
theorem dominates {h : ℕ} (hr : 3 ≤ r)
    (W : SimpleGraph (Fin h)) (htW : W.CliqueFree 3) (hcW : ↑(r-2 : ℕ) ≤ W.chromaticNumber)
    (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber) :
    ∃ z ∈ scores r n (7*(h+1)), G.edgeSet.ncard < z := by
  obtain ⟨H,S,L,R,a,b,c,d,e,f,g,i,j,k,l,m,o,p⟩ := partition_seven hr W htW hcW G ht hc
  obtain ⟨D,hD,hn,he⟩ := partition_to_row (by omega : 0 < r) H S L R a b d e f g i j k l m
  exact ⟨D.value n+1,⟨S.card,p,o,D,hD,hn,rfl⟩,Nat.lt_succ_of_le (c.trans he)⟩

theorem scores_bounded (hr : 0 < r) (n limit : ℕ) : BddAbove (scores r n limit) := by
  refine ⟨(⊤ : SimpleGraph (Fin n)).edgeSet.ncard+1,?_⟩
  rintro _ ⟨_,_,_,D,hD,hn,rfl⟩
  obtain ⟨G,_,_,he⟩ := D.attains hr hD hn
  rw [← he]
  exact Nat.add_le_add_right (Set.ncard_mono (edgeSet_mono le_top)) _

theorem envelope_le (hr : 0 < r) {p : ℕ} (hp : p ∈ thresholds r n) :
    envelope r n limit ≤ p := by
  apply csSup_le'
  rintro _ ⟨_,_,_,D,hD,hn,rfl⟩
  obtain ⟨G,ht,hc,he⟩ := D.attains hr hD hn
  have hx : ¬ p ≤ G.edgeSet.ncard := fun h => hp G h hc ht
  omega

theorem threshold_with_witness {h : ℕ} (hr : 3 ≤ r) (n : ℕ)
    (W : SimpleGraph (Fin h)) (htW : W.CliqueFree 3) (hcW : ↑(r-2 : ℕ) ≤ W.chromaticNumber) :
    IsLeast (thresholds r n) (envelope r n (7*(h+1))) := by
  refine ⟨?_,fun _ hp => envelope_le (by omega) hp⟩
  intro G he hc ht
  obtain ⟨z,hz,hlt⟩ := dominates hr W htW hcW G ht hc
  exact hlt.not_ge ((le_csSup (scores_bounded (by omega) _ _) hz).trans he)

def elementaryCutoff (r : ℕ) : ℕ := 7 * (2^(r-2) - 1 + 1)

theorem threshold_elementary (hr : 3 ≤ r) (n : ℕ) :
    IsLeast (thresholds r n) (envelope r n (elementaryCutoff r)) := by
  obtain ⟨W,ht,hc⟩ := exists_witness (r-2)
  exact threshold_with_witness hr n W ht hc

end Erdos1011
