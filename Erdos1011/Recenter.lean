import Erdos1011.Short

/-!
# Recentering a row at its gain neighborhoods

In the two-order range we may discard *all* rows with a gain above the
empty-label gain. Their two disjoint neighborhoods leave a core of the
smallest feasible order h. This is automatically a lower-color core.
Reapplying the minimal transversal reduction there dominates the old row.
-/

namespace Erdos1011
open Finset SimpleGraph Sum

variable {V : Type} [Fintype V] {k r n : ℕ}

theorem height_le_order {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (hc : k ≤ G.chromaticNumber) : height k ≤ Fintype.card V := by
  obtain ⟨W,htW,hcW,_⟩ := realise_on_fin G ht hc le_rfl rfl
  exact height_min ⟨W,htW,hcW⟩

theorem height_plus {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (hc : ↑(k+1 : ℕ) ≤ G.chromaticNumber) (A : Finset V) (ha : Stable G A) :
    height k + A.card ≤ Fintype.card V := by
  classical
  let S := univ \ A
  let F := G.induce (↑S : Set V)
  have htF : F.CliqueFree 3 := ht.comap (Embedding.induce _).isContained
  have hcF : k ≤ F.chromaticNumber := by
    refine le_chromaticNumber_iff_colorable.mpr ?_
    rintro u ⟨f⟩
    let p : V → Option (Fin u) := fun x => if h : x ∈ S then some (f ⟨x,h⟩) else none
    have valid : ∀ {x y}, G.Adj x y → p x ≠ p y := by
      intro x y he
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · have hv := f.valid (show F.Adj ⟨x,hx⟩ ⟨y,hy⟩ from induce_adj.mpr he)
        simpa [p,hx,hy] using hv
      · simp [p,hx,hy]
      · simp [p,hx,hy]
      · simp [S] at hx hy
        exact (ha _ hx _ hy he).elim
    have := le_chromaticNumber_iff_colorable.mp hc _ (Coloring.mk p valid).colorable
    simpa using this
  have h := height_le_order htF hcF
  rw [show Fintype.card ↥(↑S : Set V) = S.card from Fintype.card_coe S] at h
  have he : S.card + A.card = Fintype.card V := by
    rw [← card_union_of_disjoint (show Disjoint S A from sdiff_disjoint),
      sdiff_union_of_subset (subset_univ _),card_univ]
  omega

theorem height_strict (k : ℕ) : height k < height (k+1) := by
  obtain ⟨G,ht,hc⟩ := height_spec (k+1)
  have hh := le_chromaticNumber_iff_colorable.mp hc _ (colorable_of_fintype G)
  rw [Fintype.card_fin] at hh
  let x : Fin (height (k+1)) := ⟨0,by omega⟩
  have hu := height_plus ht hc {x} (by simp [Stable])
  rw [card_singleton,Fintype.card_fin] at hu
  exact hu

theorem smallest_core (hr : 3 ≤ r) (hv : Fintype.card V = n)
    (G : SimpleGraph V) (ht : G.CliqueFree 3) (hc : r ≤ G.chromaticNumber)
    (P Q : Finset V) (hp : Stable G P) (hq : Stable G Q) (hd : Disjoint P Q)
    (hw : height (r-2) + P.card + Q.card = n) :
    ∃ m, m = height (r-2) ∧ ∃ R : Row m, R.valid r ∧ R.width ≤ n ∧
      G.edgeSet.ncard ≤ R.value n := by
  classical
  let S := (univ : Finset V) \ (P ∪ Q)
  have hsp : Disjoint S P := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_left _ h')
  have hsq : Disjoint S Q := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_right _ h')
  have he : S ∪ P ∪ Q = univ := by rw [union_assoc]; exact sdiff_union_of_subset (subset_univ _)
  have hs : S.card = height (r-2) := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hd,card_univ]
    omega
  have hc' : ↑((r-2)+1+1 : ℕ) ≤ G.chromaticNumber := by rwa [show r-2+1+1=r by omega]
  have hL := height_plus ht hc' P hp
  have hR := height_plus ht hc' Q hq
  have hstr := height_strict (r-2)
  have hχ : (G.induce (↑S : Set V)).chromaticNumber = ↑(r-2 : ℕ) := by
    refine le_antisymm ?_ (core_chi_lower G hc S P Q he hp hq)
    by_contra hh
    have hi : ↑(r-2+1 : ℕ) ≤ (G.induce (↑S : Set V)).chromaticNumber := by
      refine le_chromaticNumber_iff_colorable.mpr ?_
      intro l hl
      by_contra! h
      exact hh (hl.mono (by omega : l ≤ r-2)).chromaticNumber_le
    have htF : (G.induce (↑S : Set V)).CliqueFree 3 := ht.comap (Embedding.induce _).isContained
    have h := height_le_order htF hi
    rw [show Fintype.card ↥(↑S : Set V) = S.card from Fintype.card_coe S] at h
    omega
  exact ⟨S.card,hs,partition_to_row_general hv (by omega) G S P Q ht hc hsp hsq hd he
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) hp hq hχ⟩

end Erdos1011
