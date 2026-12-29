import Erdos1011.Answer

/-!
# Small private sets for indispensable vertices

Deleting one vertex of an independent side makes the graph colorable.
A witness coloring gives a private set of neighbors of size at most
the number of colors. Vertices with a common complete neighborhood
can all be distinguished without using any of that neighborhood.
-/

namespace Erdos1011.CoreBound
open Finset SimpleGraph
open scoped Classical

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {L R S : Finset V}

def Essential (G : SimpleGraph V) (L : Finset V) (k : ℕ) : Prop :=
  ∀ x ∈ L, ∃ f : V → Fin k, ∀ a b, a ≠ x → b ≠ x → G.Adj a b → f a ≠ f b

theorem private_neighbors (hn : ¬ G.Colorable k) (hc : Essential G L k)
    {x : V} (hx : x ∈ L) :
    ∃ U : Finset V, U.card ≤ k ∧ (∀ u ∈ U, G.Adj x u) ∧
      ∀ y ∈ L, (∀ u ∈ U, G.Adj y u) → x = y := by
  obtain ⟨f,hf⟩ := hc x hx
  have hall (i : Fin k) : ∃ v, G.Adj x v ∧ f v = i := by
    by_contra hb
    apply hn
    refine ⟨Coloring.mk (fun v => if v = x then i else f v) ?_⟩
    intro a b hab
    split
    next ha =>
      subst a
      rw [ite_eq_right hab.ne.symm]
      exact fun he => hb ⟨_,hab,he.symm⟩
    next ha =>
      split
      next h =>
        subst b
        exact fun he => hb ⟨_,hab.symm,he⟩
      next h => exact hf a b ha h hab
  choose v hv hi using hall
  refine ⟨univ.image v,card_image_le.trans (by simp),?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact hv _
  · intro y hy he
    by_contra hne
    have hz := he (v (f y)) (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    exact hf _ _ (hv (f y)).ne.symm (Ne.symm hne) hz.symm (hi (f y))

def signatures (s k : ℕ) := ∑ i ∈ range (k+1), (2*s).choose i

theorem private_count [Fintype V] [DecidableEq V] (hn : ¬ G.Colorable k)
    (hc : Essential G L k) (hl : Stable G L) (hu : S ∪ L ∪ R = univ)
    {D X : Finset V} (hd : D.card ≤ S.card) (hx : X ⊆ L)
    (hfull : ∀ x ∈ X, ∀ y ∈ R \ D, G.Adj x y) :
    X.card ≤ signatures S.card k := by
  let W := S ∪ D
  let T := (range (k+1)).biUnion fun i => W.powersetCard i
  have hw : W.card ≤ 2*S.card := by
    have h := card_union_le S D
    unfold W
    omega
  have ht : T.card ≤ signatures S.card k := by
    apply card_biUnion_le.trans
    unfold signatures
    apply sum_le_sum
    intro i _
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ hw
  have found (x : V) : ∃ U : Finset V, x ∈ X →
      U ∈ T ∧ (∀ u ∈ U, G.Adj x u) ∧ ∀ y ∈ X, (∀ u ∈ U, G.Adj y u) → x = y := by
    by_cases h : x ∈ X
    · obtain ⟨U,hk,ha,hp⟩ := private_neighbors hn hc (hx h)
      have hi : (U ∩ W).card ≤ k := (card_le_card inter_subset_left).trans hk
      refine ⟨U ∩ W,fun _ => ⟨mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hi),
        mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩,
        fun u hm => ha u (mem_inter.mp hm).1,?_⟩⟩
      intro y hy he
      apply hp y (hx hy)
      intro u hm
      by_cases hw' : u ∈ W
      · exact he u (mem_inter.mpr ⟨hm,hw'⟩)
      have hv : u ∈ S ∪ L ∪ R := hu.symm ▸ mem_univ u
      rcases mem_union.mp hv with hsl | hr
      · rcases mem_union.mp hsl with hs | hL
        · exact False.elim (hw' (mem_union_left _ hs))
        · exact False.elim (hl _ (hx h) _ hL (ha _ hm))
      · exact hfull y hy u (mem_sdiff.mpr ⟨hr,fun hh => hw' (mem_union_right _ hh)⟩)
    · exact ⟨∅,fun he => False.elim (h he)⟩
  choose U hU using found
  apply le_trans _ ht
  apply card_le_card_of_injOn U (fun x h => (hU x h).1)
  intro x h y hy he
  exact (hU x h).2.2 y hy (by rw [he]; exact (hU y hy).2.1)

end Erdos1011.CoreBound
