import Erdos1011.Signatures

/-!
# Charging missing pairs against the sizes of essential sides

We use the small expansion witnesses from the edge estimate. Every
vertex outside these witnesses either misses at least one opposite
vertex outside the other witness or can be specified by a private set
in a universe of size at most twice the deletion size.
-/

namespace Erdos1011.CoreBound
open Finset SimpleGraph
open scoped Classical

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {L R S : Finset V}

theorem count_missing [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T W : Finset V) :
    links G T W + T.card ≤ T.card * W.card +
      (T.filter fun x => ∀ y ∈ W, G.Adj x y).card := by
  have hh (x : V) : (W.filter (G.Adj x)).card + 1 ≤
      W.card + (if ∀ y ∈ W, G.Adj x y then 1 else 0) := by
    split
    next h => rw [filter_eq_self.mpr h]
    next h =>
      have ht : W.filter (G.Adj x) ⊂ W :=
        ⟨filter_subset _ _,fun h' => h (fun y hy => (mem_filter.mp (h' hy)).2)⟩
      exact Nat.succ_le_of_lt (card_lt_card ht)
  have he := sum_le_sum (s := T) (fun x _ => hh x)
  rw [sum_add_distrib,sum_add_distrib] at he
  simp only [card_filter,sum_const,smul_eq_mul,mul_one] at he
  rw [card_filter]
  exact he

theorem essential_bound [Fintype V] [DecidableEq V] (ht : G.CliqueFree 3)
    (hn : ¬ G.Colorable k) (hc : Essential G L k)
    (hsl : Disjoint S L) (hsr : Disjoint S R) (hlr : Disjoint L R)
    (hu : S ∪ L ∪ R = univ) (hl : Stable G L) (hr : Stable G R)
    (hx : Expands G S L) (hy : Expands G S R) :
    G.edgeSet.ncard + L.card ≤ L.card*R.card + S.card^2 + S.card + signatures S.card k := by
  obtain ⟨B,hbl,hbs,hbe⟩ := small_expanding hx
  obtain ⟨D,hdr,hds,hde⟩ := small_expanding hy
  let T := L \ B
  let W := R \ D
  let X := T.filter fun x => ∀ y ∈ W, G.Adj x y
  have hx' : X ⊆ L := (filter_subset _ _).trans sdiff_subset
  have hf : X.card ≤ signatures S.card k :=
    private_count hn hc hl hu hds hx' (fun _ h => (mem_filter.mp h).2)
  have hm : links G T W + T.card ≤ T.card * W.card + X.card := count_missing G T W
  obtain ⟨A,has,ha,hA⟩ := large_label G ht S B
  let A' : Finset (↑S : Set V) := A.subtype (· ∈ S)
  have he : A'.card = A.card := by
    rw [show A' = _ from rfl,card_subtype,filter_eq_self.mpr fun _ h => has h]
  have hi : Stable (G.induce (↑S : Set V)) A' := by
    intro u hu' v hv e
    exact ha u.val (mem_subtype.mp hu') v.val (mem_subtype.mp hv) (induce_adj.mp e)
  have hcore := cover_bound _ A' hi
  rw [he,show Fintype.card ↥(↑S : Set V) = S.card from Fintype.card_coe S] at hcore
  have hleft := hA.trans (Nat.mul_le_mul_right A.card hbs)
  have hright := expansion_charge ht hbe R
  rw [links_comm G R B, Nat.mul_comm R.card B.card] at hright
  have hrem := expansion_charge ht hde T
  have hdis : Disjoint B T := Finset.disjoint_sdiff
  have hdis' : Disjoint D W := Finset.disjoint_sdiff
  have heq : B ∪ T = L := (union_comm _ _).trans (sdiff_union_of_subset hbl)
  have heq' : D ∪ W = R := (union_comm _ _).trans (sdiff_union_of_subset hdr)
  have eq1 := links_union_left G hdis S
  have eq2 := links_union_left G hdis R
  have eq3 := card_union_of_disjoint hdis
  have eq4 := links_union_right G T hdis'
  have eq5 := card_union_of_disjoint hdis'
  rw [heq] at eq1 eq2 eq3
  rw [heq'] at eq4 eq5
  have hp : L.card*R.card = B.card*R.card + (T.card*D.card + T.card*W.card) := by
    rw [eq3, Nat.add_mul,← Nat.mul_add,← eq5]
  rw [count_split G S L R hsl hsr hlr hu hl hr]
  omega

end Erdos1011.CoreBound
