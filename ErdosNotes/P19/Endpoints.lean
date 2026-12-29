import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Endpoints in a two-color component

A connected component of maximum degree two has at most two vertices
of degree at most one. This follows from the degree sum and the edge
count of a spanning tree.
-/

set_option autoImplicit false

namespace Erdos19
open SimpleGraph

private theorem endpoint_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (deg : ∀ v, G.degree v ≤ 2)
    {x y z : V} (hx : G.degree x ≤ 1) (hy : G.degree y ≤ 1) (hz : G.degree z ≤ 1)
    (nxy : x ≠ y) (nxz : x ≠ z) : y = z := by
  classical
  by_contra hne
  have nyz : y ≠ z := hne
  have pointwise (v : V) :
      G.degree v + (if v = x then 1 else 0) +
        (if v = y then 1 else 0) + (if v = z then 1 else 0) ≤ 2 := by
    by_cases h : v = x
    · subst v
      simpa [nxy,nxz] using hx
    by_cases h' : v = y
    · subst v
      simpa [nxy.symm,nyz] using hy
    by_cases h'' : v = z
    · subst v
      simpa [nxz.symm,nyz.symm] using hz
    simpa [h,h',h''] using deg v
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => pointwise v)
  simp [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hs
  have ht := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at ht
  omega

/-- In a component of maximum degree two there is at most one endpoint
different from a prescribed endpoint. -/
theorem endpoint_unique {V : Type*} [Finite V] (G : SimpleGraph V)
    (deg : ∀ v, Nat.card (G.neighborSet v) ≤ 2) {x y z : V}
    (hxy : G.Reachable x y) (hxz : G.Reachable x z)
    (hx : Nat.card (G.neighborSet x) ≤ 1) (hy : Nat.card (G.neighborSet y) ≤ 1)
    (hz : Nat.card (G.neighborSet z) ≤ 1) (nxy : x ≠ y) (nxz : x ≠ z) : y = z := by
  classical
  let _ := Fintype.ofFinite V
  let C := G.connectedComponentMk x
  let H := G.induce C.supp
  let a : C.supp := ⟨x,rfl⟩
  let b : C.supp := ⟨y,ConnectedComponent.sound hxy.symm⟩
  let c : C.supp := ⟨z,ConnectedComponent.sound hxz.symm⟩
  have eq (v : C.supp) : H.degree v = Nat.card (G.neighborSet v.val) := by
    have hn : G.neighborSet v.val ⊆ C.supp :=
      fun _ hadj => C.mem_supp_of_adj_mem_supp v.property hadj
    rw [Nat.card_coe_set_eq, G.ncard_neighborSet]
    exact degree_induce_of_neighborSet_subset (v := v) hn
  have e : b = c := endpoint_connected H C.connected_toSimpleGraph
    (fun v => (eq v).trans_le (deg v.val)) ((eq a).trans_le hx)
    ((eq b).trans_le hy) ((eq c).trans_le hz)
    (fun e => nxy (congrArg Subtype.val e)) (fun e => nxz (congrArg Subtype.val e))
  exact congrArg Subtype.val e

#print axioms Erdos19.endpoint_unique

end Erdos19
