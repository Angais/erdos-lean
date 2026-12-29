import ErdosNotes.P19.Endpoints

/-!
# Components induced by two colors

We pass from a partially edge-colored loopless multigraph to its simple
graph on the selected colors. The degree at each vertex is at most the
number of available selected colors. In particular a vertex missing one
of the colors has degree at most one.
-/

set_option autoImplicit false

namespace Erdos19
open SimpleGraph

variable {V E C : Type*} [Finite V]

/-- An edge has at most one endpoint different from a given vertex on it. -/
private theorem other_endpoint (P : V → E → Prop)
    (h2 : ∀ e, Nat.card {v // P v e} = 2)
    {e : E} {x y z : V} (hx : P x e) (hy : P y e) (hz : P z e)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  classical
  by_contra hyz
  let _ := Fintype.ofFinite {v // P v e}
  have h : 2 < Fintype.card {v // P v e} :=
    Fintype.two_lt_card_iff.mpr ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,
      fun he => hxy (congrArg Subtype.val he),fun he => hxz (congrArg Subtype.val he),
      fun he => hyz (congrArg Subtype.val he)⟩
  rw [Fintype.card_eq_nat_card,h2] at h
  exact lt_irrefl _ h

/-- A two-color component containing a vertex missing the first color
contains at most one other vertex missing the second. Parallel edges
are allowed and the set of edges need not carry a finiteness instance. -/
theorem kempe_component (P : V → E → Prop) (h2 : ∀ e, Nat.card {v // P v e} = 2)
    (c : E → Option C)
    (hc : ∀ v e f a, P v e → P v f → c e = some a → c f = some a → e = f)
    (x : V) (a b : C) (ha : ∀ e, P x e → c e ≠ some a) :
    ∃ S : Set V, x ∈ S ∧
      (∀ u v e, P u e → P v e → (c e = some a ∨ c e = some b) → u ∈ S → v ∈ S) ∧
      (∀ u v, u ∈ S → v ∈ S → u ≠ x → v ≠ x →
        (∀ e, P u e → c e ≠ some b) → (∀ e, P v e → c e ≠ some b) → u = v) := by
  classical
  let G : SimpleGraph V := {
    Adj := fun u v => u ≠ v ∧ ∃ e, P u e ∧ P v e ∧ (c e = some a ∨ c e = some b)
    symm := ⟨by
      rintro u v ⟨huv,e,hu,hv,he⟩
      exact ⟨huv.symm,e,hv,hu,he⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have bound (u : V) (D : Finset C)
      (hd : ∀ e, P u e → (c e = some a ∨ c e = some b) → ∃ d ∈ D, c e = some d) :
      Nat.card (G.neighborSet u) ≤ D.card := by
    have ex (v : ↥(G.neighborSet u)) :
        ∃ d : ↥D, ∃ e, P u e ∧ P v.val e ∧ c e = some d.val := by
      obtain ⟨_,e,hu,hv,he⟩ := v.property
      obtain ⟨d,hD,hde⟩ := hd e hu he
      exact ⟨⟨d,hD⟩,e,hu,hv,hde⟩
    choose color he using ex
    have hinj : Function.Injective color := by
      intro v w h
      obtain ⟨i,hi,hv,hci⟩ := he v
      obtain ⟨j,hj,hw,hcj⟩ := he w
      rw [h] at hci
      have eij := hc u i j (color w).val hi hj hci hcj
      subst j
      exact Subtype.ext (other_endpoint P h2 hi hv hw v.property.1 w.property.1)
    exact (Nat.card_le_card_of_injective color hinj).trans_eq (Nat.card_eq_finsetCard D)
  have degree (u : V) : Nat.card (G.neighborSet u) ≤ 2 := by
    apply (bound u {a,b} ?_).trans
    · exact (Finset.card_insert_le _ _).trans_eq (by simp)
    rintro e _ (he|he)
    · exact ⟨a,by simp,he⟩
    exact ⟨b,by simp,he⟩
  have dx : Nat.card (G.neighborSet x) ≤ 1 := by
    apply (bound x {b} ?_).trans_eq (Finset.card_singleton b)
    exact fun e hx he => ⟨b,by simp,he.resolve_left (ha e hx)⟩
  have dy (y : V) (hb : ∀ e, P y e → c e ≠ some b) : Nat.card (G.neighborSet y) ≤ 1 := by
    apply (bound y {a} ?_).trans_eq (Finset.card_singleton a)
    exact fun e hy he => ⟨a,by simp,he.resolve_right (hb e hy)⟩
  refine ⟨{v | G.Reachable x v},Reachable.rfl,?_,?_⟩
  · intro u v e hu hv he hxu
    by_cases h : u = v
    · exact h ▸ hxu
    exact Reachable.trans hxu (Adj.reachable (G := G) (u := u) (v := v) ⟨h,e,hu,hv,he⟩)
  intro u v hu hv hux hvx hbu hbv
  exact endpoint_unique G degree hu hv dx (dy u hbu) (dy v hbv) hux.symm hvx.symm

#print axioms Erdos19.kempe_component

end Erdos19
