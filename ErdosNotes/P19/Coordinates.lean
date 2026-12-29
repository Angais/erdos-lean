import ErdosNotes.P19.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Coordinates in cosets of two disjoint subgroups

Choose one representative r of each coset of H + K. Write x as
r x + u x + v x, with u x in H and v x in K. Moving by an element of
H preserves r and v, while moving by an element of K preserves r and u.
-/

set_option autoImplicit false

namespace Erdos19
variable {G : Type*} [AddCommGroup G]

theorem representatives (H : AddSubgroup G) :
    ∃ r : G → G, (∀ x, x - r x ∈ H) ∧ (∀ x y, x-y ∈ H → r x = r y) := by
  classical
  let cell (x : G) : Set G := {y | x-y ∈ H}
  have ex : ∀ s : Set G, ∃ z, s.Nonempty → z ∈ s := by
    intro s
    by_cases h : s.Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun hs => (h hs).elim⟩
  choose pick hpick using ex
  refine ⟨fun x => pick (cell x),fun x => hpick (cell x) ⟨x,?_⟩,?_⟩
  · change x - x ∈ H
    rw [sub_self]
    exact H.zero_mem
  intro x y h
  apply congrArg pick
  ext z
  change x-z ∈ H ↔ y-z ∈ H
  constructor
  · intro hx
    simpa only [show x-z-(x-y) = y-z by abel] using H.sub_mem hx h
  intro hy
  simpa only [show x-y+(y-z) = x-z by abel] using H.add_mem h hy

/-- Coordinates relative to the direct sum of H and K. -/
structure Coordinates (H K : AddSubgroup G) where
  r : G → G
  u : G → H
  v : G → K
  decomp : ∀ x, (u x).val + (v x).val = x - r x
  same : ∀ x y, x - y ∈ H ⊔ K → r x = r y
  sep : ∀ z, z ∈ H → z ∈ K → z = 0

namespace Coordinates
variable {H K : AddSubgroup G}

theorem exist (hs : ∀ z, z ∈ H → z ∈ K → z = 0) : Nonempty (Coordinates H K) := by
  obtain ⟨r,hr,h⟩ := representatives (H ⊔ K)
  have ex : ∀ x, ∃ a : H, ∃ b : K, a.val + b.val = x - r x :=
    fun x => AddSubgroup.mem_sup'.mp (hr x)
  choose u v huv using ex
  exact ⟨⟨r,u,v,huv,h,hs⟩⟩

variable (C : Coordinates H K)

theorem delta {x y : G} (h : C.r x = C.r y) :
    (C.u x).val - (C.u y).val + ((C.v x).val - (C.v y).val) = x - y := by
  rw [show (C.u x).val - (C.u y).val + ((C.v x).val - (C.v y).val) =
     (C.u x).val + (C.v x).val - ((C.u y).val + (C.v y).val) by abel,
     C.decomp, C.decomp, h]
  abel

theorem along_left {x y : G} (h : x-y ∈ H) :
    C.r x = C.r y ∧ C.v x = C.v y ∧ (C.u x).val - (C.u y).val = x - y := by
  have hr := C.same x y (AddSubgroup.mem_sup_left h)
  have he := C.delta hr
  have hv : (C.v x).val - (C.v y).val = 0 := by
    apply C.sep _ _ (K.sub_mem (C.v x).property (C.v y).property)
    have h' := H.sub_mem h (H.sub_mem (C.u x).property (C.u y).property)
    rw [← he,add_sub_cancel_left] at h'
    exact h'
  rw [hv,add_zero] at he
  exact ⟨hr,Subtype.ext (sub_eq_zero.mp hv),he⟩

theorem along_right {x y : G} (h : x-y ∈ K) :
    C.r x = C.r y ∧ C.u x = C.u y ∧ (C.v x).val - (C.v y).val = x - y := by
  have hr := C.same x y (AddSubgroup.mem_sup_right h)
  have he := C.delta hr
  have hu : (C.u x).val - (C.u y).val = 0 := by
    apply C.sep _ (H.sub_mem (C.u x).property (C.u y).property)
    have h' := K.sub_mem h (K.sub_mem (C.v x).property (C.v y).property)
    rw [← he,add_sub_cancel_right] at h'
    exact h'
  rw [hu,zero_add] at he
  exact ⟨hr,Subtype.ext (sub_eq_zero.mp hu),he⟩

end Coordinates
end Erdos19
