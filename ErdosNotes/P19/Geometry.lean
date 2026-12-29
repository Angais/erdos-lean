import ErdosNotes.P19.Basic
import Mathlib.Combinatorics.Configuration

/-!
# Projective planes in exceptional orbits

Fix an origin o on the representative l. For an exceptional orbit the
point set of one component, translated by −o, is a subgroup H. A line
with index i in H is the translate i + l. We derive the full Mathlib
projective-plane structure on these points and lines.
-/

set_option autoImplicit false

namespace Erdos19
open Configuration

variable {G : Type*} [AddCommGroup G]

/-- An exceptional representative with an origin and its difference subgroup. -/
structure Layer (l : Set G) where
  H : AddSubgroup G
  o : G
  origin : o ∈ l
  large : 3 ≤ Nat.card l
  linear : Linear (orb l)
  full : Function.Injective (fun g : G => tr g l)
  span : diff l = {x | x ∈ H ∧ x ≠ 0}

namespace Layer

variable {l : Set G} (A : Layer l)

theorem sub_mem {x : G} (hx : x ∈ l) : x - A.o ∈ A.H := by
  by_cases h : x - A.o = 0
  · rw [h]; exact A.H.zero_mem
  have hd : x - A.o ∈ diff l := ⟨h,x,hx,A.o,A.origin,rfl⟩
  rw [A.span] at hd
  exact hd.1

def index {x : G} (hx : x ∈ l) : A.H := ⟨x - A.o,A.sub_mem hx⟩

def has (x : A.H) := x.val + A.o ∈ l

@[instance_reducible] def inc : Membership A.H A.H := ⟨fun i x => A.has (x - i)⟩

theorem has_zero : A.has 0 := by
  simpa only [has,AddSubgroup.coe_zero,zero_add] using A.origin

theorem has_index {x : G} (hx : x ∈ l) : A.has (A.index hx) := by
  simpa only [has,index,sub_add_cancel]

theorem inc_iff (x i : A.H) : A.has (x-i) ↔ x.val + A.o ∈ tr i.val l := by
  change (x.val - i.val) + A.o ∈ l ↔ (x.val + A.o) - i.val ∈ l
  rw [sub_add_eq_add_sub]

private theorem unique {x y i j : A.H}
    (hi : A.has (x-i)) (hi' : A.has (y-i)) (hj : A.has (x-j)) (hj' : A.has (y-j)) :
    x = y ∨ i = j := by
  have h := A.linear (tr i.val l) ⟨i.val,rfl⟩ (tr j.val l) ⟨j.val,rfl⟩
    _ ((A.inc_iff _ _).mp hi) _ ((A.inc_iff _ _).mp hi')
    ((A.inc_iff _ _).mp hj) ((A.inc_iff _ _).mp hj')
  exact h.imp (fun e => Subtype.ext (add_right_cancel e)) (fun e => Subtype.ext (A.full e))

private theorem not_diff {a b : A.H} (ha : A.has a) (hb : A.has b) (h0 : b ≠ 0)
    (hne : a ≠ b) : ¬ A.has (a-b) := by
  intro h
  have e := A.unique (x := a) (y := b) (i := 0) (j := b)
    (by simpa only [sub_zero] using ha) (by simpa only [sub_zero] using hb) h
    (by simpa only [sub_self] using A.has_zero)
  exact e.elim hne (Ne.symm h0)

private theorem not_add {a b : A.H} (ha : A.has a) (hb : A.has b) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) : ¬ A.has (a+b) := by
  intro h
  exact A.not_diff h hb hb0 (by simpa using ha0) (by simpa using ha)

private theorem diff_rep (z : A.H) (hz : z ≠ 0) :
    ∃ a b : A.H, A.has a ∧ A.has b ∧ z = a-b := by
  have hd : z.val ∈ diff l := by
    rw [A.span]
    exact ⟨z.property,fun e => hz (Subtype.ext e)⟩
  obtain ⟨_,x,hx,y,hy,he⟩ := hd
  refine ⟨A.index hx,A.index hy,A.has_index hx,A.has_index hy,Subtype.ext ?_⟩
  change z.val = x - A.o - (y - A.o)
  rw [he]
  abel

private theorem join (x y : A.H) (hne : x ≠ y) :
    ∃ i : A.H, A.has (x-i) ∧ A.has (y-i) := by
  obtain ⟨a,b,ha,hb,e⟩ := A.diff_rep (x-y) (sub_ne_zero.mpr hne)
  refine ⟨x-a,by simpa using ha,?_⟩
  rw [show y-(x-a) = a-(x-y) by abel,e]
  simpa using hb

variable [Fintype G]

theorem of_exceptional (hs : 3 ≤ Nat.card l) (hl : Linear (orb l))
    (he : Exceptional l) : Nonempty (Layer l) := by
  classical
  obtain ⟨hf,H,hH⟩ := he
  rw [Nat.card_eq_fintype_card] at hs
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card l)
  exact ⟨⟨H,o.val,o.property,by rwa [Nat.card_eq_fintype_card],hl,hf,hH⟩⟩

private theorem two_more :
    ∃ a b : A.H, A.has a ∧ A.has b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  classical
  let z : l := ⟨A.o,A.origin⟩
  have hc := A.large
  rw [Nat.card_eq_fintype_card] at hc
  have he : 1 < (Finset.univ.erase z).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp he
  refine ⟨A.index a.property,A.index b.property,A.has_index _,A.has_index _,?_,?_,?_⟩
  · intro e
    have e' : a.val - A.o = 0 := congrArg (fun i : A.H => i.val) e
    exact (Finset.mem_erase.mp ha).1 (Subtype.ext (sub_eq_zero.mp e'))
  · intro e
    have e' : b.val - A.o = 0 := congrArg (fun i : A.H => i.val) e
    exact (Finset.mem_erase.mp hb).1 (Subtype.ext (sub_eq_zero.mp e'))
  intro e
  have e' : a.val - A.o = b.val - A.o := congrArg (fun i : A.H => i.val) e
  exact hab (Subtype.ext (sub_left_inj.mp e'))

/-- The projective plane on the difference subgroup. -/
@[instance_reducible] noncomputable def plane : @ProjectivePlane A.H A.H A.inc := by
  classical
  letI : Membership A.H A.H := A.inc
  have hex : Nonempty (ProjectivePlane A.H A.H) := by
    obtain ⟨a,b,ha,hb,ha0,hb0,hab⟩ := A.two_more
    have hn : ¬ A.has (-a) := by
      simpa only [zero_sub] using A.not_diff A.has_zero ha ha0 ha0.symm
    let : Nondegenerate A.H A.H := {
      exists_point := fun i =>
        ⟨-a + i,by change ¬ A.has (-a + i - i); simpa only [add_sub_cancel_right] using hn⟩
      exists_line := fun x =>
        ⟨x+a,by change ¬ A.has (x - (x + a)); simpa using hn⟩
      eq_or_eq := fun h₁ h₂ h₃ h₄ => A.unique h₁ h₂ h₃ h₄ }
    let : HasLines A.H A.H := {
      ‹Nondegenerate A.H A.H› with
      mkLine := fun {x y} h => Classical.choose (A.join x y h)
      mkLine_ax := fun {x y} h => Classical.choose_spec (A.join x y h) }
    let : HasPoints A.H A.H := HasLines.hasPoints rfl
    have hconf : ∃ (x y z i j k : A.H),
        x ∉ j ∧ x ∉ k ∧ y ∉ i ∧ y ∈ j ∧ y ∈ k ∧ z ∉ i ∧ z ∈ j ∧ z ∉ k := by
      refine ⟨a-b,a,b,-a,0,a,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · change ¬ A.has (a-b-0)
        simpa using A.not_diff ha hb hb0 hab
      · change ¬ A.has (a-b-a)
        rw [show a-b-a = 0-b by abel]
        exact A.not_diff A.has_zero hb hb0 hb0.symm
      · change ¬ A.has (a - -a)
        simpa using A.not_add ha ha ha0 ha0
      · change A.has (a-0); simpa using ha
      · change A.has (a-a); simpa using A.has_zero
      · change ¬ A.has (b - -a)
        simpa using A.not_add hb ha hb0 ha0
      · change A.has (b-0); simpa using hb
      exact A.not_diff hb ha ha0 hab.symm
    exact ⟨{ ‹HasLines A.H A.H›, ‹HasPoints A.H A.H› with exists_config := hconf }⟩
  exact Classical.choice hex

theorem card_diff : Nat.card (diff l) + 1 = Nat.card A.H := by
  classical
  have e : diff l ≃ {g : A.H // g ≠ 0} := by
    rw [A.span]
    exact {
      toFun := fun x => ⟨⟨x.val,x.2.1⟩,fun h => x.2.2 (congrArg (fun z : A.H => z.val) h)⟩
      invFun := fun x => ⟨x.val.val,x.val.property,fun h => x.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun g : A.H => g = 0), Fintype.card_subtype_eq]
  have h : 0 < Fintype.card A.H := Fintype.card_pos
  omega

end Layer
end Erdos19
