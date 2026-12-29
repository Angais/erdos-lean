import ErdosNotes.P19.Basic
import ErdosNotes.P19.Cayley
import Mathlib.Data.Finset.Prod

/-!
# Coloring a translation orbit

If a nonzero translation fixes a line, it fixes every translate of that
line. Linearity then makes the translates pairwise disjoint. Otherwise,
the nonzero ordered differences are all distinct, and the intersection
graph of the translates is a Cayley graph on those differences. We can
color this graph with its degree unless adjoining zero to the difference
set gives a subgroup.
-/

set_option autoImplicit false

namespace Erdos19

variable {G : Type*} [AddCommGroup G]

/-- Every nonzero difference comes from just one ordered pair on a line
with trivial translation stabilizer. -/
theorem card_diff_faithful (l : Set G) [Finite G] (hl : Linear (orb l))
    (inj : Function.Injective (fun g : G => tr g l)) :
    Nat.card (diff l) = Nat.card l * Nat.card l - Nat.card l := by
  classical
  let _ := Fintype.ofFinite G
  let s := l.toFinset
  let f : ↥s.offDiag → ↥(diff l) := fun p =>
    let h := Finset.mem_offDiag.mp p.property
    ⟨p.val.1 - p.val.2, sub_ne_zero.mpr h.2.2, p.val.1, Set.mem_toFinset.mp h.1,
      p.val.2, Set.mem_toFinset.mp h.2.1, rfl⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a,b⟩,hp⟩ ⟨⟨x,y⟩,hq⟩ he
    have e : a - b = x - y := congrArg Subtype.val he
    obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hq
    have eq := hl (tr (-b) l) ⟨-b,rfl⟩ (tr (-y) l) ⟨-y,rfl⟩
      (a-b) (by simpa [tr] using (show a ∈ l from Set.mem_toFinset.mp ha))
      0 (by simpa [tr] using (show b ∈ l from Set.mem_toFinset.mp hb))
      (by rw [e]; simpa [tr] using (show x ∈ l from Set.mem_toFinset.mp hx))
      (by simpa [tr] using (show y ∈ l from Set.mem_toFinset.mp hy))
    have hby : b = y := neg_injective (inj (eq.resolve_left (sub_ne_zero.mpr hab)))
    subst y
    exact Subtype.ext (Prod.ext (sub_left_inj.mp e) rfl)
  have hg : Function.Surjective f := by
    rintro ⟨_,hne,a,ha,b,hb,rfl⟩
    exact ⟨⟨(a,b),Finset.mem_offDiag.mpr
      ⟨Set.mem_toFinset.mpr ha,Set.mem_toFinset.mpr hb,sub_ne_zero.mp hne⟩⟩,rfl⟩
  rw [← Nat.card_eq_of_bijective f ⟨hf,hg⟩,Nat.card_eq_finsetCard,Finset.offDiag_card]
  rw [Nat.card_eq_card_toFinset l]

private theorem diff_neg (l : Set G) : ∀ s ∈ diff l, -s ∈ diff l := by
  rintro s ⟨hne,a,ha,b,hb,rfl⟩
  exact ⟨neg_ne_zero.mpr hne,b,hb,a,ha,neg_sub _ _⟩

private theorem subgroup_or_gap (S : Set G) (h0 : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S) :
    (∃ H : AddSubgroup G, S = {x | x ∈ H ∧ x ≠ 0}) ∨
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a - b ∉ S) := by
  by_cases hn : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a - b ∉ S
  · exact Or.inr hn
  left
  let H : AddSubgroup G := {
    carrier := {x | x = 0 ∨ x ∈ S}
    zero_mem' := Or.inl rfl
    neg_mem' := by
      rintro x (rfl | hx)
      · exact Or.inl neg_zero
      exact Or.inr (hs x hx)
    add_mem' := by
      rintro x y hx hy
      rcases hx with rfl | hx
      · rwa [zero_add]
      rcases hy with rfl | hy
      · rw [add_zero]
        exact Or.inr hx
      by_cases he : x = -y
      · exact Or.inl (he ▸ neg_add_cancel y)
      right
      rw [← sub_neg_eq_add]
      exact Classical.byContradiction fun h => hn ⟨x,hx,-y,hs y hy,he,h⟩ }
  refine ⟨H,Set.ext fun x => ⟨fun hx => ⟨Or.inr hx,fun e => h0 (e ▸ hx)⟩,?_⟩⟩
  rintro ⟨hx,hne⟩
  exact Or.resolve_left hx hne

/-- A nonzero translation fixing one line forces all its translates
to be pairwise disjoint or equal. -/
theorem nonfree_one (l : Set G) (hl : Linear (orb l))
    (hn : ¬ Function.Injective (fun g : G => tr g l)) : Colorable (orb l) 1 := by
  obtain ⟨g,h,he,hn⟩ := Function.not_injective_iff.mp hn
  have stable (a : ↥(orb l)) (x : G) (hx : x ∈ a.val) : x + g - h ∈ a.val := by
    obtain ⟨t,ht⟩ := a.property
    rw [← ht] at hx ⊢
    have hy : x - t + g ∈ tr g l := by
      change x - t + g - g ∈ l
      rw [add_sub_cancel_right]
      exact hx
    change tr g l = tr h l at he
    rw [he] at hy
    change x + g - h - t ∈ l
    rw [show x + g - h - t = x - t + g - h by abel]
    exact hy
  refine ⟨fun _ => 0,fun a b x hxa hxb _ => Subtype.ext ?_⟩
  apply (hl a.val a.property b.val b.property x hxa _ (stable a x hxa)
    hxb (stable b x hxb)).resolve_left
  intro e
  exact hn (add_left_cancel ((sub_eq_iff_eq_add.mp e.symm)))

private theorem short_orbit (l : Set G) [Finite G] (hs : 3 ≤ Nat.card l)
    (hl : Linear (orb l)) (hn : ¬ Function.Injective (fun g : G => tr g l)) :
    Colorable (orb l) (Nat.card (diff l)) := by
  classical
  let _ := Fintype.ofFinite G
  have hpos : 0 < Nat.card (diff l) := by
    rw [Nat.card_eq_fintype_card] at hs
    obtain ⟨a,b,_,hab,_,_⟩ := Fintype.two_lt_card_iff.mp hs
    exact Nat.card_pos_iff.mpr ⟨⟨⟨a.val - b.val,sub_ne_zero.mpr
      (fun h => hab (Subtype.ext h)),a.val,a.property,b.val,b.property,rfl⟩⟩,inferInstance⟩
  obtain ⟨c,hc⟩ := nonfree_one l hl hn
  exact ⟨Fin.castLE hpos ∘ c, fun a b x hxa hxb e =>
    hc a b x hxa hxb (Fin.ext (congrArg (@Fin.val (Nat.card (diff l))) e))⟩

private theorem pull_back (l : Set G) {k : ℕ} (c : G → Fin k)
    (hc : ∀ x y, x-y ∈ diff l → c x ≠ c y) : Colorable (orb l) k := by
  choose r hr using fun a : ↥(orb l) => a.property
  refine ⟨fun a => c (r a),fun a b x hxa hxb he => ?_⟩
  by_cases eq : r a = r b
  · exact Subtype.ext ((hr a).symm.trans (eq ▸ hr b))
  rw [← hr a] at hxa
  rw [← hr b] at hxb
  exact (hc (r a) (r b) ⟨sub_ne_zero.mpr eq,x-r b,hxb,x-r a,hxa,by abel⟩ he).elim

variable [Fintype G]

/-- Each translation orbit either uses at most its contribution to the
point degree or has the subgroup structure of an exceptional orbit. -/
theorem orbit_dichotomy (l : Set G) (hs : 3 ≤ Nat.card l) (hl : Linear (orb l)) :
    Colorable (orb l) (Nat.card (diff l)) ∨ Exceptional l := by
  by_cases inj : Function.Injective (fun g : G => tr g l)
  · have h0 : 0 ∉ diff l := fun h => h.1 rfl
    rcases subgroup_or_gap (diff l) h0 (diff_neg l) with h | h
    · exact Or.inr ⟨inj,h⟩
    have hd : 5 ≤ Nat.card (diff l) := by
      rw [card_diff_faithful l hl inj]
      have hmul := Nat.mul_le_mul_right (Nat.card l) hs
      omega
    obtain ⟨c,hc⟩ := cayley_color (diff l) h0 (diff_neg l) hd h
    exact Or.inl (pull_back l c hc)
  exact Or.inl (short_orbit l hs hl inj)

#print axioms Erdos19.card_diff_faithful
#print axioms Erdos19.nonfree_one
#print axioms Erdos19.orbit_dichotomy

end Erdos19
