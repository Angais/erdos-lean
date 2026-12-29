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

Adapted from google-deepmind/formal-conjectures, revision
d3b74b2516d5aff14ed558968a7459b6718af234, FormalConjectures/ErdosProblems/19.lean.
The definitions EFLConfig, graph and IsShared are retained with local imports.
The line construction and proofs below are new.
-/
import ErdosNotes.P19.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Fintype

/-!
# From a family of cliques to a linear family

Use any labeling of the n cliques by the elements of G. A shared vertex
gives one line, consisting of the labels of its cliques. The union graph
has chromatic number n exactly when the lines can be colored with n colors.
No group structure is needed for this equivalence.
-/

set_option autoImplicit false

namespace Erdos19
open scoped Classical

/-- An edge-disjoint union of n cliques of size n. -/
structure EFLConfig (V : Type*) (n : ℕ) where
  A : Fin n → Finset V
  card_eq : ∀ i, (A i).card = n
  inter_le : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1
  cover : ∀ v, ∃ i, v ∈ A i

namespace EFLConfig

variable {V G : Type*} {n : ℕ} (C : EFLConfig V n)

/-- Distinct vertices are adjacent exactly when they lie in a common clique. -/
def graph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i, u ∈ C.A i ∧ v ∈ C.A i
  symm := ⟨fun _ _ ⟨h, i, hu, hv⟩ => ⟨h.symm, i, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A shared vertex belongs to two or more cliques. -/
def IsShared (v : V) : Prop := ∃ i j, i ≠ j ∧ v ∈ C.A i ∧ v ∈ C.A j

variable (e : Fin n ≃ G)

/-- The labels of the cliques containing a vertex. -/
def line (v : V) : Set G := {x | v ∈ C.A (e.symm x)}

/-- Lines corresponding to shared vertices. -/
def lines : Set (Set G) := {l | ∃ v, C.IsShared v ∧ C.line e v = l}

@[simp] theorem label_mem_line (i : Fin n) (v : V) :
    e i ∈ C.line e v ↔ v ∈ C.A i := by simp [line]

theorem line_card (v : V) :
    Nat.card (C.line e v) = Nat.card {i : Fin n // v ∈ C.A i} :=
  Nat.card_congr (e.symm.subtypeEquiv (fun _ => Iff.rfl))

theorem lines_two : ∀ l ∈ C.lines e, 2 ≤ Nat.card l := by
  rintro _ ⟨v, ⟨i,j,hij,hi,hj⟩, rfl⟩
  rw [C.line_card, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨i,hi⟩, ⟨j,hj⟩, fun h => hij (congrArg Subtype.val h)⟩⟩

theorem lines_three (hm : ∀ v, C.IsShared v → 3 ≤ Nat.card {i : Fin n // v ∈ C.A i}) :
    ∀ l ∈ C.lines e, 3 ≤ Nat.card l := by
  rintro _ ⟨v,hv,rfl⟩
  rw [C.line_card]
  exact hm v hv

private theorem two_cliques {u v : V} {i j : Fin n} (hne : i ≠ j)
    (hui : u ∈ C.A i) (huj : u ∈ C.A j) (hvi : v ∈ C.A i) (hvj : v ∈ C.A j) :
    u = v :=
  Finset.card_le_one.mp (C.inter_le i j hne) _ (Finset.mem_inter.mpr ⟨hui,huj⟩)
    _ (Finset.mem_inter.mpr ⟨hvi,hvj⟩)

theorem lines_linear : Linear (C.lines e) := by
  rintro _ ⟨u,_,rfl⟩ _ ⟨v,_,rfl⟩ x hux y huy hvx hvy
  by_cases h : x = y
  · exact Or.inl h
  exact Or.inr (congrArg (C.line e) (C.two_cliques (e.symm.injective.ne h) hux huy hvx hvy))

theorem shared_inj {u v : V} (hu : C.IsShared u) (h : C.line e u = C.line e v) : u = v := by
  obtain ⟨i,j,hij,hi,hj⟩ := hu
  apply C.two_cliques hij hi hj
  · rwa [← C.label_mem_line e, ← h, C.label_mem_line]
  · rwa [← C.label_mem_line e, ← h, C.label_mem_line]

private def asLine (v : V) (hv : C.IsShared v) : C.lines e :=
  ⟨C.line e v,v,hv,rfl⟩

/-- Relabel the vertices in a fixed clique by a permutation of the colors
to agree with the prescribed colors at all its shared vertices. -/
private theorem extend_clique (c : C.lines e → Fin n)
    (hc : ∀ a b : C.lines e, ∀ x : G, x ∈ a.val → x ∈ b.val → c a = c b → a = b)
    (i : Fin n) :
    ∃ f : C.A i ≃ Fin n, ∀ v : C.A i, ∀ hv : C.IsShared v.val,
      f v = c (C.asLine e v.val hv) := by
  let U := {v : C.A i // C.IsShared v.val}
  let f := Finset.equivFinOfCardEq (C.card_eq i)
  let g := fun v : U => c (C.asLine e v.val.val v.2)
  have hg : Function.Injective g := by
    intro u v huv
    have eq := hc (C.asLine e u.val.val u.2) (C.asLine e v.val.val v.2)
      (e i) ((C.label_mem_line e _ _).mpr u.val.2) ((C.label_mem_line e _ _).mpr v.val.2) huv
    exact Subtype.ext (Subtype.ext (C.shared_inj e u.2 (congrArg Subtype.val eq)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun v : U => f v.val) g
    (f.injective.comp Subtype.val_injective) hg
  exact ⟨f.trans σ, fun v hv => hσ ⟨v,hv⟩⟩

/-- Any n-coloring of the lines extends to the original graph. -/
theorem chromatic_of_lines (hc : Colorable (C.lines e) n) :
    C.graph.chromaticNumber = n := by
  obtain ⟨c,hc⟩ := hc
  choose f hf using C.extend_clique e c hc
  choose index hi using C.cover
  let color := fun v => f (index v) ⟨v,hi v⟩
  have consistent (v : V) (i : Fin n) (h : v ∈ C.A i) : color v = f i ⟨v,h⟩ := by
    by_cases h₁ : index v = i
    · subst i
      rfl
    have hs : C.IsShared v := ⟨index v,i,h₁,hi v,h⟩
    exact (hf (index v) ⟨v,hi v⟩ hs).trans (hf i ⟨v,h⟩ hs).symm
  have upper : C.graph.Colorable n := by
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    rintro u v ⟨huv,i,hu,hv⟩ heq
    rw [consistent u i hu, consistent v i hv] at heq
    exact huv (congrArg Subtype.val ((f i).injective heq))
  -- For any coloring and color i, clique i already uses every color.
  apply (SimpleGraph.chromaticNumber_eq_iff_forall_surjective upper).mpr
  intro d i
  let p := fun u : C.A i => d u.val
  have hp : Function.Injective p := by
    intro u v he
    exact Subtype.ext (by_contra fun h => d.valid ⟨h,i,u.2,v.2⟩ he)
  have hcard : Fintype.card (C.A i) = Fintype.card (Fin n) := Fintype.card_congr (f i)
  obtain ⟨u,hu⟩ := ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hp,hcard⟩).2 i
  exact ⟨u.val,hu⟩

/-- The line formulation is equivalent to the chromatic-number statement. -/
theorem chromatic_iff_lines : C.graph.chromaticNumber = n ↔ Colorable (C.lines e) n := by
  refine ⟨fun hn => ?_, C.chromatic_of_lines e⟩
  obtain ⟨d⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hn.le
  have pick : ∀ l : C.lines e, ∃ v, C.IsShared v ∧ C.line e v = l.val :=
    fun l => l.2
  choose v hv using pick
  refine ⟨fun l => d (v l), ?_⟩
  intro a b x hxa hxb he
  rw [← (hv a).2] at hxa
  rw [← (hv b).2] at hxb
  have eq : v a = v b := by_contra fun h => d.valid ⟨h,e.symm x,hxa,hxb⟩ he
  exact Subtype.ext ((hv a).2.symm.trans ((congrArg (C.line e) eq).trans (hv b).2))

private theorem shifted_line [AddCommGroup G] {v w : V} {g : G} (hv : C.IsShared v)
    (hw : ∀ x, v ∈ C.A (e.symm x) ↔ w ∈ C.A (e.symm (x + g))) :
    tr g (C.line e v) ∈ C.lines e := by
  obtain ⟨i,j,hij,hi,hj⟩ := hv
  have mapped (k : Fin n) (hk : v ∈ C.A k) : w ∈ C.A (e.symm (e k + g)) :=
    (hw (e k)).mp (by rwa [e.symm_apply_apply])
  refine ⟨w, ⟨_,_,?_,mapped i hi,mapped j hj⟩, ?_⟩
  · exact fun h => hij (e.injective (add_right_cancel (e.symm.injective h)))
  · ext x
    change w ∈ C.A (e.symm x) ↔ v ∈ C.A (e.symm (x - g))
    simpa only [sub_add_cancel] using (hw (x - g)).symm

/-- If each translation of the labels can be realized by a vertex permutation,
then every translate of a line is again a line. -/
theorem lines_stable [AddCommGroup G]
    (ha : ∀ g : G, ∃ σ : Equiv.Perm V, ∀ v x,
      v ∈ C.A (e.symm x) ↔ σ v ∈ C.A (e.symm (x + g))) :
    ∀ l ∈ C.lines e, ∀ g, tr g l ∈ C.lines e := by
  rintro _ ⟨v,hv,rfl⟩ g
  obtain ⟨σ,hσ⟩ := ha g
  exact C.shifted_line e (w := σ v) hv (hσ v)

/-- It suffices to realize each translated incidence pattern of size at least
three. This condition leaves the vertices in just two cliques unrestricted. -/
theorem lines_stable_partial [AddCommGroup G]
    (ha : ∀ g : G, ∀ v, 3 ≤ Nat.card {i : Fin n // v ∈ C.A i} → ∃ w,
      ∀ x, v ∈ C.A (e.symm x) ↔ w ∈ C.A (e.symm (x + g))) :
    ∀ l ∈ C.lines e, 3 ≤ Nat.card l → ∀ g, tr g l ∈ C.lines e := by
  rintro _ ⟨v,hv,rfl⟩ h g
  rw [C.line_card] at h
  obtain ⟨w,hw⟩ := ha g v h
  exact C.shifted_line e (w := w) hv hw

open scoped Fin.NatCast in
/-- For cyclic symmetry of the larger incidence patterns it is enough
to check the shift by one. -/
theorem lines_stable_of_cycle_partial [NeZero n]
    (hs : ∀ v, 3 ≤ Nat.card {i : Fin n // v ∈ C.A i} → ∃ w,
      ∀ i, v ∈ C.A i ↔ w ∈ C.A (i + 1)) :
    ∀ l ∈ C.lines (Equiv.refl (Fin n)), 3 ≤ Nat.card l → ∀ g,
      tr g l ∈ C.lines (Equiv.refl (Fin n)) := by
  apply C.lines_stable_partial
  intro g v hv
  have step (k : ℕ) : ∃ w, ∀ i, v ∈ C.A i ↔ w ∈ C.A (i + (k : Fin n)) := by
    induction k with
    | zero => exact ⟨v, by simp⟩
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih
      have hw' : 3 ≤ Nat.card {i : Fin n // w ∈ C.A i} :=
        hv.trans_eq (Nat.card_congr ((Equiv.addRight (k : Fin n)).subtypeEquiv hw))
      obtain ⟨u,hu⟩ := hs w hw'
      refine ⟨u, fun i => ?_⟩
      rw [Nat.cast_succ, ← add_assoc]
      exact (hw i).trans (hu _)
  change ∃ w, ∀ i, v ∈ C.A i ↔ w ∈ C.A (i + g)
  simpa only [Fin.cast_val_eq_self] using step g.val

open scoped Fin.NatCast in
/-- A single permutation cycling the cliques suffices for translation invariance. -/
theorem lines_stable_of_cycle [NeZero n] (σ : Equiv.Perm V)
    (hs : ∀ v i, v ∈ C.A i ↔ σ v ∈ C.A (i + 1)) :
    ∀ l ∈ C.lines (Equiv.refl (Fin n)), ∀ g,
      tr g l ∈ C.lines (Equiv.refl (Fin n)) := by
  apply C.lines_stable
  have step (k : ℕ) : ∃ τ : Equiv.Perm V, ∀ v i,
      v ∈ C.A i ↔ τ v ∈ C.A (i + (k : Fin n)) := by
    induction k with
    | zero => exact ⟨Equiv.refl V, by simp⟩
    | succ k ih =>
      obtain ⟨τ,hτ⟩ := ih
      refine ⟨τ.trans σ, fun v i => ?_⟩
      rw [Nat.cast_succ, ← add_assoc]
      exact (hτ v i).trans (hs _ _)
  intro g
  change ∃ τ : Equiv.Perm V, ∀ v i, v ∈ C.A i ↔ τ v ∈ C.A (i + g)
  simpa only [Fin.cast_val_eq_self] using step g.val

end EFLConfig
end Erdos19
