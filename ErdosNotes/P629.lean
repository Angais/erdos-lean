/-
The definitions of list coloring, n, finite hypergraph coloring and minChromaticEdges
are adapted from google-deepmind/formal-conjectures. The source files are
  FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean
  FormalConjectures/ErdosProblems/629.lean
  FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean
Their documentation has been shortened. The proofs use only Lean and Mathlib.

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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Lattice.Nat

/-!
# Finite upper bounds for Erdős problems 629 and 901

The four list-coloring bounds are n11, n13, n16 and n17 in namespace Erdos629.
The five hypergraph bounds are m11, m13, m14, m16 and m17 in the same namespace.
These are upper bounds for individual arguments. The general questions remain open.

The key is to place different local families at the points of a Fano plane.
Some lines have excess rank. For each combination of local witnesses, we decide
which witnesses to shorten. We include all resulting sets in advance.

A tag records a property of a Boolean painting of the palette and a witness color.
A cover supplies a fixed family of sets, one of which is monochromatic in the
witness color whenever the tag holds. For a complete tag, every painting has
some witness color. Different families for the two colors are allowed for #629.

All counts are upper bounds and allow duplicates to disappear in finite unions.
The small incidence and parity checks are evaluated by the Lean kernel.
-/

set_option autoImplicit false

/-! ## Reduction to an asymmetric obstruction -/

namespace SimpleGraph

/-- Every assignment of k-element lists permits a proper choice. -/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

end SimpleGraph

namespace Erdos629
open SimpleGraph

/-- Least order of a bipartite graph with list chromatic number above k. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}

private theorem finite_choosable {m : ℕ} (G : SimpleGraph (Fin m)) : G.IsKChoosable m := by
  intro L hL
  have hall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion L).card := by
    intro s
    rcases s.eq_empty_or_nonempty with h|⟨u, hu⟩
    · simp [h]
    · have hsub : L u ⊆ s.biUnion L :=
        fun _ hx => Finset.mem_biUnion.mpr ⟨u, hu, hx⟩
      calc
        s.card ≤ m := by simpa using Finset.card_le_univ s
        _ = (L u).card := (hL u).symm
        _ ≤ _ := Finset.card_le_card hsub
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  exact ⟨Coloring.mk f (fun {_ _} h eq => h.ne (hf eq)), hmem⟩

private theorem list_gt {m k : ℕ} {G : SimpleGraph (Fin m)}
    (h : ¬ G.IsKChoosable k) : k < G.listChromaticNumber := by
  by_contra! hle
  have h0 : {j : ℕ | G.IsKChoosable j}.Nonempty := ⟨m, finite_choosable G⟩
  have hc : G.IsKChoosable G.listChromaticNumber := Nat.sInf_mem h0
  apply h
  intro L hL
  have hsub (v : Fin m) : ∃ T ⊆ L v, T.card = G.listChromaticNumber :=
    Finset.exists_subset_card_eq (by rw [hL]; exact hle)
  choose T hT hcard using hsub
  obtain ⟨C, hC⟩ := hc T hcard
  exact ⟨C, fun v => hT v (hC v)⟩

/-- Place F on the left and G on the right of a complete bipartite graph.
Coloring the palette by whether a color appears at left would prevent
a false left list and a true right list simultaneously. -/
theorem of_asymmetric {k m t : ℕ} (F G : Finset (Finset ℕ))
    (hf : F.card ≤ m) (hg : G.card ≤ t)
    (uf : ∀ a ∈ F, a.card = k) (ug : ∀ a ∈ G, a.card = k)
    (h : ∀ c : ℕ → Bool, (∃ a ∈ F, ∀ x ∈ a, c x = false) ∨
      (∃ a ∈ G, ∀ x ∈ a, c x = true)) :
    n k ≤ m+t := by
  classical
  let e := Fintype.equivFin (↥F ⊕ ↥G)
  let side := fun v => Sum.elim (fun _ => false) (fun _ => true) (e.symm v)
  let H := (⊤ : SimpleGraph Bool).comap side
  have hb : H.Colorable 2 := by
    have hc : H.Coloring Bool := Coloring.mk side (fun {_ _} a => a)
    simpa using hc.colorable
  have hn : ¬ H.IsKChoosable k := by
    intro good
    let L := fun v => Sum.elim (fun i : ↥F => i.val) (fun i : ↥G => i.val) (e.symm v)
    have hL (v) : (L v).card = k := by
      unfold L
      cases e.symm v with
      | inl i => exact uf i i.property
      | inr i => exact ug i i.property
    obtain ⟨C, hC⟩ := good L hL
    let c : ℕ → Bool := fun x => decide (∃ i : ↥F, C (e (Sum.inl i)) = x)
    rcases h c with ⟨a, ha, mono⟩ | ⟨a, ha, mono⟩
    · let i : ↥F := ⟨a, ha⟩
      have hi : C (e (Sum.inl i)) ∈ a := by
        simpa [L, i] using hC (e (Sum.inl i))
      have ht := mono _ hi
      have ht' : c (C (e (Sum.inl i))) = true := decide_eq_true (show
        ∃ j : ↥F, C (e (Sum.inl j)) = C (e (Sum.inl i)) from ⟨i, rfl⟩)
      simp [ht] at ht'
    · let i : ↥G := ⟨a, ha⟩
      have hi : C (e (Sum.inr i)) ∈ a := by
        simpa [L, i] using hC (e (Sum.inr i))
      obtain ⟨j, hj⟩ : ∃ j : ↥F, C (e (Sum.inl j)) = C (e (Sum.inr i)) :=
        of_decide_eq_true (mono _ hi)
      exact C.valid (show H.Adj (e (Sum.inl j)) (e (Sum.inr i)) by simp [H, side]) hj
  apply (Nat.sInf_le (s := {v : ℕ | ∃ D : SimpleGraph (Fin v),
    D.Colorable 2 ∧ k < D.listChromaticNumber}) ⟨H, hb, list_gt hn⟩).trans
  simpa using Nat.add_le_add hf hg

theorem of_no_property_B {k m : ℕ} (F : Finset (Finset ℕ)) (hs : F.card ≤ m)
    (hu : ∀ a ∈ F, a.card = k)
    (h : ∀ c : ℕ → Bool, ∃ b, ∃ a ∈ F, ∀ x ∈ a, c x = b) :
    n k ≤ 2*m := by
  rw [two_mul]
  apply of_asymmetric F F hs hs hu hu
  intro c
  obtain ⟨b, hb⟩ := h c
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

end Erdos629

namespace Erdos629

/-! ## Covers and disjoint copies of a palette -/

/-- A uniform family, of size at most m, without Property B. -/
def Obstruction (k m : ℕ) : Prop :=
  ∃ F : Finset (Finset ℕ), F.card ≤ m ∧ (∀ a ∈ F, a.card = k) ∧
    ∀ c : ℕ → Bool, ∃ b, ∃ a ∈ F, ∀ x ∈ a, c x = b

theorem Obstruction.bound {k m : ℕ} (h : Obstruction k m) : n k ≤ 2*m := by
  obtain ⟨F, hs, hu, hc⟩ := h
  exact of_no_property_B F hs hu hc

abbrev Palette := ℕ → Prop
abbrev Tag := (ℕ → Bool) → Bool → Prop
def Anywhere : Palette := fun _ => True
def Below (n : ℕ) : Palette := fun x => x < n
def Complete (P : Tag) : Prop := ∀ c, ∃ b, P c b
def Both (P Q : Tag) : Tag := fun c b => P c b ∧ Q c b
def Either (P Q : Tag) : Tag := fun c b => P c b ∨ Q c b

/-- There are at most m k-sets, using only colors in s, which witness
the tag P. That is, whenever P holds for a coloring c and a value b,
at least one of the k-sets is monochromatic in that value. -/
def Cover (s : Palette) (P : Tag) (k m : ℕ) : Prop :=
  ∃ F : Finset (Finset ℕ), F.card ≤ m ∧
    (∀ a ∈ F, a.card = k ∧ ∀ x ∈ a, s x) ∧
    ∀ c b, P c b → ∃ a ∈ F, ∀ x ∈ a, c x = b

def OnRow (i : ℕ) (P : Tag) : Tag := fun c => P (fun x => c (Nat.pair i x))
def Row (i : ℕ) : Palette := fun x => (Nat.unpair x).1 = i
def Triple (i j l : ℕ) (P Q R : Tag) : Tag :=
  Both (OnRow i P) (Both (OnRow j Q) (OnRow l R))

namespace Cover
variable {s t u : Palette} {P Q R : Tag} {k m l n r d : ℕ}

theorem obstruction (h : Cover s P k m) (hp : Complete P) : Obstruction k m := by
  obtain ⟨F, hs, hu, hc⟩ := h
  refine ⟨F, hs, fun a ha => (hu a ha).1, fun c => ?_⟩
  obtain ⟨b, hb⟩ := hp c
  exact ⟨b, hc c b hb⟩

theorem weaken (h : Cover s P k m) (hst : ∀ x, s x → t x) : Cover t P k m := by
  obtain ⟨F, hs, hu, hc⟩ := h
  exact ⟨F, hs, fun a ha => ⟨(hu a ha).1, fun x hx => hst x ((hu a ha).2 x hx)⟩, hc⟩

theorem restrict (h : Cover s P k m) (hp : ∀ c b, Q c b → P c b) : Cover s Q k m := by
  obtain ⟨F, hs, hu, hc⟩ := h
  exact ⟨F, hs, hu, fun c b hq => hc c b (hp c b hq)⟩

theorem alt (h : Cover s P k m) (g : Cover s Q k n) : Cover s (Either P Q) k (m+n) := by
  obtain ⟨F, hs, hu, hc⟩ := h
  obtain ⟨G, ht, hv, hd⟩ := g
  refine ⟨F ∪ G, (Finset.card_union_le ..).trans (Nat.add_le_add hs ht), ?_, ?_⟩
  · intro a ha
    exact (Finset.mem_union.mp ha).elim (hu a) (hv a)
  · intro c b hq
    rcases hq with hp|hp
    · obtain ⟨a, ha, hm⟩ := hc c b hp
      exact ⟨a, Finset.mem_union_left _ ha, hm⟩
    · obtain ⟨a, ha, hm⟩ := hd c b hp
      exact ⟨a, Finset.mem_union_right _ ha, hm⟩

theorem mul (h : Cover s P k m) (g : Cover t Q l n)
    (dis : ∀ x, s x → t x → False) :
    Cover (fun x => s x ∨ t x) (Both P Q) (k+l) (m*n) := by
  obtain ⟨F, hs, hu, hc⟩ := h
  obtain ⟨G, ht, hv, hd⟩ := g
  refine ⟨Finset.image₂ (· ∪ ·) F G,
    (Finset.card_image₂_le ..).trans (Nat.mul_le_mul hs ht), ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv', w, hw, rfl⟩ := Finset.mem_image₂.mp ha
    obtain ⟨ev, pv⟩ := hu v hv'
    obtain ⟨ew, pw⟩ := hv w hw
    have d : Disjoint v w := Finset.disjoint_left.mpr
      fun {x} hvx hwx => dis x (pv x hvx) (pw x hwx)
    exact ⟨by rw [Finset.card_union_of_disjoint d, ev, ew],
      fun x hx => (Finset.mem_union.mp hx).imp (pv x) (pw x)⟩
  · rintro c b ⟨hp, hq⟩
    obtain ⟨v, hv', pv⟩ := hc c b hp
    obtain ⟨w, hw, pw⟩ := hd c b hq
    exact ⟨v ∪ w, Finset.mem_image₂.mpr ⟨v, hv', w, hw, rfl⟩,
      fun x hx => (Finset.mem_union.mp hx).elim (pv x) (pw x)⟩

theorem row (h : Cover s P k m) (i : ℕ) : Cover (Row i) (OnRow i P) k m := by
  obtain ⟨F, hs, hu, hc⟩ := h
  have inj : Function.Injective (Nat.pair i) :=
    fun _ _ he => (Nat.pair_eq_pair.mp he).2
  refine ⟨F.image (Finset.image (Nat.pair i)), Finset.card_image_le.trans hs, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨(Finset.card_image_of_injective v inj).trans (hu v hv).1, ?_⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    simp [Row]
  · intro c b hp
    obtain ⟨v, hv, pv⟩ := hc (fun x => c (Nat.pair i x)) b hp
    refine ⟨_, Finset.mem_image_of_mem _ hv, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact pv y hy

theorem triple (h : Cover s P k m) (g : Cover t Q l n) (f : Cover u R r d)
    {i j a : ℕ} (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    Cover Anywhere (Triple i j a P Q R) (k+(l+r)) (m*(n*d)) := by
  have t' := (g.row j).mul (f.row a) (fun _ hx hy => hja (hx.symm.trans hy))
  have p := (h.row i).mul t' (fun _ hx hy => hy.elim
    (fun eq => hij (hx.symm.trans eq)) (fun eq => hia (hx.symm.trans eq)))
  exact p.weaken (fun _ _ => trivial)

end Cover
end Erdos629

namespace Erdos629
open Finset

/-! ## Extensions and transversals in the Hanson–MacGillivray–Toft construction -/

/-- A matched pair in positions g + 2i and g + 2i + 1. -/
def Pairs (g k : ℕ) : Tag := fun c b =>
  ∃ i < k, c (g+2*i) = b ∧ c (g+2*i+1) = b

/-- Pick right endpoints on S and left endpoints elsewhere. -/
def pick (g : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  g + 2*i + if i ∈ S then 1 else 0

def Transversals (g k : ℕ) (A : ℕ → Prop) : Tag := fun c b =>
  ∃ S : Finset ℕ, S ⊆ range k ∧ A S.card ∧ ∀ i < k, c (pick g S i) = b

/-- A core with a matched pair, or an allowed transversal by itself. -/
def HMT (P : Tag) (g k : ℕ) (A : Bool → ℕ → Prop) : Tag :=
  Either (Both P (Pairs g k)) (fun c b => Transversals g k (A b) c b)

/-- The permitted weights may differ for the two witness colors.
If a free pair is available we can increase the weight by one. Otherwise
all pairs are split and we can pass to the complementary transversal. -/
theorem hmt_complete {P : Tag} (hp : Complete P) (g k : ℕ) {A : Bool → ℕ → Prop}
    (hnext : ∀ b r, ¬ A b r → A b (r+1))
    (hcomp : ∀ b r s, r+s = k → ¬ A (!b) r → A b s) :
    Complete (HMT P g k A) := by
  intro c
  obtain ⟨b, hb⟩ := hp c
  by_cases h : Pairs g k c b
  · exact ⟨b, Or.inl ⟨hb, h⟩⟩
  let S := (range k).filter (fun i => c (g+2*i) = b)
  have sub : S ⊆ range k := filter_subset ..
  have mem (i : ℕ) (hi : i < k) : i ∈ S ↔ c (g+2*i) = b := by simp [S, hi]
  have opp {x y : Bool} (he : x ≠ y) : x = !y := by cases x <;> cases y <;> simp_all
  have pm (i : ℕ) (hi : i < k) : c (pick g S i) = !b := by
    by_cases hS : i ∈ S
    · simp only [pick, ite_eq_left hS]
      exact opp (fun hj => h ⟨i, hi, (mem i hi).mp hS, hj⟩)
    · simp only [pick, ite_eq_right hS, Nat.add_zero]
      exact opp (fun hj => hS ((mem i hi).mpr hj))
  by_cases ok : A (!b) S.card
  · exact ⟨!b, Or.inr ⟨S, sub, ok, pm⟩⟩
  by_cases free : ∃ j < k, j ∉ S ∧ c (g+2*j+1) ≠ b
  · obtain ⟨j, hj, hS, hj'⟩ := free
    refine ⟨!b, Or.inr ⟨insert j S, insert_subset (mem_range.mpr hj) sub, ?_, ?_⟩⟩
    · rw [card_insert_of_notMem hS]
      exact hnext _ _ ok
    · intro i hi
      by_cases he : i = j
      · subst i
        simpa [pick] using opp hj'
      · simpa [pick, he] using pm i hi
  · refine ⟨b, Or.inr ⟨range k \ S, sdiff_subset, ?_, ?_⟩⟩
    · exact hcomp _ _ _ (by rw [Nat.add_comm, card_sdiff_add_card_eq_card sub, card_range]) ok
    · intro i hi
      by_cases hS : i ∈ S
      · simpa [pick, hS] using (mem i hi).mp hS
      · simp only [pick, mem_sdiff, mem_range, hi, hS, not_false_eq_true, and_self, ite_true]
        exact of_not_not (fun hj => free ⟨i, hi, hS, hj⟩)

def EvenWeight (r : ℕ) := r % 2 = 0

theorem hmt_odd {P : Tag} (hp : Complete P) (g k : ℕ) (hk : k % 2 = 1) :
    Complete (HMT P g k (fun _ => EvenWeight)) := by
  apply hmt_complete hp
  · intro _ r
    unfold EvenWeight
    omega
  · intro _ r s he
    unfold EvenWeight
    omega

theorem pairs_cover (g k : ℕ) :
    Cover (fun x => g ≤ x ∧ x < g+2*k) (Pairs g k) 2 k := by
  let f := fun i : ℕ => ({g+2*i, g+2*i+1} : Finset ℕ)
  refine ⟨(range k).image f, card_image_le.trans (card_range k).le, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    have hi' := mem_range.mp hi
    constructor
    · simp [f]
    · intro x hx
      simp only [f, mem_insert, mem_singleton] at hx
      omega
  · rintro c b ⟨i, hi, hl, hr⟩
    refine ⟨f i, mem_image_of_mem f (mem_range.mpr hi), ?_⟩
    simp [f, hl, hr]

theorem extensions_cover {g k m : ℕ} {P : Tag} (hc : Cover (Below g) P k m) :
    Cover (Below (g+2*(k+2))) (Both P (Pairs g (k+2))) (k+2) (m*(k+2)) := by
  apply (hc.mul (pairs_cover g (k+2)) fun _ hs ht => Nat.not_le.mpr hs ht.1).weaken
  rintro x (h|h)
  · unfold Below at *
    omega
  · exact h.2

private theorem path_cover {P : Tag} {m g r k : ℕ} (hr : r ≤ k)
    (F : Finset (Finset ℕ)) (hf : F.card ≤ m)
    (hw : ∀ c b, P c b → ∃ S ∈ F, ∀ i < r, c (pick g S i) = b) :
    Cover (Below (g+2*k)) P r m := by
  let f := fun S : Finset ℕ => (range r).image (pick g S)
  refine ⟨F.image f, card_image_le.trans hf, ?_, ?_⟩
  · intro a ha
    obtain ⟨S, hS, rfl⟩ := mem_image.mp ha
    have inj : Function.Injective (pick g S) := by
      intro i j he
      unfold pick at he
      split_ifs at he <;> omega
    constructor
    · exact (card_image_of_injective _ inj).trans (card_range _)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hi' := mem_range.mp hi
      unfold Below pick
      split <;> omega
  · intro c b hp
    obtain ⟨S, hS, hm⟩ := hw c b hp
    refine ⟨f S, mem_image_of_mem f hS, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hm i (mem_range.mp hi)

theorem transversals_short {k r : ℕ} (g : ℕ) (A : ℕ → Prop) (hr : r ≤ k) :
    Cover (Below (g+2*k)) (Transversals g k A) r (2^r) := by
  apply path_cover hr (range r).powerset (by simp)
  rintro c b ⟨S, _, _, hm⟩
  refine ⟨S ∩ range r, mem_powerset.mpr inter_subset_right, ?_⟩
  intro i hi
  simpa [pick, hi] using hm i (hi.trans_le hr)

theorem transversals_cover {k m : ℕ} (g : ℕ) (A : ℕ → Prop) [DecidablePred A]
    (hc : ((range k).powerset.filter (fun S => A S.card)).card ≤ m) :
    Cover (Below (g+2*k)) (Transversals g k A) k m := by
  apply path_cover (le_refl _) _ hc
  rintro c b ⟨S, hS, hA, hm⟩
  exact ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hS, hA⟩, hm⟩

/-- Dropping the last bit is injective on any fixed parity class. -/
theorem transversals_parity (g k p : ℕ) :
    Cover (Below (g+2*k)) (Transversals g k (fun r => r % 2 = p)) k (2^(k-1)) := by
  apply transversals_cover
  let F := (range k).powerset.filter (fun S => S.card % 2 = p)
  let f := fun S : Finset ℕ => S.erase (k-1)
  have sub : F.image f ⊆ (range (k-1)).powerset := by
    intro a ha
    obtain ⟨S, hS, rfl⟩ := mem_image.mp ha
    have hsub := mem_powerset.mp (mem_filter.mp hS).1
    apply mem_powerset.mpr
    intro i hi
    have hlt := mem_range.mp (hsub (mem_erase.mp hi).2)
    have hne := (mem_erase.mp hi).1
    exact mem_range.mpr (by omega)
  have inj : Set.InjOn f F := by
    intro S hS T hT he
    have ps : S.card % 2 = p := (mem_filter.mp hS).2
    have pt : T.card % 2 = p := (mem_filter.mp hT).2
    change S.erase (k-1) = T.erase (k-1) at he
    by_cases hs : k-1 ∈ S <;> by_cases ht : k-1 ∈ T
    · exact (insert_erase hs).symm.trans ((congrArg (insert (k-1)) he).trans (insert_erase ht))
    · rw [erase_eq_of_notMem ht] at he
      have ec := card_erase_add_one hs
      rw [he] at ec
      omega
    · rw [erase_eq_of_notMem hs] at he
      have ec := card_erase_add_one ht
      rw [← he] at ec
      omega
    · simpa only [erase_eq_of_notMem hs, erase_eq_of_notMem ht] using he
  calc
    F.card = (F.image f).card := (card_image_of_injOn inj).symm
    _ ≤ _ := (card_le_card sub).trans (by simp)

end Erdos629

namespace Erdos629

/-! ## The Fano plane -/

/-- Fano points 0, 1, 2 lie on one line. Each remaining line has
one of them first, then two points among 3, 4, 5, 6. -/
def Line (P : ℕ → Tag) (i j l : ℕ) : Tag := Both (P i) (Both (P j) (P l))
def Fano (P : ℕ → Tag) : Tag :=
  Either (Line P 0 1 2)
  (Either (Line P 0 3 4)
  (Either (Line P 0 5 6)
  (Either (Line P 1 3 5)
  (Either (Line P 1 4 6)
  (Either (Line P 2 3 6) (Line P 2 4 5))))))

private theorem fano_bool : ∀ a b c d e f g : Bool,
    (b=a ∧ c=a) ∨ (d=a ∧ e=a) ∨ (f=a ∧ g=a) ∨ (d=b ∧ f=b) ∨
    (e=b ∧ g=b) ∨ (d=c ∧ g=c) ∨ (e=c ∧ f=c) := by decide +kernel

theorem fano_complete (P : ℕ → Tag) (hp : ∀ i, Complete (P i)) : Complete (Fano P) := by
  intro c
  choose b hb using (fun i => hp i c)
  have pick (i j l : ℕ) (h : b j = b i ∧ b l = b i) : Line P i j l c (b i) :=
    ⟨hb i, h.1 ▸ hb j, h.2 ▸ hb l⟩
  rcases fano_bool (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) with h|h|h|h|h|h|h
  · exact ⟨_, Or.inl (pick 0 1 2 h)⟩
  · exact ⟨_, Or.inr (Or.inl (pick 0 3 4 h))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl (pick 0 5 6 h)))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (pick 1 3 5 h))))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pick 1 4 6 h)))))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pick 2 3 6 h))))))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pick 2 4 5 h))))))⟩

def Atom (i : ℕ) : Tag := fun c b => c i = b
def Plane : Tag := Fano Atom

theorem atom_cover {g i : ℕ} (hi : i < g) : Cover (Below g) (Atom i) 1 1 := by
  refine ⟨{{i}}, by simp, ?_, ?_⟩
  · simp [Below, hi]
  · simp [Atom]

theorem line_cover (i j l : ℕ) (hij : i < j) (hjl : j < l) (hl : l < 7) :
    Cover (Below 7) (Line Atom i j l) 3 1 := by
  refine ⟨{{i, j, l}}, by simp, ?_, ?_⟩
  · have hi := hij.trans hjl
    simp [Below, hij.ne, hjl.ne, hi.ne, hi.trans hl, hjl.trans hl, hl]
  · simp [Line, Both, Atom]

theorem plane_complete : Complete Plane := fano_complete _ (fun i c => ⟨c i, rfl⟩)

theorem plane_cover : Cover (Below 7) Plane 3 7 := by
  exact (line_cover 0 1 2 (by decide) (by decide) (by decide)).alt <|
    (line_cover 0 3 4 (by decide) (by decide) (by decide)).alt <|
    (line_cover 0 5 6 (by decide) (by decide) (by decide)).alt <|
    (line_cover 1 3 5 (by decide) (by decide) (by decide)).alt <|
    (line_cover 1 4 6 (by decide) (by decide) (by decide)).alt <|
    (line_cover 2 3 6 (by decide) (by decide) (by decide)).alt <|
      line_cover 2 4 5 (by decide) (by decide) (by decide)

/-- Every line meets 012. -/
theorem plane_short : Cover (Below 7) Plane 1 3 := by
  apply ((atom_cover (show 0 < 7 by decide)).alt <|
    (atom_cover (show 1 < 7 by decide)).alt (atom_cover (show 2 < 7 by decide))).restrict
  intro c b h
  rcases h with h|h|h|h|h|h|h
  · exact Or.inl h.1
  · exact Or.inl h.1
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)
  · exact Or.inr (Or.inr h.1)

end Erdos629

namespace Erdos629

/-! ## Three heavy points on one line -/

/-- Outer Fano plane with the three heavy points on 012, two light
points on 34, and two more on 56. All seven palettes are disjoint. -/
def Outer (H P Q : Tag) : Tag :=
  Fano fun i => OnRow i (if i < 3 then H else if i < 5 then P else Q)

theorem outer_complete {H P Q : Tag} (hh : Complete H) (hp : Complete P) (hq : Complete Q) :
    Complete (Outer H P Q) := by
  apply fano_complete
  intro i c
  unfold OnRow
  split_ifs
  · exact hh _
  · exact hp _
  · exact hq _

theorem outer_cover {H P Q : Tag} {s u v : Palette} {k l m p q d : ℕ}
    (hhh : Cover Anywhere (Triple 0 1 2 H H H) (k+(l+l)) d)
    (hh : Cover s H k m) (hp : Cover u P l p) (hq : Cover v Q l q) :
    Cover Anywhere (Outer H P Q) (k+(l+l))
      (d + (m*(p*p) + (m*(q*q) + (m*(p*q) + (m*(p*q) + (m*(p*q) + m*(p*q))))))) := by
  exact hhh.alt <|
    (hh.triple hp hp (show 0 ≠ 3 by decide) (show 0 ≠ 4 by decide) (by decide)).alt <|
    (hh.triple hq hq (show 0 ≠ 5 by decide) (show 0 ≠ 6 by decide) (by decide)).alt <|
    (hh.triple hp hq (show 1 ≠ 3 by decide) (show 1 ≠ 5 by decide) (by decide)).alt <|
    (hh.triple hp hq (show 1 ≠ 4 by decide) (show 1 ≠ 6 by decide) (by decide)).alt <|
    (hh.triple hp hq (show 2 ≠ 3 by decide) (show 2 ≠ 6 by decide) (by decide)).alt <|
      hh.triple hp hq (show 2 ≠ 4 by decide) (show 2 ≠ 5 by decide) (by decide)

/-- When the light rank is a+2 and the heavy rank a+4, we must save
four positions on line 012. With at least two E tags we shorten two
of them by two. With one E we shorten it by four. If all three are T
we shorten one T by four. -/
theorem heavy_four {E T : Tag} {s : Palette} {a e t p r u : ℕ}
    (he : Cover s E (a+4) e) (ht : Cover s T (a+4) t)
    (hep : Cover s E (a+2) p) (her : Cover s E a r) (htu : Cover s T a u) :
    Cover Anywhere (Triple 0 1 2 (Either E T) (Either E T) (Either E T))
      ((a+4)+((a+2)+(a+2)))
      (p*(p*(e+t)) + (p*(t*p) + (t*(p*p) + (r*(t*t) + (t*(r*t) + (t*(t*r) + t*(t*u))))))) := by
  have i : (0 : ℕ) ≠ 1 := by decide
  have j : (0 : ℕ) ≠ 2 := by decide
  have l : (1 : ℕ) ≠ 2 := by decide
  have eeh := hep.triple hep (he.alt ht) i j l
  have ete := hep.triple ht hep i j l
  have tee := ht.triple hep hep i j l
  have ett := her.triple ht ht i j l
  have tet := ht.triple her ht i j l
  have tte := ht.triple ht her i j l
  have ttt := ht.triple ht htu i j l
  rw [show (a+2)+((a+2)+(a+4)) = (a+4)+((a+2)+(a+2)) by omega] at eeh
  rw [show (a+2)+((a+4)+(a+2)) = (a+4)+((a+2)+(a+2)) by omega] at ete
  rw [show a+((a+4)+(a+4)) = (a+4)+((a+2)+(a+2)) by omega] at ett
  rw [show (a+4)+(a+(a+4)) = (a+4)+((a+2)+(a+2)) by omega] at tet
  rw [show (a+4)+((a+4)+a) = (a+4)+((a+2)+(a+2)) by omega] at tte ttt
  apply (eeh.alt (ete.alt (tee.alt (ett.alt (tet.alt (tte.alt ttt)))))).restrict
  rintro c b ⟨x, y, z⟩
  rcases x with xe|xt
  · rcases y with ye|yt
    · exact Or.inl ⟨xe, ye, z⟩
    · rcases z with ze|zt
      · exact Or.inr (Or.inl ⟨xe, yt, ze⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨xe, yt, zt⟩)))
  · rcases y with ye|yt <;> rcases z with ze|zt
    · exact Or.inr (Or.inr (Or.inl ⟨xt, ye, ze⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨xt, ye, zt⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨xt, yt, ze⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨xt, yt, zt⟩)))))

/-- For a difference of one in rank we save two positions on a heavy line.
Shorten the first E, or the last T if no E is available. -/
theorem heavy_two {x y z : ℕ} {E T : Tag} {s : Palette} {a e t p u : ℕ}
    (he : Cover s E (a+2) e) (ht : Cover s T (a+2) t)
    (hep : Cover s E a p) (htu : Cover s T a u)
    (i : x ≠ y) (j : x ≠ z) (l : y ≠ z) :
    Cover Anywhere (Triple x y z (Either E T) (Either E T) (Either E T))
      ((a+2)+((a+1)+(a+1)))
      (p*((e+t)*(e+t)) + (t*(p*(e+t)) + (t*(t*p) + t*(t*u)))) := by
  have h := he.alt ht
  have ehh := hep.triple h h i j l
  have teh := ht.triple hep h i j l
  have tte := ht.triple ht hep i j l
  have ttt := ht.triple ht htu i j l
  rw [show a+((a+2)+(a+2)) = (a+2)+((a+1)+(a+1)) by omega] at ehh
  rw [show (a+2)+(a+(a+2)) = (a+2)+((a+1)+(a+1)) by omega] at teh
  rw [show (a+2)+((a+2)+a) = (a+2)+((a+1)+(a+1)) by omega] at tte ttt
  apply (ehh.alt (teh.alt (tte.alt ttt))).restrict
  rintro c b ⟨x, y, z⟩
  rcases x with xe|xt
  · exact Or.inl ⟨xe, y, z⟩
  · rcases y with ye|yt
    · exact Or.inr (Or.inl ⟨xt, ye, z⟩)
    · rcases z with ze|zt
      · exact Or.inr (Or.inr (Or.inl ⟨xt, yt, ze⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨xt, yt, zt⟩))

end Erdos629

namespace Erdos629

/-! ## The list-coloring bounds at 11 and 17 -/

def E₅ := Both Plane (Pairs 7 5)
def T₅ := Transversals 7 5 EvenWeight
def H₅ := Either E₅ T₅

theorem h5_complete : Complete H₅ := hmt_odd plane_complete 7 5 (by decide)
theorem e5_cover : Cover (Below 17) E₅ 5 35 := extensions_cover plane_cover
theorem t5_cover : Cover (Below 17) T₅ 5 16 := transversals_parity 7 5 0
theorem h5_cover : Cover (Below 17) H₅ 5 51 := e5_cover.alt t5_cover

theorem e5_three : Cover (Below 17) E₅ 3 7 := by
  have h := plane_cover.weaken (t := Below 17) (fun _ hx => lt_trans hx (show 7 < 17 by decide))
  apply h.restrict
  exact fun _ _ h => h.1

theorem e5_one : Cover (Below 17) E₅ 1 3 := by
  have h := plane_short.weaken (t := Below 17) (fun _ hx => lt_trans hx (show 7 < 17 by decide))
  apply h.restrict
  exact fun _ _ h => h.1

theorem t5_one : Cover (Below 17) T₅ 1 2 :=
  transversals_short 7 EvenWeight (show 1 ≤ 5 by decide)

theorem t5_three : Cover (Below 17) T₅ 3 8 :=
  transversals_short 7 EvenWeight (show 3 ≤ 5 by decide)

theorem h5_three : Cover (Below 17) H₅ 3 15 := e5_three.alt t5_three

theorem heavy11 : Cover Anywhere (Triple 0 1 2 H₅ H₅ H₅) 11 6883 :=
  heavy_four (a := 1) e5_cover t5_cover e5_three e5_one t5_one

theorem heavy13 : Cover Anywhere (Triple 0 1 2 H₅ H₅ H₅) 13 27759 :=
  heavy_two (a := 3) e5_cover t5_cover e5_three t5_three (by decide) (by decide) (by decide)

/-- 6 × 51 × 7² ordinary lists plus 6883 lists on the heavy line. -/
theorem obstruction11 : Obstruction 11 21877 :=
  (outer_cover heavy11 h5_cover plane_cover plane_cover).obstruction
    (outer_complete h5_complete plane_complete plane_complete)

theorem n11 : n 11 ≤ 43754 := obstruction11.bound

def E₇ := Both H₅ (Pairs 17 7)
def T₇ := Transversals 17 7 EvenWeight
def H₇ := Either E₇ T₇

theorem h7_complete : Complete H₇ := hmt_odd h5_complete 17 7 (by decide)
theorem e7_cover : Cover (Below 31) E₇ 7 357 := extensions_cover h5_cover
theorem t7_cover : Cover (Below 31) T₇ 7 64 := transversals_parity 17 7 0
theorem h7_cover : Cover (Below 31) H₇ 7 421 := e7_cover.alt t7_cover

theorem e7_five : Cover (Below 31) E₇ 5 51 := by
  have h := h5_cover.weaken (t := Below 31) (fun _ hx => lt_trans hx (show 17 < 31 by decide))
  apply h.restrict
  exact fun _ _ h => h.1

theorem e7_three : Cover (Below 31) E₇ 3 15 := by
  have h := h5_three.weaken (t := Below 31) (fun _ hx => lt_trans hx (show 17 < 31 by decide))
  apply h.restrict
  exact fun _ _ h => h.1

theorem t7_three : Cover (Below 31) T₇ 3 8 :=
  transversals_short 17 EvenWeight (show 3 ≤ 7 by decide)

/-- 6 × 421 × 51² ordinary lists, with the shorter core covers on 012. -/
theorem obstruction17 : Obstruction 17 8215163 :=
  (outer_cover (heavy_four (a := 3) e7_cover t7_cover e7_five e7_three t7_three)
    h7_cover h5_cover h5_cover).obstruction (outer_complete h7_complete h5_complete h5_complete)

theorem n17 : n 17 ≤ 16430326 := obstruction17.bound

end Erdos629

namespace Erdos629

/-! ## The asymmetric construction at 13 -/

/-- Only witness color b is required. -/
def AtColor (b : Bool) (P : Tag) : Tag := fun c d => d = b ∧ P c d
def Mirror (P : Tag) : Tag := fun c b => P (fun x => !(c x)) (!b)

theorem mirror_complete {P : Tag} (hp : Complete P) : Complete (Mirror P) := by
  intro c
  obtain ⟨b, hb⟩ := hp (fun x => !(c x))
  exact ⟨!b, by simpa [Mirror]⟩

theorem Cover.mirror {P : Tag} {s : Palette} {k m : ℕ} {b : Bool}
    (h : Cover s (AtColor b P) k m) : Cover s (AtColor (!b) (Mirror P)) k m := by
  obtain ⟨F, hs, hu, hc⟩ := h
  refine ⟨F, hs, hu, ?_⟩
  rintro c d ⟨rfl, hp⟩
  obtain ⟨a, ha, hm⟩ := hc (fun x => !(c x)) b ⟨rfl, by simpa [Mirror] using hp⟩
  refine ⟨a, ha, fun x hx => ?_⟩
  simpa using congrArg Bool.not (hm x hx)

theorem asymmetric_bound {P : Tag} {s u : Palette} {k m t : ℕ}
    (hp : Complete P) (h : Cover s (AtColor false P) k m)
    (g : Cover u (AtColor true P) k t) : n k ≤ m+t := by
  obtain ⟨F, hf, uf, cf⟩ := h
  obtain ⟨G, hg, ug, cg⟩ := g
  apply of_asymmetric F G hf hg (fun a ha => (uf a ha).1) (fun a ha => (ug a ha).1)
  intro c
  obtain ⟨b, hb⟩ := hp c
  cases b
  · exact Or.inl (cf c false ⟨rfl, hb⟩)
  · exact Or.inr (cg c true ⟨rfl, hb⟩)

theorem project_outer {P Q H : Tag} {s : Palette} {k m : ℕ} {b : Bool}
    (h : Cover s (Outer H (AtColor b P) (AtColor b Q)) k m) :
    Cover s (AtColor b (Outer H P Q)) k m := by
  apply h.restrict
  rintro c d ⟨rfl, hp⟩
  simpa [Outer, Fano, Line, OnRow, Either, Both, AtColor] using hp

/-- Two disjoint pairs on the false side and their four transversals
on the true side. -/
def BaseJ : Tag := fun c b =>
  if b then Transversals 0 2 (fun _ => True) c b else Pairs 0 2 c b

theorem baseJ_complete : Complete BaseJ := by
  intro c
  by_cases h : Pairs 0 2 c false
  · exact ⟨false, h⟩
  let S := (Finset.range 2).filter (fun i => c (0+2*i) = false)
  refine ⟨true, show Transversals 0 2 (fun _ => True) c true from
    ⟨S, Finset.filter_subset .., trivial, ?_⟩⟩
  intro i hi
  by_cases he : c (0+2*i) = false
  · have hr : c (0+2*i+1) = true := Bool.eq_true_of_not_eq_false
      (fun hr => h ⟨i, hi, he, hr⟩)
    simp only [pick, S, Finset.mem_filter, Finset.mem_range, hi, he, and_self, ite_true]
    exact hr
  · simp only [pick, S, Finset.mem_filter, Finset.mem_range, hi, he]
    exact Bool.eq_true_of_not_eq_false he

def J : Tag := HMT BaseJ 4 4 (fun b r => r % 2 = if b then 1 else 0)

theorem j_complete : Complete J := by
  apply hmt_complete baseJ_complete
  · intro b r
    cases b <;> simp <;> omega
  · intro b r s he
    cases b <;> simp <;> omega

theorem j_false : Cover (Below 12) (AtColor false J) 4 16 := by
  have hp : Cover (Below 4) (Pairs 0 2) 2 2 :=
    (pairs_cover 0 2).weaken (fun _ hx => hx.2)
  apply ((extensions_cover hp).alt (transversals_parity 4 4 0)).restrict
  rintro c b ⟨rfl, h⟩
  exact h

theorem j_true : Cover (Below 12) (AtColor true J) 4 24 := by
  have hp : Cover (Below 4) (Transversals 0 2 (fun _ => True)) 2 4 :=
    transversals_short 0 _ (show 2 ≤ 2 by decide)
  apply ((extensions_cover hp).alt (transversals_parity 4 4 1)).restrict
  rintro c b ⟨rfl, h⟩
  exact h

theorem n13 : n 13 ≤ 297054 := by
  have f : Cover Anywhere (AtColor false (Outer H₅ J (Mirror J))) 13 148527 :=
    project_outer (outer_cover heavy13 h5_cover j_false j_true.mirror)
  have t : Cover Anywhere (AtColor true (Outer H₅ J (Mirror J))) 13 148527 :=
    project_outer (outer_cover heavy13 h5_cover j_true j_false.mirror)
  exact asymmetric_bound (outer_complete h5_complete j_complete (mirror_complete j_complete)) f t

/-! ## A symmetric family of 23 four-sets -/

/-- The symmetric variant uses a triangle at the base. -/
def Triangle : Tag := Either (Both (Atom 0) (Atom 1))
  (Either (Both (Atom 0) (Atom 2)) (Both (Atom 1) (Atom 2)))

theorem triangle_complete : Complete Triangle := by
  intro c
  by_cases h : c 0 = c 1
  · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
  by_cases g : c 0 = c 2
  · exact ⟨_, Or.inr (Or.inl ⟨g, rfl⟩)⟩
  have t : c 1 = c 2 := by
    cases he : c 0 <;> cases hf : c 1 <;> cases hg : c 2 <;> simp_all
  exact ⟨_, Or.inr (Or.inr ⟨t, rfl⟩)⟩

private theorem doubleton_cover {i j : ℕ} (h : i < j) (g : j < 3) :
    Cover (Below 3) (Both (Atom i) (Atom j)) 2 1 := by
  refine ⟨{{i, j}}, by simp, ?_, ?_⟩
  · simp [Below, h.ne, h.trans g, g]
  · simp [Both, Atom]

theorem triangle_cover : Cover (Below 3) Triangle 2 3 :=
  (doubleton_cover (show 0 < 1 by decide) (by decide)).alt <|
    (doubleton_cover (show 0 < 2 by decide) (by decide)).alt <|
      doubleton_cover (show 1 < 2 by decide) (by decide)

/-- Allowed weights on four pairs are 1, 2 and 4. -/
def S₄ : Tag := HMT Triangle 3 4 (fun _ r => r ≠ 0 ∧ r ≠ 3)

theorem s4_complete : Complete S₄ := by
  apply hmt_complete triangle_complete
  · intro b r
    omega
  · intro b r s he
    omega

theorem s4_cover : Cover (Below 11) S₄ 4 23 := by
  have t : Cover (Below 11) (Transversals 3 4 (fun r => r ≠ 0 ∧ r ≠ 3)) 4 11 :=
    transversals_cover 3 _ (by decide +kernel)
  exact (extensions_cover triangle_cover).alt t

end Erdos629

/-! ## Passage to a finite three-chromatic hypergraph -/

/- These definitions agree with the corresponding definitions in
FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean. -/
namespace Finset

variable {V : Type*}

def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

def HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

def HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

end Finset

namespace Hypergraph

noncomputable def minChromaticEdges (r k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
    (_ : H.HasHypergraphChromaticNumber k), (H.card : ℕ∞)

end Hypergraph

namespace Erdos629
open Finset

/-- An inclusion-minimal non-two-colorable uniform family is three-colorable.
Delete an edge, color, then give one point of that edge a new color. -/
private theorem minimal_three {N k : ℕ} (h : 2 ≤ k) (F : Finset (Finset (Fin N)))
    (hu : F.IsUniform k) (hb : ¬ F.HypergraphColorable 2) :
    ∃ H ⊆ F, H.HasHypergraphChromaticNumber 3 := by
  classical
  let B := F.powerset.filter fun S => ¬ S.HypergraphColorable 2
  have hf : F ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hb⟩
  obtain ⟨H, hH, hmin⟩ := exists_min_image B card ⟨F, hf⟩
  have sub := mem_powerset.mp (mem_filter.mp hH).1
  have bad := (mem_filter.mp hH).2
  refine ⟨H, sub, ?_, ?_⟩
  · have ne : H.Nonempty := by
      by_contra hn
      have empty := not_nonempty_iff_eq_empty.mp hn
      exact bad ⟨fun _ => 0, by simp [empty, IsProperHypergraphColoring]⟩
    obtain ⟨e, he⟩ := ne
    have hc : (H.erase e).HypergraphColorable 2 := by
      by_contra hn
      have hm : H.erase e ∈ B := mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), hn⟩
      exact (card_erase_lt_of_mem he).not_ge (hmin _ hm)
    obtain ⟨c, hc⟩ := hc
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < e.card by rw [hu _ (sub he)]; omega)
    let d := fun x => if x = v then (2 : Fin 3) else (c x).castSucc
    refine ⟨d, ?_⟩
    intro a ha
    by_cases hmem : v ∈ a
    · obtain ⟨x, hx, hxv⟩ := exists_mem_ne (show 1 < a.card by rw [hu _ (sub ha)]; omega) v
      refine ⟨x, hx, v, hmem, ?_⟩
      simp only [d, hxv, ite_false, ite_true]
      intro heq
      have := congrArg Fin.val heq
      change (c x).val = 2 at this
      omega
    · have hne : a ≠ e := by
        intro heq
        exact hmem (heq.symm ▸ hv)
      obtain ⟨x, hx, y, hy, hd⟩ := hc a (mem_erase.mpr ⟨hne, ha⟩)
      have hxv : x ≠ v := fun eq => hmem (eq ▸ hx)
      have hyv : y ≠ v := fun eq => hmem (eq ▸ hy)
      refine ⟨x, hx, y, hy, ?_⟩
      simp only [d, hxv, hyv, ite_false]
      exact fun heq => hd (Fin.ext (congrArg (@Fin.val 3) heq))
  · rintro j hj ⟨c, hc⟩
    apply bad
    refine ⟨fun x => Fin.castLE (show j ≤ 2 by omega) (c x), ?_⟩
    intro a ha
    obtain ⟨x, hx, y, hy, hd⟩ := hc a ha
    exact ⟨x, hx, y, hy, fun eq => hd (Fin.ext (congrArg (@Fin.val 2) eq))⟩

/-- Pass to a finite palette and then to a minimal witness. -/
theorem Obstruction.hypergraph {k m : ℕ} (ho : Obstruction k m) (h : 2 ≤ k) :
    Hypergraph.minChromaticEdges k 3 ≤ (m : ℕ∞) := by
  obtain ⟨F, hs, hu, hc⟩ := ho
  obtain ⟨N, hN⟩ := exists_nat_subset_range (F.biUnion id)
  let f : ℕ → Fin (N+1) := fun x => if hx : x < N+1 then ⟨x, hx⟩ else 0
  have fv (a) (ha : a ∈ F) (x) (hx : x ∈ a) : (f x).val = x := by
    have lt : x < N := mem_range.mp (hN (mem_biUnion.mpr ⟨a, ha, hx⟩))
    simp [f, lt.le]
  let G := F.image (Finset.image f)
  have ug : G.IsUniform k := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    have inj : Set.InjOn f e := by
      intro x hx y hy eq
      exact (fv e he x hx).symm.trans ((congrArg Fin.val eq).trans (fv e he y hy))
    exact (card_image_of_injOn inj).trans (hu e he)
  have bg : ¬ G.HypergraphColorable 2 := by
    rintro ⟨c, hc'⟩
    obtain ⟨b, e, he, hm⟩ := hc (fun x => finTwoEquiv (c (f x)))
    obtain ⟨x, hx, y, hy, hd⟩ := hc' (e.image f) (mem_image_of_mem _ he)
    obtain ⟨u, hu', rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv', rfl⟩ := mem_image.mp hy
    exact hd (finTwoEquiv.injective ((hm u hu').trans (hm v hv').symm))
  obtain ⟨H, hH, hh⟩ := minimal_three h G ug bg
  have uh : H.IsUniform k := fun a ha => ug a (hH ha)
  have hcard : H.card ≤ m := (card_le_card hH).trans (card_image_le.trans hs)
  unfold Hypergraph.minChromaticEdges
  refine iInf_le_of_le (N+1) (iInf_le_of_le H (iInf_le_of_le uh (iInf_le_of_le hh ?_)))
  exact_mod_cast hcard

end Erdos629

namespace Erdos629

/-! ## A different placement at rank 13 -/

/-- Independent assignments at all seven points. -/
def Seven (A B C D E F G : Tag) : Tag :=
  Fano fun i => OnRow i (match i with
    | 0 => A
    | 1 => B
    | 2 => C
    | 3 => D
    | 4 => E
    | 5 => F
    | _ => G)

theorem seven_complete {A B C D E F G : Tag} (ha : Complete A) (hb : Complete B)
    (hc : Complete C) (hd : Complete D) (he : Complete E) (hf : Complete F)
    (hg : Complete G) : Complete (Seven A B C D E F G) := by
  apply fano_complete
  intro i c
  unfold OnRow
  split
  · exact ha _
  · exact hb _
  · exact hc _
  · exact hd _
  · exact he _
  · exact hf _
  · exact hg _

theorem seven_cover {A B C D E F G : Tag} {k a b c d e f g : ℕ}
    (abc : Cover Anywhere (Triple 0 1 2 A B C) k a)
    (ade : Cover Anywhere (Triple 0 3 4 A D E) k b)
    (afg : Cover Anywhere (Triple 0 5 6 A F G) k c)
    (bdf : Cover Anywhere (Triple 1 3 5 B D F) k d)
    (beg : Cover Anywhere (Triple 1 4 6 B E G) k e)
    (cdg : Cover Anywhere (Triple 2 3 6 C D G) k f)
    (cef : Cover Anywhere (Triple 2 4 5 C E F) k g) :
    Cover Anywhere (Seven A B C D E F G) k (a+(b+(c+(d+(e+(f+g)))))) :=
  abc.alt <| ade.alt <| afg.alt <| bdf.alt <| beg.alt <| cdg.alt cef

/-- One plane at 0 and six rank-five families elsewhere.
The three lines through 0 are already of rank 13. -/
theorem obstruction13 : Obstruction 13 165657 := by
  have line (x y z : ℕ) (i : x ≠ y) (j : x ≠ z) (l : y ≠ z) :
      Cover Anywhere (Triple x y z H₅ H₅ H₅) 13 27759 :=
    heavy_two (a := 3) e5_cover t5_cover e5_three t5_three i j l
  have h := seven_cover
    (plane_cover.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (plane_cover.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (plane_cover.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (line 1 3 5 (by decide) (by decide) (by decide))
    (line 1 4 6 (by decide) (by decide) (by decide))
    (line 2 3 6 (by decide) (by decide) (by decide))
    (line 2 4 5 (by decide) (by decide) (by decide))
  exact h.obstruction (seven_complete plane_complete h5_complete h5_complete
    h5_complete h5_complete h5_complete h5_complete)

end Erdos629

namespace Erdos629

theorem m11 : Hypergraph.minChromaticEdges 11 3 ≤ 21877 :=
  obstruction11.hypergraph (by decide)

theorem m13 : Hypergraph.minChromaticEdges 13 3 ≤ 165657 :=
  obstruction13.hypergraph (by decide)

theorem m17 : Hypergraph.minChromaticEdges 17 3 ≤ 8215163 :=
  obstruction17.hypergraph (by decide)

end Erdos629

namespace Erdos629

/-! ## Off-diagonal pairs of Fano lines -/

theorem Cover.two {P Q : Tag} {s t : Palette} {k m l n i j : ℕ}
    (h : Cover s P k m) (g : Cover t Q l n) (hij : i ≠ j) :
    Cover Anywhere (Both (OnRow i P) (OnRow j Q)) (k+l) (m*n) :=
  ((h.row i).mul (g.row j) (fun _ hx hy => hij (hx.symm.trans hy))).weaken (fun _ _ => trivial)

theorem Cover.indexed {N k m : ℕ} {P : Fin N → Tag} {s : Palette}
    (h : ∀ i, Cover s (P i) k m) :
    Cover s (fun c b => ∃ i, P i c b) k (N*m) := by
  unfold Cover at h
  choose F hf hu hc using h
  refine ⟨Finset.univ.biUnion F, ?_, ?_, ?_⟩
  · simpa using Finset.card_biUnion_le_card_mul Finset.univ F m (fun i _ => hf i)
  · intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    exact hu i a hi
  · rintro c b ⟨i, hi⟩
    obtain ⟨a, ha, hm⟩ := hc i c b hi
    exact ⟨a, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩, hm⟩

/-- A rank-six witness can use the full family of size f or split into
a short rank-four case of size s and a residual rank-six case of size d. -/
def Split6 (P : Tag) (f s d : ℕ) : Prop :=
  Cover Anywhere P 6 f ∧ ∃ U V : Tag, Cover Anywhere U 4 s ∧ Cover Anywhere V 6 d ∧
    ∀ c b, P c b → Either U V c b

namespace Split6
variable {P Q : Tag} {f s d g t r : ℕ}

theorem alt (p : Split6 P f s d) (q : Split6 Q g t r) :
    Split6 (Either P Q) (f+g) (s+t) (d+r) := by
  obtain ⟨hf, U, V, hu, hv, h⟩ := p
  obtain ⟨hg, X, Y, hx, hy, k⟩ := q
  refine ⟨hf.alt hg, Either U X, Either V Y, hu.alt hx, hv.alt hy, ?_⟩
  intro c b hp
  rcases hp with pp|pq
  · exact (h c b pp).imp Or.inl Or.inl
  · exact (k c b pq).imp Or.inr Or.inr

theorem restrict (p : Split6 P f s d) (h : ∀ c b, Q c b → P c b) : Split6 Q f s d := by
  obtain ⟨hf, U, V, hu, hv, hp⟩ := p
  exact ⟨hf.restrict h, U, V, hu, hv, fun c b hq => hp c b (h c b hq)⟩

end Split6

/-- Label the lines in the order used by Fano. -/
def points (i : Fin 7) : Finset ℕ :=
  match i.val with
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {0, 5, 6}
  | 3 => {1, 3, 5}
  | 4 => {1, 4, 6}
  | 5 => {2, 3, 6}
  | _ => {2, 4, 5}

def center (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 3
  | 1 => 5
  | 2 => 2
  | 3 => 6
  | 4 => 0
  | 5 => 4
  | _ => 1

private theorem incidence : ∀ i j : Fin 7,
    center i ∈ points j ∨ center j ∈ points i ∨ i = j := by decide +kernel

def OnLine (i : Fin 7) : Tag := fun c b => ∀ x ∈ points i, c x = b

private theorem plane_index {c : ℕ → Bool} {b : Bool} (h : Plane c b) :
    ∃ i, OnLine i c b := by
  rcases h with h|h|h|h|h|h|h
  · exact ⟨0, by simpa [OnLine, points, Line, Atom, Both] using h⟩
  · exact ⟨1, by simpa [OnLine, points, Line, Atom, Both] using h⟩
  · exact ⟨2, by simpa [OnLine, points, Line, Atom, Both] using h⟩
  · exact ⟨3, by simpa [OnLine, points, Line, Atom, Both] using h⟩
  · exact ⟨4, by simpa [OnLine, points, Line, Atom, Both] using h⟩
  · exact ⟨5, by simpa [OnLine, points, Line, Atom, Both] using h⟩
  · exact ⟨6, by simpa [OnLine, points, Line, Atom, Both] using h⟩

private theorem onLine_cover (i : Fin 7) : Cover Anywhere (OnLine i) 3 1 := by
  have hc : ∀ j, (points j).card = 3 := by decide +kernel
  refine ⟨{points i}, by simp, ?_, ?_⟩
  · simp [Anywhere, hc]
  · simp [OnLine]

private theorem anywhere_atom (i : ℕ) : Cover Anywhere (Atom i) 1 1 :=
  (atom_cover (Nat.lt_succ_self i)).weaken (fun _ _ => trivial)

def TwoPlanes (i j : ℕ) : Tag := Both (OnRow i Plane) (OnRow j Plane)

/-- Two Fano witnesses either have identical line labels or yield
one of fourteen rank-four certificates, by the incidence check. -/
theorem twoPlanes_split {i j : ℕ} (hij : i ≠ j) : Split6 (TwoPlanes i j) 49 14 7 := by
  let L : Fin 7 → Tag := fun s => Both (OnRow i (OnLine s)) (OnRow j (Atom (center s)))
  let R : Fin 7 → Tag := fun s => Both (OnRow i (Atom (center s))) (OnRow j (OnLine s))
  let D : Fin 7 → Tag := fun s => Both (OnRow i (OnLine s)) (OnRow j (OnLine s))
  have hl := Cover.indexed (P := L) fun s => (onLine_cover s).two (anywhere_atom (center s)) hij
  have hr := Cover.indexed (P := R) fun s => (anywhere_atom (center s)).two (onLine_cover s) hij
  have hd := Cover.indexed (P := D) fun s => (onLine_cover s).two (onLine_cover s) hij
  refine ⟨plane_cover.two plane_cover hij, _, _, hl.alt hr, hd, ?_⟩
  rintro c b ⟨hi, hj⟩
  obtain ⟨u, hu⟩ := plane_index hi
  obtain ⟨v, hv⟩ := plane_index hj
  rcases incidence u v with a|a|a
  · exact Or.inl (Or.inl ⟨u, hu, hv _ a⟩)
  · exact Or.inl (Or.inr ⟨v, hu _ a, hv⟩)
  · subst v
    exact Or.inr ⟨u, hu, hv⟩

/-- A triangle of three Fano planes. -/
def G₆ := Either (TwoPlanes 0 1) (Either (TwoPlanes 0 2) (TwoPlanes 1 2))

theorem g6_split : Split6 G₆ 147 42 21 :=
  (twoPlanes_split (show 0 ≠ 1 by decide)).alt <|
    (twoPlanes_split (show 0 ≠ 2 by decide)).alt <|
      twoPlanes_split (show 1 ≠ 2 by decide)

theorem g6_complete : Complete G₆ := by
  intro c
  choose v hv using (fun i => plane_complete (fun x => c (Nat.pair i x)))
  obtain ⟨b, hb⟩ := triangle_complete v
  have pair (i j : ℕ) (h : Both (Atom i) (Atom j) v b) : TwoPlanes i j c b :=
    ⟨h.1 ▸ hv i, h.2 ▸ hv j⟩
  exact ⟨b, hb.imp (pair 0 1) (fun h => h.imp (pair 0 2) (pair 1 2))⟩

/-- Two disjoint pairs versus four transversals, with a plane at
each of the four positions. -/
def D₆ : Tag := fun c b =>
  if b then Either (TwoPlanes 0 2) (Either (TwoPlanes 0 3)
    (Either (TwoPlanes 1 2) (TwoPlanes 1 3))) c b
  else Either (TwoPlanes 0 1) (TwoPlanes 2 3) c b

theorem d6_complete : Complete D₆ := by
  have pattern : ∀ a b c d : Bool,
      ((a=false ∧ b=false) ∨ (c=false ∧ d=false)) ∨
      ((a=true ∧ c=true) ∨ (a=true ∧ d=true) ∨ (b=true ∧ c=true) ∨ (b=true ∧ d=true)) :=
    by decide +kernel
  intro c
  choose v hv using (fun i => plane_complete (fun x => c (Nat.pair i x)))
  have pair (i j : ℕ) {b : Bool} (h : v i = b ∧ v j = b) : TwoPlanes i j c b :=
    ⟨h.1 ▸ hv i, h.2 ▸ hv j⟩
  rcases pattern (v 0) (v 1) (v 2) (v 3) with h|h
  · exact ⟨false, h.imp (pair 0 1) (pair 2 3)⟩
  · exact ⟨true, h.imp (pair 0 2) (fun t => t.imp (pair 0 3)
      (fun p => p.imp (pair 1 2) (pair 1 3)))⟩

theorem d6_false : Split6 (AtColor false D₆) 98 28 14 := by
  apply ((twoPlanes_split (show 0 ≠ 1 by decide)).alt
    (twoPlanes_split (show 2 ≠ 3 by decide))).restrict
  rintro c b ⟨rfl, h⟩
  exact h

theorem d6_true : Split6 (AtColor true D₆) 196 56 28 := by
  apply ((twoPlanes_split (show 0 ≠ 2 by decide)).alt <|
    (twoPlanes_split (show 0 ≠ 3 by decide)).alt <|
    (twoPlanes_split (show 1 ≠ 2 by decide)).alt <|
      twoPlanes_split (show 1 ≠ 3 by decide)).restrict
  rintro c b ⟨rfl, h⟩
  exact h

end Erdos629

namespace Erdos629

/-! ## The symmetric construction at 14 -/

/-- On 012 and 034, shorten a rank-five extension if possible.
If both rank-five witnesses are transversals, use a short certificate
from G₆, falling back to shortening a transversal in the diagonal case. -/
private theorem short14 {x y z : ℕ} (i : x ≠ y) (j : x ≠ z) (l : y ≠ z) :
    Cover Anywhere (Triple x y z G₆ H₅ H₅) 14 82383 := by
  obtain ⟨hg, U, V, hu, hv, hs⟩ := g6_split
  have geh := hg.triple e5_three h5_cover i j l
  have gte := hg.triple t5_cover e5_three i j l
  have utt := hu.triple t5_cover t5_cover i j l
  have vtt := hv.triple t5_three t5_cover i j l
  apply (geh.alt (gte.alt (utt.alt vtt))).restrict
  rintro c b ⟨ha, hb, hc⟩
  rcases hb with e|t
  · exact Or.inl ⟨ha, e, hc⟩
  · rcases hc with e'|t'
    · exact Or.inr (Or.inl ⟨ha, t, e'⟩)
    · rcases hs _ b ha with u|v
      · exact Or.inr (Or.inr (Or.inl ⟨u, t, t'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v, t, t'⟩))

theorem obstruction14 : Obstruction 14 481821 := by
  have h := seven_cover
    (short14 (by decide) (by decide) (by decide))
    (short14 (by decide) (by decide) (by decide))
    (g6_split.1.triple s4_cover s4_cover (by decide) (by decide) (by decide))
    (h5_cover.triple h5_cover s4_cover (by decide) (by decide) (by decide))
    (h5_cover.triple h5_cover s4_cover (by decide) (by decide) (by decide))
    (h5_cover.triple h5_cover s4_cover (by decide) (by decide) (by decide))
    (h5_cover.triple h5_cover s4_cover (by decide) (by decide) (by decide))
  exact h.obstruction (seven_complete g6_complete h5_complete h5_complete
    h5_complete h5_complete s4_complete s4_complete)

theorem m14 : Hypergraph.minChromaticEdges 14 3 ≤ 481821 :=
  obstruction14.hypergraph (by decide)

end Erdos629

namespace Erdos629

/-! ## The symmetric construction at 16 -/

/-- On the exceptional line at rank 16, an extension at point 0
is shortened to its core. In the remaining case use a short
certificate at 1, then at 2, falling back to a four-pair projection
of the transversal at 0 only when both other labels agree. -/
theorem short16 {P Q R : Tag} {g m t f s d h u w : ℕ} {A : ℕ → Prop}
    (hp : Cover (Below g) P 4 m)
    (ht : Cover (Below (g+2*6)) (Transversals g 6 A) 6 t)
    (hq : Split6 Q f s d) (hr : Split6 R h u w) :
    Cover Anywhere (Triple 0 1 2 (Either (Both P (Pairs g 6)) (Transversals g 6 A)) Q R)
      16 (m*(f*h) + (t*(s*h) + (t*(d*u) + 16*(d*w)))) := by
  have i : (0 : ℕ) ≠ 1 := by decide
  have j : (0 : ℕ) ≠ 2 := by decide
  have l : (1 : ℕ) ≠ 2 := by decide
  obtain ⟨q, U, V, hu, hv, hs⟩ := hq
  obtain ⟨r, X, Y, hx, hy, hz⟩ := hr
  have eqr := hp.triple q r i j l
  have tur := ht.triple hu r i j l
  have tvx := ht.triple hv hx i j l
  have tvy := (transversals_short g A (show 4 ≤ 6 by decide)).triple hv hy i j l
  apply (eqr.alt (tur.alt (tvx.alt tvy))).restrict
  rintro c b ⟨a, a1, a2⟩
  rcases a with he|tr
  · exact Or.inl ⟨he.1, a1, a2⟩
  · rcases hs _ b a1 with u'|v'
    · exact Or.inr (Or.inl ⟨tr, u', a2⟩)
    · rcases hz _ b a2 with x'|y'
      · exact Or.inr (Or.inr (Or.inl ⟨tr, v', x'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨tr, v', y'⟩))

theorem build16 {P Q R : Tag} {g m t f s d h u w : ℕ} {A : ℕ → Prop}
    (hp : Cover (Below g) P 4 m)
    (ht : Cover (Below (g+2*6)) (Transversals g 6 A) 6 t)
    (hq : Split6 Q f s d) (hr : Split6 R h u w) :
    Cover Anywhere (Seven (Either (Both P (Pairs g 6)) (Transversals g 6 A)) Q R H₅ H₅ H₅ H₅)
      16 ((m*(f*h) + (t*(s*h) + (t*(d*u) + 16*(d*w)))) +
        ((m*6+t)*(51*51) + ((m*6+t)*(51*51) + (f*(51*51) + (f*(51*51) +
          (h*(51*51) + h*(51*51))))))) := by
  have h0 := (extensions_cover hp).alt ht
  exact seven_cover
    (short16 hp ht hq hr)
    (h0.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (h0.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (hq.1.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (hq.1.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (hr.1.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (hr.1.triple h5_cover h5_cover (by decide) (by decide) (by decide))

end Erdos629

namespace Erdos629

/-- Symmetric HMT gadget with six pairs, excluding weights 1, 4, 6. -/
def S₆ : Tag := HMT S₄ 11 6 (fun _ r => r ≠ 1 ∧ r ≠ 4 ∧ r ≠ 6)

theorem s6_complete : Complete S₆ := by
  apply hmt_complete s4_complete
  · intro b r
    omega
  · intro b r s he
    omega

theorem s6_trans :
    Cover (Below 23) (Transversals 11 6 (fun r => r ≠ 1 ∧ r ≠ 4 ∧ r ≠ 6)) 6 42 :=
  transversals_cover 11 _ (by decide +kernel)

theorem obstruction16 : Obstruction 16 3266163 :=
  (build16 s4_cover s6_trans g6_split g6_split).obstruction
    (seven_complete s6_complete g6_complete g6_complete
      h5_complete h5_complete h5_complete h5_complete)

theorem m16 : Hypergraph.minChromaticEdges 16 3 ≤ 3266163 :=
  obstruction16.hypergraph (by decide)

/-! ## The asymmetric construction at 16 -/

/-- The asymmetric construction reverses the roles of the two rank-six
designs. There is one product of planes, and two copies of HMT. -/
private theorem short16_directed {P Q : Tag} {g m t f s d : ℕ} {A : ℕ → Prop}
    (hp : Split6 P f s d) (hq : Cover (Below g) Q 4 m)
    (ht : Cover (Below (g+2*6)) (Transversals g 6 A) 6 t) :
    Cover Anywhere (Triple 0 1 2 P
      (Either (Both Q (Pairs g 6)) (Transversals g 6 A))
      (Either (Both Q (Pairs g 6)) (Transversals g 6 A)))
      16 (f*(m*(m*6+t)) + (f*(t*m) + (s*(t*t) + d*(16*t)))) := by
  have i : (0 : ℕ) ≠ 1 := by decide
  have j : (0 : ℕ) ≠ 2 := by decide
  have l : (1 : ℕ) ≠ 2 := by decide
  obtain ⟨p, U, V, hu, hv, hs⟩ := hp
  have peh := p.triple hq ((extensions_cover hq).alt ht) i j l
  have pte := p.triple ht hq i j l
  have utt := hu.triple ht ht i j l
  have vtt := hv.triple (transversals_short g A (show 4 ≤ 6 by decide)) ht i j l
  apply (peh.alt (pte.alt (utt.alt vtt))).restrict
  rintro c b ⟨a, a1, a2⟩
  rcases a1 with e|t
  · exact Or.inl ⟨a, e.1, a2⟩
  · rcases a2 with e'|t'
    · exact Or.inr (Or.inl ⟨a, t, e'.1⟩)
    · rcases hs _ b a with u|v
      · exact Or.inr (Or.inr (Or.inl ⟨u, t, t'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v, t, t'⟩))

private theorem build16_directed {P Q : Tag} {g m t f s d : ℕ} {A : ℕ → Prop}
    (hp : Split6 P f s d) (hq : Cover (Below g) Q 4 m)
    (ht : Cover (Below (g+2*6)) (Transversals g 6 A) 6 t) :
    Cover Anywhere (Seven P
      (Either (Both Q (Pairs g 6)) (Transversals g 6 A))
      (Either (Both Q (Pairs g 6)) (Transversals g 6 A)) H₅ H₅ H₅ H₅)
      16 ((f*(m*(m*6+t)) + (f*(t*m) + (s*(t*t) + d*(16*t)))) +
        (f*(51*51) + (f*(51*51) + ((m*6+t)*(51*51) + ((m*6+t)*(51*51) +
          ((m*6+t)*(51*51) + (m*6+t)*(51*51))))))) := by
  have h := (extensions_cover hq).alt ht
  exact seven_cover
    (short16_directed hp hq ht)
    (hp.1.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (hp.1.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (h.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (h.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (h.triple h5_cover h5_cover (by decide) (by decide) (by decide))
    (h.triple h5_cover h5_cover (by decide) (by decide) (by decide))

def J₆ : Tag := HMT (Mirror J) 12 6 (fun b r => r % 2 = if b then 0 else 1)

theorem j6_complete : Complete J₆ := by
  apply hmt_complete (mirror_complete j_complete)
  · intro b r
    cases b <;> simp <;> omega
  · intro b r s he
    cases b <;> simp <;> omega

def Directed16 := Seven D₆ J₆ J₆ H₅ H₅ H₅ H₅

theorem n16 : n 16 ≤ 5790700 := by
  have f : Cover Anywhere (AtColor false Directed16) 16 2865956 := by
    apply (build16_directed d6_false j_true.mirror (transversals_parity 12 6 1)).restrict
    rintro c b ⟨rfl, h⟩
    simpa [Directed16, Seven, Fano, Line, OnRow, Either, Both, AtColor, J₆, HMT] using h
  have t : Cover Anywhere (AtColor true Directed16) 16 2924744 := by
    apply (build16_directed d6_true j_false.mirror (transversals_parity 12 6 0)).restrict
    rintro c b ⟨rfl, h⟩
    simpa [Directed16, Seven, Fano, Line, OnRow, Either, Both, AtColor, J₆, HMT] using h
  exact asymmetric_bound (seven_complete d6_complete j6_complete j6_complete
    h5_complete h5_complete h5_complete h5_complete) f t

end Erdos629

/-! ## Axiom checks -/

#print axioms Erdos629.n11
#print axioms Erdos629.n13
#print axioms Erdos629.n16
#print axioms Erdos629.n17
#print axioms Erdos629.m11
#print axioms Erdos629.m13
#print axioms Erdos629.m14
#print axioms Erdos629.m16
#print axioms Erdos629.m17
