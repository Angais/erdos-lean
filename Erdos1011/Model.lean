import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open SimpleGraph Finset

/-!
# Triangle-free extensions by two independent sets

A side vertex is specified by its neighborhood in the core. All possible
cross edges are present between the two sides. Their existence is decided
by disjointness of the labels. Repeated labels are allowed at this stage.
-/

namespace Erdos1011

variable {C L R V : Type}

/-- An independent subset of the core. -/
def Stable (F : SimpleGraph C) (A : Finset C) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y

/-- A proper coloring of the core which passes all the label tests.
For each color, the cut consists of a subfamily of the left labels.
A right label may use the color precisely when it meets each set in that
subfamily and the color is absent on its own elements. -/
def Passes (k : ℕ) (F : SimpleGraph C) (X Y : Finset (Finset C)) : Prop :=
  ∃ (f : C → Fin k) (U : Fin k → Finset (Finset C)),
    (∀ x y, F.Adj x y → f x ≠ f y) ∧
    (∀ i, U i ⊆ X) ∧
    (∀ A ∈ X, ∃ i, (∀ a ∈ A, f a ≠ i) ∧ A ∈ U i) ∧
    (∀ B ∈ Y, ∃ i, (∀ b ∈ B, f b ≠ i) ∧ ∀ A ∈ U i, ¬ Disjoint A B)

/-- All distinct labels on one side, with multiplicities discarded. -/
def labels [DecidableEq C] [Fintype L] (l : L → Finset C) : Finset (Finset C) :=
  univ.image l

@[simp] theorem mem_labels [DecidableEq C] [Fintype L] {A : Finset C} {l : L → Finset C} :
    A ∈ labels l ↔ ∃ x, l x = A := by
  simp [labels]

open Sum

def link (F : SimpleGraph C) (l : L → Finset C) (r : R → Finset C) :
    C ⊕ L ⊕ R → C ⊕ L ⊕ R → Prop
  | inl a, inl b => F.Adj a b
  | inl a, inr (inl x) => a ∈ l x
  | inl a, inr (inr y) => a ∈ r y
  | inr (inl x), inl a => a ∈ l x
  | inr (inr y), inl a => a ∈ r y
  | inr (inl _), inr (inl _) => False
  | inr (inr _), inr (inr _) => False
  | inr (inl x), inr (inr y) => Disjoint (l x) (r y)
  | inr (inr y), inr (inl x) => Disjoint (l x) (r y)

def completed (F : SimpleGraph C) (l : L → Finset C) (r : R → Finset C) :
    SimpleGraph (C ⊕ L ⊕ R) where
  Adj := link F l r
  symm := by
    constructor
    rintro (a|a|a) (b|b|b) h <;> try exact h
    exact F.symm.symm _ _ h
  loopless := by
    constructor
    rintro (a|a|a) <;> simp [link]

theorem no_triangle {G : SimpleGraph V} (ht : G.CliqueFree 3)
    {x y z : V} (h : G.Adj x y) (k : G.Adj x z) : ¬ G.Adj y z := by
  classical
  intro t
  exact ht _ (is3Clique_triple_iff.mpr ⟨h,k,t⟩)

theorem completed_free {F : SimpleGraph C} {l : L → Finset C} {r : R → Finset C}
    (ht : F.CliqueFree 3) (hl : ∀ i, Stable F (l i)) (hr : ∀ j, Stable F (r j)) :
    (completed F l r).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hs
  change link F l r a b at hab
  change link F l r a c at hac
  change link F l r b c at hbc
  rcases a with a|a|a <;> rcases b with b|b|b <;> rcases c with c|c|c <;>
    simp only [link] at hab hac hbc
  all_goals first
    | exact no_triangle ht hab hac hbc
    | exact hl _ _ hac _ hbc hab
    | exact hr _ _ hac _ hbc hab
    | exact hl _ _ hab _ hbc hac
    | exact hr _ _ hab _ hbc hac
    | exact hl _ _ hab _ hac hbc
    | exact hr _ _ hab _ hac hbc
    | exact disjoint_left.mp hab hac hbc
    | exact disjoint_left.mp hab hbc hac
    | exact disjoint_left.mp hac hab hbc
    | exact disjoint_left.mp hac hbc hab
    | exact disjoint_left.mp hbc hab hac
    | exact disjoint_left.mp hbc hac hab

theorem color_threshold {G : SimpleGraph V} {k : ℕ} (hk : 0 < k) :
    (k : ℕ∞) ≤ G.chromaticNumber ↔ ¬G.Colorable (k-1) := by
  rw [le_chromaticNumber_iff_colorable]
  constructor
  · intro h hp
    have := h _ hp
    omega
  · intro hn j hj
    by_contra! h
    exact hn (hj.mono (by omega))

section Paint
variable [Fintype L] [Fintype R] [DecidableEq C] {F : SimpleGraph C}
  {l : L → Finset C} {r : R → Finset C} {k : ℕ}

theorem passes_of_coloring (h : (completed F l r).Colorable k) :
    Passes k F (labels l) (labels r) := by
  classical
  obtain ⟨f⟩ := h
  let U (i : Fin k) := (univ.filter fun x => f (inr (inl x)) = i).image l
  refine ⟨fun a => f (inl a),U,?_,?_,?_,?_⟩
  · exact fun a b hab => f.valid (show (completed F l r).Adj (inl a) (inl b) from hab)
  · intro i A hA
    obtain ⟨x, _, rfl⟩ := mem_image.mp hA
    exact mem_labels.mpr ⟨x,rfl⟩
  · intro A hA
    obtain ⟨x, rfl⟩ := mem_labels.mp hA
    refine ⟨f (inr (inl x)),?_,mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
    exact fun a ha => f.valid (show (completed F l r).Adj (inl a) (inr (inl x)) from ha)
  · intro B hB
    obtain ⟨y, rfl⟩ := mem_labels.mp hB
    refine ⟨f (inr (inr y)),?_,?_⟩
    · exact fun a ha => f.valid (show (completed F l r).Adj (inl a) (inr (inr y)) from ha)
    · intro A hA hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
      exact f.valid (show (completed F l r).Adj (inr (inl x)) (inr (inr y)) from hd)
        (mem_filter.mp hx).2

theorem coloring_of_passes (h : Passes k F (labels l) (labels r)) :
    (completed F l r).Colorable k := by
  classical
  obtain ⟨f,U,hf,_,hl,hr⟩ := h
  choose p hp hu using fun x => hl (l x) (mem_labels.mpr ⟨x,rfl⟩)
  choose q hq hv using fun y => hr (r y) (mem_labels.mpr ⟨y,rfl⟩)
  have hc (x : L) (y : R) (hd : Disjoint (l x) (r y)) : p x ≠ q y := by
    intro he
    exact hv y (l x) (he ▸ hu x) hd
  refine ⟨Coloring.mk (Sum.elim f (Sum.elim p q)) ?_⟩
  rintro (a|a|a) (b|b|b) h'
  · exact hf a b h'
  · exact hp b a h'
  · exact hq b a h'
  · exact (hp a b h').symm
  · exact False.elim h'
  · exact hc a b h'
  · exact (hq a b h').symm
  · exact (hc b a h').symm
  · exact False.elim h'

theorem completed_colorable_iff :
    (completed F l r).Colorable k ↔ Passes k F (labels l) (labels r) :=
  ⟨passes_of_coloring, coloring_of_passes⟩

end Paint
end Erdos1011
