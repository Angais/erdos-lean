import Erdos1011.Normal

/-!
# Minimal transversals on two copies of a power set

A cut is specified using only a coloring of the core and, for each
color, a subfamily of the entire power set. It excludes a collection of
left and right labels. The two sides of a base have to meet every such
collection. We need only inclusion-minimal hitting sets.
-/

namespace Erdos1011
open Finset SimpleGraph

variable {C : Type} [DecidableEq C] {F : SimpleGraph C} {k : ℕ}
    {X Y : Finset (Finset C)}

def LeftAllowed (f : C → Fin k) (U : Fin k → Finset (Finset C)) (A : Finset C) : Prop :=
  ∃ i, (∀ a ∈ A, f a ≠ i) ∧ A ∈ U i

def RightAllowed (f : C → Fin k) (U : Fin k → Finset (Finset C)) (B : Finset C) : Prop :=
  ∃ i, (∀ b ∈ B, f b ≠ i) ∧ ∀ A ∈ U i, ¬Disjoint A B

/-- The excluded labels for each cut are defined independently of X and Y. -/
def Hits (k : ℕ) (F : SimpleGraph C) (X Y : Finset (Finset C)) : Prop :=
  ∀ (f : C → Fin k) (U : Fin k → Finset (Finset C)),
    (∀ i j, F.Adj i j → f i ≠ f j) →
    (∃ A ∈ X, ¬LeftAllowed f U A) ∨ (∃ B ∈ Y, ¬RightAllowed f U B)

theorem hits_iff : Hits k F X Y ↔ ¬Passes k F X Y := by
  constructor
  · intro h hp
    obtain ⟨f,U,hf,_,hl,hr⟩ := hp
    rcases h f U hf with ⟨A,hA,hp⟩|⟨B,hB,hp⟩
    · exact hp (hl _ hA)
    · exact hp (hr _ hB)
  · intro h f U hf
    by_contra ht
    have hl (A) (hA : A ∈ X) : LeftAllowed f U A := by
      by_contra hh
      exact ht (.inl ⟨A,hA,hh⟩)
    have hr (B) (hB : B ∈ Y) : RightAllowed f U B := by
      by_contra hh
      exact ht (.inr ⟨B,hB,hh⟩)
    apply h
    refine ⟨f,fun i => U i ∩ X,hf,fun _ => inter_subset_right,?_,?_⟩
    · intro A hA
      obtain ⟨i,hi,hui⟩ := hl A hA
      exact ⟨i,hi,mem_inter.mpr ⟨hui,hA⟩⟩
    · intro B hB
      obtain ⟨i,hi,hui⟩ := hr B hB
      exact ⟨i,hi,fun _ hv => hui _ (mem_inter.mp hv).1⟩

/-- Every label on either side has a private obstruction. -/
def MinimalHit (k : ℕ) (F : SimpleGraph C) (X Y : Finset (Finset C)) : Prop :=
  Hits k F X Y ∧ (∀ A ∈ X, Passes k F (X.erase A) Y) ∧
    (∀ B ∈ Y, Passes k F X (Y.erase B))

theorem minimal_hit_exists (h : ¬Passes k F X Y) :
    ∃ P ⊆ X, ∃ Q ⊆ Y, MinimalHit k F P Q := by
  classical
  let R := (X.powerset ×ˢ Y.powerset).filter (fun t => ¬Passes k F t.1 t.2)
  have he {P Q : Finset (Finset C)} :
      (P,Q) ∈ R ↔ (P ⊆ X ∧ Q ⊆ Y) ∧ ¬Passes k F P Q := by
    simp [R]
  obtain ⟨⟨P,Q⟩,hm,hmin⟩ := exists_min_image R (fun t => t.1.card+t.2.card)
    ⟨(X,Y),he.mpr ⟨⟨Subset.rfl,Subset.rfl⟩,h⟩⟩
  obtain ⟨⟨hP,hQ⟩,hh⟩ := he.mp hm
  refine ⟨P,hP,Q,hQ,hits_iff.mpr hh,?_,?_⟩
  · intro A hA
    by_contra ha
    have hlt : P.card + Q.card ≤ (P.erase A).card + Q.card :=
      hmin (P.erase A,Q) (he.mpr ⟨⟨(erase_subset _ _).trans hP,hQ⟩,ha⟩)
    have := card_erase_lt_of_mem hA
    omega
  · intro B hB
    by_contra hb
    have hlt : P.card + Q.card ≤ P.card + (Q.erase B).card :=
      hmin (P,Q.erase B) (he.mpr ⟨⟨hP,(erase_subset _ _).trans hQ⟩,hb⟩)
    have := card_erase_lt_of_mem hB
    omega

end Erdos1011
