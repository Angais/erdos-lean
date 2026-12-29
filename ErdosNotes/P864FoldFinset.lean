import ErdosNotes.P864Fold
import ErdosNotes.P864Finset

/-!
# Folding produces a finite admissible set

The zero-based reflected union has twice the size of its lower half.
Translating by one puts it in [1, D+1] and changes the exceptional sum to D+2.
-/

set_option autoImplicit false

namespace Erdos864.Folding

def foldSet (B : Finset ℕ) (D : ℕ) : Finset ℕ :=
  (B ∪ B.image (fun a => D - a)).image Nat.succ

theorem mem_foldSet {B : Finset ℕ} {D x : ℕ} :
    x ∈ foldSet B D ↔ ∃ a ∈ B, x = a+1 ∨ x = D-a+1 := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hy with hy | hy
    · exact ⟨y,hy,Or.inl rfl⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨a,ha,Or.inr rfl⟩
  · rintro ⟨a,ha,rfl|rfl⟩
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_union.mpr (Or.inl ha),rfl⟩
    · exact Finset.mem_image.mpr ⟨D-a,Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨a,ha,rfl⟩)),rfl⟩

/-- Reflection at a common D preserves disjointness of lower halves. -/
theorem foldSet_disjoint {B C : Finset ℕ} {D : ℕ} (hB : ∀ a ∈ B, 2*a < D)
    (hC : ∀ a ∈ C, 2*a < D) (h : Disjoint B C) :
    Disjoint (foldSet B D) (foldSet C D) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨a, ha, he⟩ := mem_foldSet.mp hx
  obtain ⟨b, hb, he'⟩ := mem_foldSet.mp hy
  have := hB a ha
  have := hC b hb
  have hab : a = b := by omega
  exact Finset.disjoint_left.mp h ha (hab.symm ▸ hb)

/-- There is exactly one representation of D+2 for every lower mark. -/
theorem card_exception {B : Finset ℕ} {D : ℕ} (small : ∀ a ∈ B, 2*a < D) :
    (sumRepresentations (foldSet B D) (D+2)).card = B.card := by
  let f := fun a : ℕ => (a+1, D-a+1)
  have he : sumRepresentations (foldSet B D) (D+2) = B.image f := by
    ext ⟨a,b⟩
    simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha,_⟩,hab,hs⟩
      obtain ⟨x, hx, hor⟩ := mem_foldSet.mp ha
      have := small x hx
      exact Finset.mem_image.mpr ⟨x, hx, Prod.ext (by dsimp [f]; omega) (by dsimp [f]; omega)⟩
    · intro hp
      obtain ⟨x,hx,hf⟩ := Finset.mem_image.mp hp
      have := small x hx
      simp only [f,Prod.mk.injEq] at hf
      exact ⟨⟨mem_foldSet.mpr ⟨x,hx,Or.inl hf.1.symm⟩,
              mem_foldSet.mpr ⟨x,hx,Or.inr hf.2.symm⟩⟩, by omega, by omega⟩
  rw [he]
  refine Finset.card_image_of_injOn ?_
  intro a _ b _ hab
  exact Nat.succ.inj (congrArg Prod.fst hab)

theorem foldSet_spec {B : Finset ℕ} {D : ℕ} (small : ∀ a ∈ B, 2*a < D)
    (sid : Sidon (· ∈ B)) (h : AvoidThree (· ∈ B) D) :
    foldSet B D ⊆ Finset.Icc 1 (D+1) ∧ (foldSet B D).card = 2*B.card ∧
      HasAtMostOneRepeatedSum (foldSet B D) ∧
      ∀ s, 1 < (sumRepresentations (foldSet B D) s).card → s = D+2 := by
  let L := B.image (fun a => D - a)
  let C := B ∪ L
  let A := C.image Nat.succ
  have disj : Disjoint B L := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hL
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hL
    have := small x hx
    have := small a ha
    omega
  have lengthL : L.card = B.card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb he
    have := small a ha
    have := small b hb
    change D - a = D - b at he
    omega
  have lengthC : C.card = B.card + B.card := by
    exact (Finset.card_union_of_disjoint disj).trans (congrArg (B.card + ·) lengthL)
  have lengthA : A.card = C.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ he => Nat.succ.inj he)
  have mem : ∀ a ∈ C, Fold (· ∈ B) D False a := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Or.inl ha
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ha
      have := small x hx
      exact Or.inr (Or.inl ⟨x, hx, by omega⟩)
  have unique : UniqueOff (Fold (· ∈ B) D False) D :=
    (folding_criterion (· ∈ B) D False small).mpr ⟨sid, h, False.elim⟩
  refine ⟨?_, by change A.card = 2*B.card; rw [lengthA, lengthC, Nat.two_mul], ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have : x ≤ D := by
      rcases Finset.mem_union.mp hx with hx | hx
      · have := small x hx
        omega
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        omega
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have key : ∀ s, 1 < (sumRepresentations A s).card → s = D + 2 := by
      intro s hs
      obtain ⟨⟨a,b⟩, hp, ⟨c,d⟩, hq, hdiff⟩ := Finset.one_lt_card.mp hs
      simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨ha,hb⟩, hab, hs₁⟩ := hp
      obtain ⟨⟨hc,hd⟩, hcd, hs₂⟩ := hq
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
      by_contra hne
      have he := unique a' b' c' d' (mem a' ha') (mem b' hb') (mem c' hc') (mem d' hd')
        (by omega) (by omega) (by omega) (by omega)
      exact hdiff (Prod.ext (congrArg Nat.succ he.1) (congrArg Nat.succ he.2))
    exact ⟨fun s t hs ht => (key s hs).trans (key t ht).symm, key⟩

#print axioms foldSet_disjoint
#print axioms foldSet_spec
#print axioms card_exception

end Erdos864.Folding
