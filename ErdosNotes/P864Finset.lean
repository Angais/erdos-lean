/-
The two representation predicates below are adapted from
Google DeepMind, FormalConjectures/ErdosProblems/864.lean.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Changes include notation and comments. The conversion and finite
bounds are proved here independently of the conjecture statements.
-/
import ErdosNotes.P864
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finset formulation of the finite bounds for Erdős problem 864

The list certificates in `ErdosNotes.P864` give actual finite subsets
of the integers in [1, N]. Their cardinality and the restriction on the
number of sums with at least two representations are established below.
-/

set_option autoImplicit false

namespace Erdos864

def sumRepresentations (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s

def HasAtMostOneRepeatedSum (A : Finset ℕ) : Prop :=
  ∀ s t : ℕ, 1 < (sumRepresentations A s).card → 1 < (sumRepresentations A t).card → s = t

-- For a fixed sum each admissible smaller summand identifies the whole pair.
def starts (e : ℕ) (A : List ℕ) : List ℕ :=
  A.filter fun a => decide (a ≤ e - a) && A.contains (e - a)

theorem multiplicity_eq {e : ℕ} {A : List ℕ} (hd : A.Nodup) :
    (sumRepresentations A.toFinset e).card = (starts e A).length := by
  let f := fun a : ℕ => (a, e - a)
  have he : sumRepresentations A.toFinset e = (starts e A).toFinset.image f := by
    ext ⟨a,b⟩
    simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product,
      List.mem_toFinset, Finset.mem_image, starts, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, List.contains_iff_mem]
    constructor
    · rintro ⟨⟨ha,hb⟩,hab,hs⟩
      have hh : e - a = b := by omega
      exact ⟨a, ⟨ha, by omega, hh.symm ▸ hb⟩, Prod.ext rfl hh⟩
    · rintro ⟨x, ⟨hx, hle, hy⟩, heq⟩
      simp only [f, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨⟨hx, hy⟩, hle, by omega⟩
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have nodup : (starts e A).Nodup := List.Nodup.filter _ hd
  rw [he, Finset.card_image_of_injective _ inj, List.toFinset_card_of_nodup nodup]

theorem toFinsetCertificate {N k e u : ℕ} {A : List ℕ}
    (h : check N e A = true) (hsize : A.length = k) (hcount : (starts e A).length = u) :
    A.toFinset ⊆ Finset.Icc 1 N ∧ A.toFinset.card = k ∧
      HasAtMostOneRepeatedSum A.toFinset ∧
      (∀ s, 1 < (sumRepresentations A.toFinset s).card → s = e) ∧
      (sumRepresentations A.toFinset e).card = u := by
  obtain ⟨hd,hb,hu⟩ := sound h
  refine ⟨?_, (List.toFinset_card_of_nodup hd).trans hsize, ?_⟩
  · intro a ha
    exact Finset.mem_Icc.mpr (hb _ (List.mem_toFinset.mp ha))
  · have key : ∀ s, 1 < (sumRepresentations A.toFinset s).card → s = e := by
      intro s hs
      obtain ⟨⟨a, b⟩, hp, ⟨c, d⟩, hq, hdiff⟩ := Finset.one_lt_card.mp hs
      simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product,
        List.mem_toFinset] at hp hq
      obtain ⟨⟨ha, hb'⟩, hab, hs₁⟩ := hp
      obtain ⟨⟨hc, hd'⟩, hcd, hs₂⟩ := hq
      by_contra hne
      obtain ⟨hac, hbd⟩ := hu a ha b hb' c hc d hd' hab hcd
        (hs₁.trans hs₂.symm) (fun h => hne (hs₁.symm.trans h))
      exact hdiff (Prod.ext hac hbd)
    exact ⟨fun s t hs ht => (key s hs).trans (key t ht).symm, key,
      (multiplicity_eq hd).trans hcount⟩

theorem exact_313_27 :
    marks_313_27.toFinset ⊆ Finset.Icc 1 313 ∧ marks_313_27.toFinset.card = 27 ∧
      HasAtMostOneRepeatedSum marks_313_27.toFinset ∧
      (∀ s, 1 < (sumRepresentations marks_313_27.toFinset s).card → s = 314) ∧
      (sumRepresentations marks_313_27.toFinset 314).card = 14 :=
  toFinsetCertificate checked_313_27 rfl (by decide +kernel)

theorem finset_313_27 :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 313 ∧ A.card = 27 ∧ HasAtMostOneRepeatedSum A :=
  ⟨_, exact_313_27.1, exact_313_27.2.1, exact_313_27.2.2.1⟩

#print axioms exact_313_27
#print axioms finset_313_27

theorem exact_410_30 :
    marks_410_30.toFinset ⊆ Finset.Icc 1 410 ∧ marks_410_30.toFinset.card = 30 ∧
      HasAtMostOneRepeatedSum marks_410_30.toFinset ∧
      (∀ s, 1 < (sumRepresentations marks_410_30.toFinset s).card → s = 411) ∧
      (sumRepresentations marks_410_30.toFinset 411).card = 15 :=
  toFinsetCertificate checked_410_30 rfl (by decide +kernel)

theorem finset_410_30 :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 410 ∧ A.card = 30 ∧ HasAtMostOneRepeatedSum A :=
  ⟨_, exact_410_30.1, exact_410_30.2.1, exact_410_30.2.2.1⟩

#print axioms exact_410_30
#print axioms finset_410_30

end Erdos864
