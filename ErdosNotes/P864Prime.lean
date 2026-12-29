import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Ring

/-!
# Ruzsa's modular Sidon sets

This file formalizes Theorem 4.4 of I. Z. Ruzsa,
*Solving a linear equation in a set of integers I*, Acta Arithmetica 65
(1993), 259–282, pp. 267–268.
https://matwbn.icm.edu.pl/ksiazki/aa/aa65/aa6537.pdf#page=9

We take representatives in the natural number interval [0, p(p−1)).
Pair sums are unique up to permutation, including pairs with equal entries.
Translating the field coordinate partitions the interval into p such sets.
-/

set_option autoImplicit false

namespace Erdos864.Folding

private theorem pair_of_sum_prod {K : Type*} [Field K] {x y u v : K}
    (hs : x + y = u + v) (hp : x * y = u * v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have h : (x - u) * (x - v) = 0 := by
    calc
      _ = x * x - (u + v) * x + u * v := by ring
      _ = 0 := by rw [← hs, ← hp]; ring
  rcases mul_eq_zero.mp h with h | h
  · have e := sub_eq_zero.mp h
    rw [e] at hs
    exact Or.inl ⟨e, add_left_cancel hs⟩
  · have e := sub_eq_zero.mp h
    rw [e, add_comm u v] at hs
    exact Or.inr ⟨e, add_left_cancel hs⟩

/-- Ruzsa's construction, translated in the first CRT coordinate.
The resulting p Sidon sets are disjoint because each base point has
a different second coordinate. -/
theorem ruzsa_family {p : ℕ} (hp : p.Prime) :
    ∃ A : ℕ → Finset ℕ,
      (∀ t < p, A t ⊆ Finset.range (p * (p - 1)) ∧ (A t).card = p - 1 ∧
        ∀ a b c d, a ∈ A t → b ∈ A t → c ∈ A t → d ∈ A t →
          (a + b) % (p * (p - 1)) = (c + d) % (p * (p - 1)) →
          (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      (Finset.range p : Set ℕ).PairwiseDisjoint A := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p * (p - 1)) := ⟨(Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)).ne'⟩
  obtain ⟨G, hG⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  let g : ZMod p := G
  have hg : orderOf g = p - 1 := by
    unfold g
    rw [orderOf_units, hG, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  let power : Fin (p - 1) → ZMod p := fun i => g ^ i.val
  have hinj : Function.Injective power := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := g) _ _ h
    · exact show i.val < orderOf g from hg.symm ▸ i.isLt
    · exact show j.val < orderOf g from hg.symm ▸ j.isLt
  have cop : p.Coprime (p - 1) :=
    (Nat.coprime_self_sub_right hp.one_lt.le).2 (Nat.coprime_one_right p)
  let e := ZMod.chineseRemainder cop
  let mark (t : ℕ) (i : Fin (p - 1)) : ℕ :=
    (e.symm ((t : ZMod p) + power i, (i.val : ZMod (p - 1)))).val
  have spec (t : ℕ) (i : Fin (p - 1)) :
      e (mark t i : ZMod (p * (p - 1))) = (↑t + power i, (i.val : ZMod (p - 1))) := by
    unfold mark
    rw [ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
  have coords {s t : ℕ} {i j : Fin (p - 1)} (h : mark s i = mark t j) :
      i = j ∧ (s : ZMod p) = (t : ZMod p) := by
    have eq := spec s i
    rw [h, spec] at eq
    have snd : (i.val : ZMod (p - 1)) = ↑j.val := congrArg Prod.snd eq.symm
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at snd
    have hij : i = j := Fin.ext snd
    subst j
    have fst : (s : ZMod p) + power i = ↑t + power i := congrArg Prod.fst eq.symm
    exact ⟨rfl, add_right_cancel fst⟩
  refine ⟨fun t => Finset.univ.image (mark t), ?_, ?_⟩
  swap
  · intro s hs t ht hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hb
    have he := (coords h.symm).2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.mp hs),
      Nat.mod_eq_of_lt (Finset.mem_range.mp ht)] at he
    exact hne he
  intro t _
  have distinct : Function.Injective (mark t) := fun _ _ h => (coords h).1
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  · rw [Finset.card_image_of_injective _ distinct, Finset.card_univ, Fintype.card_fin]
  · intro a b c d ha hb hc hd hsum
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hd
    -- First projection gives the sum of the two field elements.
    -- Second projection gives their product by additivity of exponents.
    have pair := congrArg e ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr hsum)
    simp only [Nat.cast_add, map_add, spec] at pair
    have hs : (↑t + power i) + (↑t + power j) = (↑t + power k) + (↑t + power l) :=
      congrArg Prod.fst pair
    rw [add_add_add_comm, add_add_add_comm (↑t : ZMod p) (power k)] at hs
    have he : (↑i.val + ↑j.val : ZMod (p - 1)) = ↑k.val + ↑l.val :=
      congrArg Prod.snd pair
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] at he
    have he' : (i.val + j.val) % orderOf g = (k.val + l.val) % orderOf g := by
      rw [hg, he]
    have hm : power i * power j = power k * power l := by
      unfold power
      rw [← pow_add, ← pow_add, ← pow_mod_orderOf g (i.val + j.val), he', pow_mod_orderOf]
    rcases pair_of_sum_prod (add_left_cancel hs) hm with ⟨ik, jl⟩ | ⟨il, jk⟩
    · exact Or.inl ⟨congrArg (mark t) (hinj ik), congrArg (mark t) (hinj jl)⟩
    · exact Or.inr ⟨congrArg (mark t) (hinj il), congrArg (mark t) (hinj jk)⟩

#print axioms ruzsa_family

end Erdos864.Folding
