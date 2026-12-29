import ErdosNotes.P864Screen
import ErdosNotes.P864FoldFinset
import ErdosNotes.P864Pack

/-!
# Folding all p classes with a common loss bound

A simultaneous rotation of the disjoint Ruzsa classes bounds the total
number of endpoint marks in the exceptional classes. A single reflection
sum D then works after relatively few deletions in aggregate. All deleted
marks lie near the lower end, so the Sidon property bounds the number lost
from any one class.
-/

set_option autoImplicit false

namespace Erdos864.Folding

open Finset

/-- An ordered pair of marks is determined by the sum and one order bit. -/
theorem sidon_low_card {B : Finset ℕ} (sid : Sidon (· ∈ B)) (t : ℕ) :
    (B.filter fun x => x < 2*t).card ^ 2 ≤ 8*t := by
  let L := B.filter fun x => x < 2*t
  let f : ℕ × ℕ → ℕ × ℕ := fun (x,y) => (x+y, if x ≤ y then 0 else 1)
  have hinj : Set.InjOn f (↑(L ×ˢ L) : Set (ℕ × ℕ)) := by
    rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw e
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hz,hw⟩ := mem_product.mp hzw
    simp only [f, Prod.mk.injEq] at e
    rcases sid x y z w (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (mem_filter.mp hz).1 (mem_filter.mp hw).1 e.1 with h | h
    · exact Prod.ext h.1 h.2
    · have hbit := e.2
      split_ifs at hbit <;> exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hsub : (L ×ˢ L).image f ⊆ range (4*t) ×ˢ range 2 := by
    intro q hq
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    simp only [f,mem_product,mem_range]
    exact ⟨by omega, by split <;> omega⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, card_product, card_product, card_range, card_range] at hc
  change L.card ^ 2 ≤ 8*t
  rw [sq]
  omega

/-- The loss c i is the exact number of lower marks removed in class i.
All p reflected sets are pairwise disjoint and have common central sum D+2. -/
theorem prime_coverage {p n d : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (_hd : 1 ≤ d)
    (hk : 4096*n^2 ≤ p-1) (hm : 2*(16*n*(p-1)) < p*(p-1))
    (hbudget : d*(128*n)^4 ≤ 16*n*(p-1)*n) :
    ∃ (D : ℕ) (A : ℕ → Finset ℕ) (c : ℕ → ℕ),
      3*(p*(p-1))-2*(16*n*(p-1)) ≤ D ∧ D < 3*(p*(p-1))-16*n*(p-1) ∧
      (range p : Set ℕ).PairwiseDisjoint A ∧
      d * (∑ i ∈ range p, c i) ≤ (4*d+n)*p ∧ ∀ i ∈ range p,
        A i ⊆ Icc 1 (D+1) ∧ (A i).card + 2*c i = 2*(p-1) ∧
        c i ^ 2 ≤ 128*n*(p-1) ∧ HasAtMostOneRepeatedSum (A i) ∧
        2 * (sumRepresentations (A i) (D+2)).card = (A i).card ∧
        ∀ s, 1 < (sumRepresentations (A i) s).card → s = D+2 := by
  have ht : 0 < 16*n*(p-1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) hn) (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨B,hB,disj,hpenalty⟩ := ruzsa_screen hp hn hk
  have hsub : ∀ i ∈ range p, B i ⊆ range (p*(p-1)) :=
    fun i hi => (hB i (mem_range.mp hi)).1
  obtain ⟨D,X,c,hd0,hd1,hdisj,hloss,hX⟩ :=
    thin_all ht hm hsub disj (q := 4*p) (b := 128*n) hpenalty hbudget
  rw [card_range, show d*(4*p) + p*n = (4*d+n)*p by ring] at hloss
  refine ⟨D,fun i => foldSet (X i) D,c,hd0,hd1,?_,hloss,?_⟩
  · intro i hi j hj hij
    exact foldSet_disjoint (hX i hi).2.2.2.2 (hX j hj).2.2.2.2 (hdisj hi hj hij)
  · intro i hi
    obtain ⟨sub,hs,low,clear,small⟩ := hX i hi
    obtain ⟨_,hk',hSid⟩ := hB i (mem_range.mp hi)
    obtain ⟨bound,hcard,hrep,hex⟩ := foldSet_spec small (sidon_subset sub hSid) clear
    have hc : c i ^ 2 ≤ 128*n*(p-1) := by
      exact (Nat.pow_le_pow_left low 2).trans
        ((sidon_low_card hSid _).trans (by rw [show 8*(16*n*(p-1)) = 128*n*(p-1) by ring]))
    exact ⟨bound, by dsimp only; rw [hcard]; omega, hc, hrep,
      by rw [card_exception small, hcard], hex⟩

#print axioms sidon_low_card
#print axioms prime_coverage

end Erdos864.Folding
