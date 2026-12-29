import ErdosNotes.P864Prime
import ErdosNotes.P864Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod

/-!
# A common rotation with small total losses at the endpoints

The nonzero ordered differences of a cyclic Sidon set are unique.
Thus two distinct translates cannot contain the same ordered pair
of distinct points. This bounds the second moment of the number of
points in a fixed window over all translations.

For a window of size uk and a Sidon set of size k in a cycle of
length k(k+1), the sum of the exceptional counts exceeding 2u is at
most four times the length of the cycle whenever 1 ≤ u ≤ k. Applying
this to each of the disjoint Ruzsa sets gives one simultaneous rotation.
-/

set_option autoImplicit false

namespace Erdos864.Folding

open Finset

def CyclicSidon (B : Finset ℕ) (m : ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
    (a + b) % m = (c + d) % m → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem sidon_subset {A B : Finset ℕ} (h : A ⊆ B) (s : Sidon (· ∈ B)) :
    Sidon (· ∈ A) :=
  fun a b c d ha hb hc hd => s a b c d (h ha) (h hb) (h hc) (h hd)

private def move (A : Finset ℕ) (m r : ℕ) : Finset ℕ :=
  A.image fun a => (a+r) % m

private theorem move_inj {A : Finset ℕ} {m r : ℕ} (hA : A ⊆ range m) :
    Set.InjOn (fun a => (a+r) % m) (↑A : Set ℕ) := by
  intro a ha b hb he
  exact (Nat.ModEq.add_right_cancel' r (show (a+r) ≡ (b+r) [MOD m] from he)).eq_of_lt_of_lt
    (mem_range.mp (hA ha)) (mem_range.mp (hA hb))

private theorem move_subset {A : Finset ℕ} {m r : ℕ} (hm : 0 < m) :
    move A m r ⊆ range m := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hm)

private theorem move_sidon {A : Finset ℕ} {m r : ℕ} (hs : CyclicSidon A m) :
    Sidon (· ∈ move A m r) := by
  intro a b c d ha hb hc hd he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
  have hxy := (Nat.mod_modEq (x+r) m).add (Nat.mod_modEq (y+r) m)
  have hzw := (Nat.mod_modEq (z+r) m).add (Nat.mod_modEq (w+r) m)
  rw [he] at hxy
  have h := hxy.symm.trans hzw
  rw [show x+r+(y+r) = (x+y)+(r+r) by omega,
      show z+r+(w+r) = (z+w)+(r+r) by omega] at h
  rcases hs x hx y hy z hz w hw (Nat.ModEq.add_right_cancel' (r+r) h) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

private theorem move_disjoint {A : ℕ → Finset ℕ} {p m r : ℕ}
    (hA : ∀ i < p, A i ⊆ range m)
    (hd : (range p : Set ℕ).PairwiseDisjoint A) :
    (range p : Set ℕ).PairwiseDisjoint (fun i => move (A i) m r) := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,h⟩ := mem_image.mp hy
  have he := move_inj (r := r) (Subset.refl (range m))
    (hA j (mem_range.mp hj) hb) (hA i (mem_range.mp hi) ha) h
  exact disjoint_left.mp (hd hi hj hij) ha (he ▸ hb)

private theorem first_count {A W : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hA : A ⊆ range m) (hW : W ⊆ range m) :
    (∑ r ∈ range m, (move A m r ∩ W).card) = A.card * W.card := by
  have fixed (a : ℕ) :
      ((range m).filter fun r => (a+r)%m ∈ W).card = W.card := by
    have hinj : Set.InjOn (fun r => (a+r)%m) (↑(range m) : Set ℕ) := by
      intro r hr s hs he
      exact (Nat.ModEq.add_left_cancel' a (show (a+r) ≡ (a+s) [MOD m] from he)).eq_of_lt_of_lt
        (mem_range.mp hr) (mem_range.mp hs)
    have hperm : (range m).image (fun r => (a+r)%m) = range m := by
      refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hinj).ge
      intro x hx
      obtain ⟨r, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hm)
    have he := congrArg (fun S : Finset ℕ => S.filter (· ∈ W)) hperm
    rw [filter_image, filter_mem_eq_inter, inter_eq_right.mpr hW] at he
    exact (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm.trans (congrArg card he)
  calc
    _ = ∑ r ∈ range m, (A.filter fun a => (a+r)%m ∈ W).card := by
      apply sum_congr rfl
      intro r _
      rw [← filter_mem_eq_inter, move, filter_image, card_image_of_injOn
        ((move_inj (r := r) hA).mono (filter_subset _ _))]
    _ = ∑ a ∈ A, ((range m).filter fun r => (a+r)%m ∈ W).card := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = _ := by simp only [fixed, sum_const, Nat.nsmul_eq_mul]

private theorem pair_disjoint {A W : Finset ℕ} {m : ℕ} (hs : CyclicSidon A m) :
    (range m : Set ℕ).PairwiseDisjoint (fun r => (move A m r ∩ W).offDiag) := by
  intro r hr s hs' hrs
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  obtain ⟨hxr,hyr,hne⟩ := mem_offDiag.mp hx
  obtain ⟨hxs,hys,_⟩ := mem_offDiag.mp hy
  obtain ⟨a,ha,hax⟩ := mem_image.mp (mem_inter.mp hxr).1
  obtain ⟨b,hb,hby⟩ := mem_image.mp (mem_inter.mp hyr).1
  obtain ⟨c,hc,hcx⟩ := mem_image.mp (mem_inter.mp hxs).1
  obtain ⟨d,hd,hdy⟩ := mem_image.mp (mem_inter.mp hys).1
  have ax : a+r ≡ c+s [MOD m] := hax.trans hcx.symm
  have dy : d+s ≡ b+r [MOD m] := hdy.trans hby.symm
  have eq := ax.add dy
  rw [show a+r+(d+s) = a+d+(r+s) by omega,
      show c+s+(b+r) = c+b+(r+s) by omega] at eq
  rcases hs a ha d hd c hc b hb (Nat.ModEq.add_right_cancel' (r+s) eq) with
    ⟨rfl,_⟩|⟨rfl,_⟩
  · exact hrs ((Nat.ModEq.add_left_cancel' _ ax).eq_of_lt_of_lt
      (mem_range.mp hr) (mem_range.mp hs'))
  · exact hne (hax.symm.trans hby)

private theorem second_count {A W : Finset ℕ} {m : ℕ} (hs : CyclicSidon A m) :
    (∑ r ∈ range m, (move A m r ∩ W).card * (move A m r ∩ W).card)
      ≤ (∑ r ∈ range m, (move A m r ∩ W).card) + W.card * W.card := by
  have hsquares (S : Finset ℕ) : S.card * S.card = S.card + S.offDiag.card := by
    rw [offDiag_card]
    have : S.card ≤ S.card * S.card := Nat.le_mul_self S.card
    omega
  simp only [hsquares (move A m _ ∩ W), sum_add_distrib]
  apply Nat.add_le_add_left
  rw [← card_biUnion (pair_disjoint hs), ← card_product]
  apply card_le_card
  intro x hx
  obtain ⟨r,_, h⟩ := mem_biUnion.mp hx
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp h
  exact mem_product.mpr ⟨(mem_inter.mp h₁).2, (mem_inter.mp h₂).2⟩

private theorem tail_point (u y : ℕ) :
    u * (if y > 2*u then y else 0) + (4*u) * y ≤ 2 * (y*y) + 2 * (u*u) := by
  split
  next hy =>
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hy)
    rw [hz]
    linarith only [Nat.zero_le (z*z), Nat.zero_le (z*u)]
  next =>
    linarith only [two_mul_le_add_sq y u]

private theorem tail_bound {A W : Finset ℕ} {m k u : ℕ}
    (hu : 0 < u) (huk : u ≤ k) (hm : m = (k+1)*k)
    (hA : A ⊆ range m) (hk : A.card = k) (hs : CyclicSidon A m)
    (hW : W ⊆ range m) (hw : W.card = u*k) :
    (∑ r ∈ range m, if (move A m r ∩ W).card > 2*u
              then (move A m r ∩ W).card else 0) ≤ 4*m := by
  have hm' : 0 < m := hm.symm ▸ Nat.mul_pos (Nat.succ_pos k) (hu.trans_le huk)
  have he := first_count hm' hA hW
  have h₂ := second_count (W := W) hs
  have hh := sum_le_sum (s := range m) (fun r _ => tail_point u (move A m r ∩ W).card)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_const, Nat.nsmul_eq_mul, card_range, he, hk, hw] at hh
  rw [he, hk, hw] at h₂
  apply Nat.le_of_mul_le_mul_left _ hu
  have hku : k+u ≤ 2*(k+1) := by omega
  have hfinal : 2*u*k*(k+u) ≤ u*(4*m) := by
    rw [hm]
    exact (Nat.mul_le_mul_left (2*u*k) hku).trans_eq (by ring)
  have hid : 2*(k*(u*k) + u*k*(u*k)) + m*(2*(u*u)) =
      2*u*k*(k+u) + 4*u*(k*(u*k)) := by rw [hm]; ring
  exact Nat.le_of_add_le_add_right
    (hh.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₂) _).trans
      (hid.le.trans (Nat.add_le_add_right hfinal _))))

/-- Number of marks within the two end windows, each of width 2t. -/
def edgeCount (A : Finset ℕ) (m t : ℕ) : ℕ :=
  (A.filter fun x => x < 2*t).card + (A.filter fun x => m-2*t ≤ x).card

private def edges (m t : ℕ) : Finset ℕ := range (2*t) ∪ Ico (m-2*t) m

private theorem edges_subset {m t : ℕ} (ht : 4*t ≤ m) : edges m t ⊆ range m := by
  intro x hx
  simp only [edges, mem_union, mem_range, mem_Ico] at hx ⊢
  omega

private theorem edges_card {m t : ℕ} (ht : 4*t ≤ m) : (edges m t).card = 4*t := by
  have hd : Disjoint (range (2*t)) (Ico (m-2*t) m) := by
    rw [disjoint_left]
    intro x hx hy
    simp only [mem_range, mem_Ico] at hx hy
    omega
  rw [edges, card_union_of_disjoint hd, card_range, Nat.card_Ico]
  omega

private theorem edges_count {A : Finset ℕ} {m t : ℕ} (ht : 4*t ≤ m)
    (hA : A ⊆ range m) : (A ∩ edges m t).card = edgeCount A m t := by
  have he : A ∩ edges m t = (A.filter fun x => x < 2*t) ∪
      (A.filter fun x => m-2*t ≤ x) := by
    ext x
    simp only [edges, mem_inter, mem_union, mem_range, mem_Ico, mem_filter]
    constructor
    · rintro ⟨hx, hx'|hx'⟩
      · exact Or.inl ⟨hx,hx'⟩
      · exact Or.inr ⟨hx,hx'.1⟩
    · rintro (⟨hx,hx'⟩|⟨hx,hx'⟩)
      · exact ⟨hx, Or.inl hx'⟩
      · exact ⟨hx, Or.inr ⟨hx',mem_range.mp (hA hx)⟩⟩
  rw [he, edgeCount]
  apply card_union_of_disjoint
  rw [disjoint_left]
  intro x hx hy
  simp only [mem_filter] at hx hy
  omega

/-- A common shift of the Ruzsa family with total endpoint mass at most 4p
in the members of the family whose endpoint count exceeds 128n. -/
theorem ruzsa_screen {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hk : 4096*n^2 ≤ p-1) :
    ∃ A : ℕ → Finset ℕ,
      (∀ i < p, A i ⊆ range (p*(p-1)) ∧ (A i).card = p-1 ∧ Sidon (· ∈ A i)) ∧
      (range p : Set ℕ).PairwiseDisjoint A ∧
      (∑ i ∈ range p, if edgeCount (A i) (p*(p-1)) (16*n*(p-1)) > 128*n
        then edgeCount (A i) (p*(p-1)) (16*n*(p-1)) else 0) ≤ 4*p := by
  let k := p-1
  let m := p*k
  let t := 16*n*k
  let u := 64*n
  have hpk : p = k+1 := (Nat.sub_add_cancel hp.pos).symm
  have hu : 0 < u := Nat.mul_pos (by decide) hn
  have hnk : u ≤ k := by
    have hn' := Nat.le_mul_self n
    rw [sq] at hk
    unfold u k
    omega
  have hm : 0 < m := Nat.mul_pos hp.pos (hu.trans_le hnk)
  have he : 4*t = u*k := by unfold u t; ring
  have ht : 4*t ≤ m := he.le.trans (Nat.mul_le_mul_right k (by omega : u ≤ p))
  obtain ⟨B,hB,hd⟩ := ruzsa_family hp
  let loss (i r : ℕ) :=
    if edgeCount (move (B i) m r) m t > 128*n then edgeCount (move (B i) m r) m t else 0
  have hc : ∀ i < p, CyclicSidon (B i) m := by
    intro i hi a ha b hb c hc d hd'
    exact (hB i hi).2.2 a b c d ha hb hc hd'
  have row (i : ℕ) (hi : i ∈ range p) :
      (∑ r ∈ range m, loss i r) ≤ 4*m := by
    have i_lt := mem_range.mp hi
    have hm' : m = (k+1)*k := congrArg (· * k) hpk
    have h := tail_bound hu hnk hm' (hB i i_lt).1 (hB i i_lt).2.1 (hc i i_lt)
      (edges_subset ht) ((edges_card ht).trans he)
    have h2u : 2*u = 128*n := by unfold u; omega
    simpa only [edges_count ht (move_subset hm), h2u, loss] using h
  have total : (∑ r ∈ range m, ∑ i ∈ range p, loss i r) ≤ ∑ _r ∈ range m, 4*p := by
    rw [sum_comm]
    refine (sum_le_sum row).trans ?_
    rw [sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, card_range, card_range]
    exact le_of_eq (by ring)
  obtain ⟨r, _, hr⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne') total
  refine ⟨fun i => move (B i) m r, ?_, move_disjoint (fun i hi => (hB i hi).1) hd, hr⟩
  intro i hi
  exact ⟨move_subset hm, (card_image_of_injOn (move_inj (r := r) (hB i hi).1)).trans
    (hB i hi).2.1, move_sidon (hc i hi)⟩

#print axioms sidon_subset
#print axioms ruzsa_screen

end Erdos864.Folding
