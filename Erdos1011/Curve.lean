import Erdos1011.Catalog

/-!
# The shape of a numerical row

Write T(v) for the balanced bipartite edge count. Once active, a row
consists of a translated T, a fixed signed correction and one T-penalty
for an unbalanced allocation. Its translation cannot exceed the number
of vertices in its core.
-/

namespace Erdos1011

open Finset SimpleGraph

def T (v : ℕ) := v^2/4

theorem T_even_add (u v : ℕ) : T (2*u+v) = u*(u+v) + T v := by
  have he : (2*u+v)^2 = 4*(u*(u+v))+v^2 := by ring
  unfold T
  omega

theorem T_add_one (v : ℕ) : T (v+1) = T v + (v+1)/2 := by
  let d := v/2
  rcases (show v = 2*d ∨ v = 2*d+1 by unfold d; omega) with h|h
  · rw [h, T_even_add,show 2*d=2*d+0 by omega]
    have := T_even_add d 0
    simp [show T 0=0 by decide,show T 1=0 by decide, mul_add] at this ⊢
    omega
  · rw [h,T_even_add,show 2*d+1+1=2*d+2 by omega,T_even_add]
    simp [show T 1=0 by decide,show T 2=1 by decide,mul_add]
    omega

theorem T_mono : Monotone T := by
  apply monotone_nat_of_le_succ
  intro v
  rw [T_add_one]
  exact Nat.le_add_right _ _

theorem peak_curve (a b t : ℕ) :
    peak a b 1 t + a*b + T (max (a-b) (b-a) - t) = T (a+b+t) := by
  by_cases ha : a ≤ b+t
  · by_cases hb : b ≤ a+t
    · have h : max (a-b) (b-a) - t = 0 := by omega
      rw [h,show T 0 = 0 by decide,add_zero,peak_one _ _ _ ha hb,
        show a+b+t = 2*b + (a+t-b) by omega,T_even_add,show b+(a+t-b)=a+t by omega]
      unfold T
      ring
    · let d := b-a-t
      have h : max (a-b) (b-a) - t = d := by unfold d; omega
      have he : b = a+t+d := by unfold d; omega
      have hp : peak a b 1 t = b*t := by
        simp [peak,Nat.sub_eq_zero_of_le (show a+t ≤ b by omega)]
      rw [h,hp,show a+b+t=2*(a+t)+d by omega,T_even_add,← he]
      ring
  · let d := a-b-t
    have h : max (a-b) (b-a) - t = d := by unfold d; omega
    have he : a = b+t+d := by unfold d; omega
    have hp : peak a b 1 t = a*t := by
      simp [peak,min_eq_left (show t ≤ (a+t-b)/2 by omega)]
    rw [h,hp,show a+b+t=2*(b+t)+d by omega,T_even_add,← he]
    ring

namespace Entry

def shift (E : Entry) := E.width - (E.a + E.b)
def bend (E : Entry) := E.width + max (E.a-E.b) (E.b-E.a)
def correction (E : Entry) : ℤ := (E.base : ℤ) - ↑(E.a * E.b)
def active (E : Entry) (r n : ℕ) := r * E.m ≤ (r-2)*n ∧ E.width ≤ n

theorem curve {E : Entry} {r n : ℕ} (h : E.active r n) (hw : E.a + E.b ≤ E.width) :
    (E.eval r n : ℤ) = ↑(T (n-E.shift)) + E.correction + 1 - ↑(T (E.bend-n)) := by
  obtain ⟨hm,hn⟩ := h
  have he := peak_curve E.a E.b (n-E.width)
  rw [show max (E.a-E.b) (E.b-E.a) - (n-E.width) = E.bend - n by unfold bend; omega,
    show E.a + E.b + (n-E.width) = n - E.shift by unfold shift; omega] at he
  rw [eval,ite_eq_left ⟨hm,hn⟩,correction]
  omega

end Entry

theorem catalog_bounds {r limit : ℕ} {E : Entry} (h : E ∈ catalog r limit) :
    E.a + E.b ≤ E.width ∧ E.shift ≤ E.m ∧ E.m ≤ limit ∧
    E.width ≤ limit + 2 * 2^limit := by
  obtain ⟨m,hm,x,hx,rfl⟩ := catalog_mem.mp h
  obtain ⟨_,_,_,_,hd,hl,hr,_⟩ := hx
  let D := Code.row x
  have hu : D.a.card+D.b.card ≤ m := by
    rw [← card_union_of_disjoint (show Disjoint D.a D.b from hd)]
    simpa using card_le_univ (D.a ∪ D.b)
  obtain ⟨h1,h2⟩ := gains_le D.left D.right D.a D.b
  have h3 : D.left.card ≤ 2^m := by simpa using card_le_univ D.left
  have h4 : D.right.card ≤ 2^m := by simpa using card_le_univ D.right
  have h5 : 2^m ≤ (2:ℕ)^limit := Nat.pow_le_pow_right (by decide) hm
  have ha : (Code.toEntry x).a = gainL D.a D.right := by
    simp only [Code.toEntry,D,Code.row,gainL,Code.indicator_eq]
  have hb : (Code.toEntry x).b = gainR D.left D.b := by
    simp only [Code.toEntry,D,Code.row,gainR,Code.indicator_eq]
  have hw : (Code.toEntry x).width = m + D.left.card + D.right.card := rfl
  change D.right.card ≤ gainL D.a D.right at hl
  change D.left.card ≤ gainR D.left D.b at hr
  rw [Entry.shift,hw,ha,hb,show (Code.toEntry x).m = m from rfl]
  omega

end Erdos1011
