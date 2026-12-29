import Erdos1011.PadSplit

/-!
# The two-order formula uses no padding choices

Generate a graph on one of two orders and a minimal transversal.
No nonempty padding label is needed. Each numerical entry has only
four independent numbers, since width is the sum of the core order
and the two side sizes.
-/

namespace Erdos1011
open Finset SimpleGraph

variable {m r n : ℕ} {E : Entry}

/-- A core and its two families. -/
abbrev Seed (m : ℕ) := Bits m × Family m × Family m

def Seed.code (X : Seed m) : Code m := (X.1,X.2.1,X.2.2,∅,∅)

def plain (r : ℕ) : Finset Entry :=
  ({height (r-2),d r} : Finset ℕ).biUnion fun m =>
    letI := Code.test (m := m) r
    ((univ : Finset (Seed m)).filter fun X => (Code.row (Seed.code X)).valid r).image
      (fun X => Code.toEntry (Seed.code X))

theorem mem_plain : E ∈ plain r ↔
    ∃ m ∈ ({height (r-2),d r} : Finset ℕ), ∃ X : Seed m,
      (Code.row (Seed.code X)).valid r ∧ Code.toEntry (Seed.code X) = E := by
  simp only [plain,mem_biUnion,mem_image,mem_filter,mem_univ,true_and]

theorem plain_sub (r : ℕ) : plain r ⊆ catalog r (d r) := by
  intro E he
  obtain ⟨m,hm,X,hx,rfl⟩ := mem_plain.mp he
  simp only [mem_insert,mem_singleton,d] at hm
  exact catalog_mem.mpr ⟨m,by unfold d; omega,Seed.code X,hx,rfl⟩

theorem plain_width (h : E ∈ plain r) : E.width = E.m + E.a + E.b := by
  obtain ⟨m,_,X,_,rfl⟩ := mem_plain.mp h
  simp [Code.toEntry,Seed.code,Code.indicator]
  omega

theorem plain_shift (h : E ∈ plain r) : E.shift = E.m := by
  have := plain_width h
  unfold Entry.shift
  omega

namespace Row

def clear (R : Row m) : Row m := ⟨R.core,R.left,R.right,∅,∅⟩

theorem clear_valid (R : Row m) (h : R.valid r) : R.clear.valid r := by
  obtain ⟨ht,hc,_,_,_,_,_,hl,hq,hp⟩ := h
  exact ⟨ht,hc,by simp [clear,Stable],by simp [clear,Stable],by simp [clear],
    (left_empty _).ge,(right_empty _).ge,hl,hq,hp⟩

theorem clear_value (R : Row m) (h : R.valid r)
    (hs : R.width - (R.P.card+R.Q.card) = m) (hm : 0 < m) (n : ℕ) :
    R.clear.value n = R.value n := by
  obtain ⟨_,_,_,_,_,hl,hq,_⟩ := h
  rw [first_size,second_size,width] at hs
  have ha : gainL R.a R.right = R.right.card := by omega
  have hb : gainR R.left R.b = R.left.card := by omega
  simp only [clear,value,width,left_empty,right_empty,ha,hb]

theorem clear_le_query (R : Row m) (h : R.valid r)
    (hm : m = height (r-2) ∨ m = d r) (ha : r*m ≤ (r-2)*n) (hw : R.width ≤ n) :
    R.clear.value n + 1 ≤ query (plain r) r n := by
  obtain ⟨x,hx⟩ := Code.onto R
  let X : Seed m := (x.1,x.2.1,x.2.2.1)
  have he : Code.row (Seed.code X) = R.clear := by rw [← hx]; rfl
  have hh : Code.toEntry (Seed.code X) ∈ plain r := mem_plain.mpr
    ⟨m,by simpa using hm,X,he.symm ▸ R.clear_valid h,rfl⟩
  have hu := Finset.le_sup (f := fun E => E.eval r n) hh
  rw [Code.eval_eq,he,ite_eq_left ⟨ha,show R.clear.width ≤ n from hw⟩] at hu
  exact hu

theorem balanced_smallest (hr : 3 ≤ r) (R : Row m) (h : R.valid r)
    (hm : m = height (r-2)) :
    R.width - (R.P.card+R.Q.card) = m := by
  obtain ⟨x,rfl⟩ := Code.onto R
  have he : Code.toEntry x ∈ catalog r (d r) :=
    catalog_mem.mpr ⟨m,by unfold d;omega,x,h,rfl⟩
  obtain ⟨_,hs,_⟩ := catalog_bounds he
  have hl := (catalog_profile (by omega) he).height_le
  have heq : (Code.toEntry x).shift = m := by
    change (Code.toEntry x).shift ≤ m at hs
    omega
  rw [first_size,second_size]
  simpa only [Entry.shift,Code.toEntry,Code.row,width,gainL,gainR,Code.indicator_eq] using heq

end Row
end Erdos1011
