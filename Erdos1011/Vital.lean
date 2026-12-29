import Erdos1011.Charge

/-!
# Every vertex in either minimal family is indispensable

A private obstruction for the label provides a coloring with that
single vertex removed. The arbitrary color on the removed vertex is
ignored in the statement.
-/

namespace Erdos1011.Row
open SimpleGraph Finset Sum

variable {m r k : ℕ}

theorem color_except (R : Row m) (hk : 0 < k) (v : R.Domain)
    {X Y : Family m} (h : Passes k R.core X Y)
    (hx : ∀ a : ↥R.left, (inr (inl a) : R.Domain) ≠ v → a.val ∈ X)
    (hy : ∀ b : ↥R.right, (inr (inr b) : R.Domain) ≠ v → b.val ∈ Y) :
    ∃ f : R.Domain → Fin k, ∀ a b, a ≠ v → b ≠ v → R.base.Adj a b → f a ≠ f b := by
  classical
  obtain ⟨f,U,hf,_,hl,hr⟩ := h
  have left (a : ↥R.left) : ∃ i : Fin k, (inr (inl a) : R.Domain) ≠ v →
      (∀ z ∈ a.val, f z ≠ i) ∧ a.val ∈ U i := by
    by_cases h : (inr (inl a) : R.Domain) = v
    · exact ⟨⟨0,hk⟩,fun hn => (hn h).elim⟩
    obtain ⟨i,hi⟩ := hl a.val (hx a h)
    exact ⟨i,fun _ => hi⟩
  have right (b : ↥R.right) : ∃ i : Fin k, (inr (inr b) : R.Domain) ≠ v →
      (∀ z ∈ b.val, f z ≠ i) ∧ ∀ A ∈ U i, ¬Disjoint A b.val := by
    by_cases h : (inr (inr b) : R.Domain) = v
    · exact ⟨⟨0,hk⟩,fun hn => (hn h).elim⟩
    obtain ⟨i,hi⟩ := hr b.val (hy b h)
    exact ⟨i,fun _ => hi⟩
  choose p hp using left
  choose q hq using right
  have hc (a : ↥R.left) (b : ↥R.right) (ha : (inr (inl a) : R.Domain) ≠ v)
      (hb : (inr (inr b) : R.Domain) ≠ v) (hd : Disjoint a.val b.val) : p a ≠ q b := by
    intro he
    exact (hq b hb).2 a.val (he ▸ (hp a ha).2) hd
  refine ⟨Sum.elim f (Sum.elim p q),?_⟩
  rintro (a|a|a) (b|b|b) ha hb he
  · exact hf a b he
  · exact (hp b hb).1 a he
  · exact (hq b hb).1 a he
  · exact ((hp a ha).1 b he).symm
  · exact False.elim he
  · exact hc a b ha hb he
  · exact ((hq a ha).1 b he).symm
  · exact (hc b a hb ha he).symm
  · exact False.elim he

theorem essential_families (R : Row m) (hr : 3 ≤ r) (h : R.valid r)
    (ha : R.a = ∅) (hb : R.b = ∅) :
    CoreBound.Essential R.base R.Q (r-1) ∧ CoreBound.Essential R.base R.P (r-1) := by
  classical
  have hh : MinimalHit (r-1) R.core R.left R.right := h.2.2.2.2.2.2.2.2.2
  constructor
  · intro x hx
    have hu := (mem_filter.mp hx).2
    rcases x with x|x|x
    · simp [Second,hb] at hu
    · apply R.color_except (by omega) _ (hh.2.1 x.val x.property)
      · intro a h'
        apply mem_erase.mpr
        exact ⟨fun he => h' (congrArg (fun z : ↥R.left => (inr (inl z) : R.Domain))
          (Subtype.ext he)),a.property⟩
      · exact fun a _ => a.property
    · exact False.elim hu
  · intro x hx
    have hu := (mem_filter.mp hx).2
    rcases x with x|x|x
    · simp [First,ha] at hu
    · exact False.elim hu
    · apply R.color_except (by omega) _ (hh.2.2 x.val x.property)
      · exact fun a _ => a.property
      · intro b h'
        apply mem_erase.mpr
        exact ⟨fun he => h' (congrArg (fun z : ↥R.right => (inr (inr z) : R.Domain))
          (Subtype.ext he)),b.property⟩

end Erdos1011.Row
