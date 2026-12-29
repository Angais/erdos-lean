import Erdos1085.NineDefs

/-!
# Counting support sizes on a full set of axes

Every axis occurs in four supports. If the set of axes is full and
every other vector uses at least two axes, there are just two incidences
left over after assigning two to each such vector.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085.Nine
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vectors outside I with a nonzero component on axis i. -/
noncomputable def axisRows (V I : Finset E) (i : E) :=
  (V \ I).filter fun x => i ∈ hit I x

/-- Vectors outside I using at least three axes. -/
noncomputable def largeRows (V I : Finset E) :=
  (V \ I).filter fun x => 3 ≤ #(hit I x)

variable [FiniteDimensional ℝ E] {V I : Finset E}

/-- Each axis has four incident vectors outside the axes. -/
theorem axisRows_card (hV : Config V) (hI : MaxInd V I) {i : E} (hi : i ∈ I) :
    #(axisRows V I i) = 4 := by
  have he : axisRows V I i = nbr V i := by
    ext x
    simp only [axisRows, Finset.mem_filter, Finset.mem_sdiff, mem_hit, mem_nbr]
    rw [real_inner_comm i x]
    constructor
    · exact fun ⟨⟨hx, hxI⟩, _, hn⟩ => ⟨hx, fun h => hxI (h ▸ hi), hn⟩
    · exact fun ⟨hx, hxi, hn⟩ =>
        ⟨⟨hx, fun hxI => hn (hI.orth i hi x hxI hxi.symm)⟩, hi, hn⟩
  rw [he, hV.reg i (hI.sub hi)]

/-- There are at most two larger supports. When there are two, both
have cardinality three. -/
theorem largeRows_bound (hV : Config V) (hI : MaxInd V I)
    (hs : #I = finrank ℝ E) (hmin : ∀ x ∈ V \ I, 2 ≤ #(hit I x)) :
    #(largeRows V I) ≤ 2 ∧
      (#(largeRows V I) = 2 → ∀ x ∈ largeRows V I, #(hit I x) = 3) := by
  have htotal : (∑ x ∈ V \ I, #(hit I x)) = #I * 4 := by
    simp only [hit, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_const_nat fun i hi => ?_
    rw [← Finset.card_filter]
    simpa [axisRows, hi] using axisRows_card hV hI hi
  let f (x : E) : ℕ := 2 + if 3 ≤ #(hit I x) then 1 else 0
  have hle : ∀ x ∈ V \ I, f x ≤ #(hit I x) := by
    intro x hx
    have := hmin x hx
    unfold f
    split_ifs <;> omega
  have he : (∑ x ∈ V \ I, f x) = #(V \ I) * 2 + #(largeRows V I) := by
    unfold f largeRows
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_filter]
  have hc := Finset.card_sdiff_add_card_eq_card hI.sub
  have hv := hV.card
  have hm := Finset.sum_le_sum hle
  refine ⟨by omega, ?_⟩
  intro h x hx
  obtain ⟨hx', h3⟩ := Finset.mem_filter.mp hx
  have hsum : (∑ x ∈ V \ I, f x) = ∑ x ∈ V \ I, #(hit I x) := by omega
  have hx3 := (Finset.sum_eq_sum_iff_of_le hle).mp hsum x hx'
  simpa [f, h3] using hx3.symm

end Erdos1085.Nine
