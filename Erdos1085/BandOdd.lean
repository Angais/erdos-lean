import Erdos1085.BandForce
import Erdos1085.BandOddCount
import Erdos1085.BandRegular

/-!
A component one unit short of the subcubic nullity bound cannot have
nearby degree-two vertices once it has enough vertices. If two such
vertices have a common neighbour, one can start propagation at four
vertices at a cost of two coordinates or at six at a cost of three.
-/

open scoped Finset
open Module (finrank)
namespace Erdos1085

set_option autoImplicit false
variable {ι : Type*} [Fintype ι]

namespace BandOdd
open Classical

omit [Fintype ι] in
private lemma sym {M : Matrix ι ι ℝ} (hsymm : ∀ i j, M i j = M j i)
    {i j : ι} (h : adjM M i j) : adjM M j i :=
  ⟨h.1.symm, by rw [hsymm]; exact h.2⟩

/-- Identify the other neighbour of a vertex of degree two. -/
private lemma two {M : Matrix ι ι ℝ} {v a : ι}
    (hva : adjM M v a) (hv : #{t : ι | adjM M v t} = 2) :
    ∃ b, b ≠ a ∧ adjM M v b ∧ ∀ t, adjM M v t → t = a ∨ t = b := by
  let N := ({t : ι | adjM M v t} : Finset ι)
  have han : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩
  have hc : #(N.erase a) = 1 := by rw [Finset.card_erase_of_mem han, show #N = 2 from hv]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
  have hbn : b ∈ N.erase a := by rw [hb]; simp
  obtain ⟨hba, hbN⟩ := Finset.mem_erase.mp hbn
  refine ⟨b, hba, (Finset.mem_filter.mp hbN).2, ?_⟩
  intro t ht
  by_cases h : t = a
  · exact Or.inl h
  · have : t ∈ N.erase a :=
      Finset.mem_erase.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    rw [hb] at this
    exact Or.inr (Finset.mem_singleton.mp this)

/-- Identify the last neighbour in a row of degree three. -/
private lemma three {M : Matrix ι ι ℝ} {a v w : ι}
    (hav : adjM M a v) (haw : adjM M a w) (hvw : v ≠ w)
    (ha : #{t : ι | adjM M a t} = 3) :
    ∃ z, z ≠ v ∧ z ≠ w ∧ adjM M a z ∧ ∀ t, adjM M a t → t = v ∨ t = w ∨ t = z := by
  let N := ({t : ι | adjM M a t} : Finset ι)
  have hvn : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩
  have hwn : w ∈ N.erase v :=
    Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw⟩⟩
  have hc : #((N.erase v).erase w) = 1 := by
    rw [Finset.card_erase_of_mem hwn, Finset.card_erase_of_mem hvn, show #N = 3 from ha]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  have hzn : z ∈ (N.erase v).erase w := by rw [hz]; simp
  obtain ⟨hzw, hzN'⟩ := Finset.mem_erase.mp hzn
  obtain ⟨hzv, hzN⟩ := Finset.mem_erase.mp hzN'
  refine ⟨z, hzv, hzw, (Finset.mem_filter.mp hzN).2, ?_⟩
  intro t ht
  by_cases htv : t = v
  · exact Or.inl htv
  by_cases htw : t = w
  · exact Or.inr (Or.inl htw)
  have : t ∈ (N.erase v).erase w := Finset.mem_erase.mpr
    ⟨htw, Finset.mem_erase.mpr ⟨htv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩⟩
  rw [hz] at this
  exact Or.inr (Or.inr (Finset.mem_singleton.mp this))

/-- If all coordinates in a row but the pivot vanish, the pivot vanishes too. -/
private lemma pivot {M : Matrix ι ι ℝ} {U : Finset ι} {x : ι → ℝ} (hx : x ∈ kerOn M U)
    {i j : ι} (hij : M i j ≠ 0) (hi : i ≠ j → x i = 0)
    (ho : ∀ t, adjM M i t → t ≠ j → x t = 0) : x j = 0 := by
  refine band_force_entry hx hij ?_
  intro t htj h
  by_cases hit : i = t
  · subst t
    exact hi htj
  · exact ho t ⟨hit, h⟩ htj

/-- Two degree-two vertices cannot share a neighbour. The two vertices
are denoted v and w, their common neighbour a, and the respective other
neighbours b and c. -/
theorem no_common {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (heq : 2 * finrank ℝ (kerOn M U) + 1 = #U)
    (hnoadj : ∀ i ∈ U, ∀ j, adjM M i j → #{b : ι | adjM M i b} = 2 →
      #{b : ι | adjM M j b} = 2 → False)
    (hnotri : ∀ i ∈ U, ∀ j k, adjM M i j → adjM M i k → adjM M j k →
      #{b : ι | adjM M i b} = 2 → False)
    (hsize : 9 ≤ #U)
    (v : ι) (hv : v ∈ U) (w a : ι) (hva : adjM M v a) (hwa : adjM M w a)
    (hdv : #{b : ι | adjM M v b} = 2) (hdw : #{b : ι | adjM M w b} = 2) :
    v = w := by
  by_contra hvw
  have hav := sym hsymm hva
  have haw := sym hsymm hwa
  have ha := hU.1 v hv a hva
  have hw := hU.1 a ha w haw
  have hda : #{b : ι | adjM M a b} = 3 := by
    have le := hdegree a
    have ge := band_vertex_bound hsymm hdiag hdegree hshort hU (by omega) ha
    have ne : #{b : ι | adjM M a b} ≠ 2 := hnoadj v hv a hva hdv
    omega
  obtain ⟨b, hba, hvb, hNv⟩ := two hva hdv
  obtain ⟨c, hca, hwc, hNw⟩ := two hwa hdw
  have hb := hU.1 v hv b hvb
  have hc := hU.1 w hw c hwc
  have hwb : w ≠ b := fun h => hnoadj v hv w (h.symm ▸ hvb) hdv hdw
  have hvc : v ≠ c := fun h => hnoadj w hw v (h.symm ▸ hwc) hdw hdv
  have hdiag' : ∀ t, M t t ≠ 0 := by intro t; rw [hdiag]; exact one_ne_zero
  have forcev (x : ι → ℝ) (hx : x ∈ kerOn M U) (hxa : x a = 0) (hxb : x b = 0) :
      x v = 0 := by
    refine pivot hx (hdiag' v) (fun h => absurd rfl h) ?_
    intro t ht _
    rcases hNv t ht with h | h
    · exact h.symm ▸ hxa
    · exact h.symm ▸ hxb
  by_cases hbc : b = c
  · -- Both neighbours coincide, so recording a,b also determines v,w.
    subst c
    let A : Finset ι := {v, w, a, b}
    let S : Finset ι := {a, b}
    have hcard : #A = 4 := by
      simp [A, Finset.card_insert_of_notMem, hvw, hva.1, hvb.1, hwa.1, hwb, hba.symm]
    have hcost : #S = 2 := by simp [S, hba.symm]
    have hsub : A ⊆ U := by simp [A, Finset.insert_subset_iff, hv, hw, ha, hb]
    have hnear : ∀ i ∈ A, ∃ k ∈ A, adjM M i k := by
      intro i hi
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨a, by simp [A], hva⟩
      · exact ⟨a, by simp [A], hwa⟩
      · exact ⟨v, by simp [A], hav⟩
      · exact ⟨v, by simp [A], sym hsymm hvb⟩
    have hforce : ∀ x ∈ kerOn M U, (∀ t ∈ S, x t = 0) → ∀ t ∈ A, x t = 0 := by
      intro x hx hzero
      have hxa := hzero a (by simp [S])
      have hxb := hzero b (by simp [S])
      have hxv := forcev x hx hxa hxb
      have hxw : x w = 0 := by
        refine pivot hx (hdiag' w) (fun h => absurd rfl h) ?_
        intro t ht _
        rcases hNw t ht with h | h
        · exact h.symm ▸ hxa
        · exact h.symm ▸ hxb
      simp [A, hxv, hxw, hxa, hxb]
    have := band_start_bound hsymm hdegree hshort hU A S hsub
      ⟨v, by simp [A]⟩ (by omega) hnear hforce
    omega
  -- In the other case, record a,b and the last neighbour z of a.
  -- Successive pivots on v,a,w determine v,w,c.
  obtain ⟨z, hzv, hzw, haz, hNa⟩ := three hav haw hvw hda
  have hz := hU.1 a ha z haz
  have hbz : b ≠ z := fun h => hnotri v hv a b hva hvb (h.symm ▸ haz) hdv
  have hcz : c ≠ z := fun h => hnotri w hw a c hwa hwc (h.symm ▸ haz) hdw
  let A : Finset ι := {v, w, a, b, c, z}
  let S : Finset ι := {a, b, z}
  have hcard : #A = 6 := by
    simp [A, Finset.card_insert_of_notMem, hvw, hva.1, hvb.1, hvc, hzv.symm, hwa.1,
      hwb, hwc.1, hzw.symm, hba.symm, hca.symm, haz.1, hbc, hbz, hcz]
  have hcost : #S = 3 := by simp [S, Finset.card_insert_of_notMem, hba.symm, haz.1, hbz]
  have hsub : A ⊆ U := by simp [A, Finset.insert_subset_iff, hv, hw, ha, hb, hc, hz]
  have hnear : ∀ i ∈ A, ∃ k ∈ A, adjM M i k := by
    intro i hi
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨a, by simp [A], hva⟩
    · exact ⟨a, by simp [A], hwa⟩
    · exact ⟨v, by simp [A], hav⟩
    · exact ⟨v, by simp [A], sym hsymm hvb⟩
    · exact ⟨w, by simp [A], sym hsymm hwc⟩
    · exact ⟨a, by simp [A], sym hsymm haz⟩
  have hforce : ∀ x ∈ kerOn M U, (∀ t ∈ S, x t = 0) → ∀ t ∈ A, x t = 0 := by
    intro x hx hzero
    have hxa := hzero a (by simp [S])
    have hxb := hzero b (by simp [S])
    have hxz := hzero z (by simp [S])
    have hxv := forcev x hx hxa hxb
    have hxw : x w = 0 := by
      refine pivot hx haw.2 (fun _ => hxa) ?_
      intro t ht htw
      rcases hNa t ht with h | h | h
      · exact h.symm ▸ hxv
      · exact absurd h htw
      · exact h.symm ▸ hxz
    have hxc : x c = 0 := by
      refine pivot hx hwc.2 (fun _ => hxw) ?_
      intro t ht htc
      exact ((hNw t ht).resolve_right htc).symm ▸ hxa
    simp [A, hxv, hxw, hxa, hxb, hxc, hxz]
  have := band_start_bound hsymm hdegree hshort hU A S hsub
    ⟨v, by simp [A]⟩ (by omega) hnear hforce
  omega

end BandOdd

open Classical in
/-- A component of deficit one has either a small exceptional part or
a large average degree. -/
theorem band_comp_odd {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    (hlt : ∀ i j, i ≠ j → M i j < 1)
    (hker : ∀ x : ι → ℝ, (∀ i, ∑ j, M i j * x j = 0) → ∑ i, x i = 0)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (heq : 2 * finrank ℝ (kerOn M U) + 1 = #U) :
    3 * #U ≤ deg2 (adjM M) U + 5 ∨ 8 * #U ≤ 3 * deg2 (adjM M) U := by
  by_cases hn' : 6 ≤ #U
  · have hmin : ∀ v ∈ U, 2 ≤ #{j : ι | adjM M v j} := by
      intro v hv
      have := band_vertex_bound hsymm hdiag hdegree hshort hU hn' hv
      omega
    have hnoadj : ∀ i ∈ U, ∀ j, adjM M i j → #{b : ι | adjM M i b} = 2 →
        #{b : ι | adjM M j b} = 2 → False := by
      intro i hi j hij
      exact band_no_adj_low hsymm hdiag hdegree hshort hU heq hn' hi hij
    refine band_odd_count hsymm hdegree hU hmin hnoadj
      (BandOdd.no_common hsymm hdiag hdegree hshort hU heq hnoadj ?_)
    intro i hi j k hij hik hjk
    exact band_no_triangle_low hsymm hdiag hdegree hshort hU heq hn' hi hij hik hjk
  · left
    rcases comp_bound hsymm hdiag hlt hker hU with hb | hb
    · rw [hb, finrank_bot] at heq
      omega
    · omega

end Erdos1085
