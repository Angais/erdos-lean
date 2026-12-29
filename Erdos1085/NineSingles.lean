import Erdos1085.NineDefs

/-!
# A maximal orthogonal set missing one dimension

Double-counting the support incidences forces at least four vectors
with singleton support. Each has three neighbours outside the axes,
so a clique of four such vectors has no further neighbours there.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085.Nine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V I : Finset E}

/-- Every axis is incident with exactly four vectors outside the axes. -/
private theorem incidences (hV : Config V) (hI : MaxInd V I) :
    (∑ x ∈ V \ I, #(hit I x)) = #I * 4 := by
  have hd := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := V \ I) (t := I) (fun x i : E => inner ℝ x i ≠ 0)
  unfold Finset.bipartiteAbove Finset.bipartiteBelow at hd
  unfold hit
  rw [hd]
  refine Finset.sum_const_nat fun i hi => ?_
  have he : {x ∈ V \ I | inner ℝ x i ≠ 0} = nbr V i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_nbr]
    rw [real_inner_comm i x]
    constructor
    · exact fun ⟨⟨hx, hxi⟩, hn⟩ => ⟨hx, fun e => hxi (e ▸ hi), hn⟩
    · exact fun ⟨hx, hxi, hn⟩ => ⟨⟨hx, fun hx' => hn (hI.orth i hi x hx' hxi.symm)⟩, hn⟩
  rw [he, hV.reg i (hI.sub hi)]

/-- One of the four neighbours is the unique axis in the support. -/
private theorem outer_degree (hV : Config V) (hI : MaxInd V I)
    {x : E} (hx : x ∈ singles V I) : #(nbr (V \ I) x) = 3 := by
  obtain ⟨hx', hs⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxV, hxI⟩ := Finset.mem_sdiff.mp hx'
  have hsub : hit I x ⊆ nbr V x := by
    intro i hi
    obtain ⟨hiI, hn⟩ := mem_hit.mp hi
    exact mem_nbr.mpr ⟨hI.sub hiI, fun e => hxI (e ▸ hiI), hn⟩
  have he : nbr V x \ hit I x = nbr (V \ I) x := by
    ext i
    simp only [Finset.mem_sdiff, mem_nbr, mem_hit]
    tauto
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [he, hV.reg x hxV, hs] at hc
  omega

omit [FiniteDimensional ℝ E] in
private theorem clique_subset
    (hcl : ∀ x ∈ singles V I, ∀ y ∈ singles V I, x ≠ y → inner ℝ x y ≠ 0)
    {x : E} (hx : x ∈ singles V I) :
    (singles V I).erase x ⊆ nbr (V \ I) x := by
  intro y hy
  obtain ⟨hyx, hy'⟩ := Finset.mem_erase.mp hy
  exact mem_nbr.mpr ⟨(Finset.mem_filter.mp hy').1, hyx, hcl x hx y hy' hyx.symm⟩

/-- The four singleton vectors exhaust one another's neighbours outside I. -/
theorem clique_orth (hV : Config V) (hI : MaxInd V I) (hc : #(singles V I) = 4)
    (hcl : ∀ x ∈ singles V I, ∀ y ∈ singles V I, x ≠ y → inner ℝ x y ≠ 0) :
    ∀ y ∈ (V \ I) \ singles V I, ∀ x ∈ singles V I, inner ℝ x y = 0 := by
  intro y hy x hx
  obtain ⟨hy', hyS⟩ := Finset.mem_sdiff.mp hy
  have he := Finset.eq_of_subset_of_card_le (clique_subset hcl hx) (by
    rw [Finset.card_erase_of_mem hx, hc, outer_degree hV hI hx])
  by_contra hn
  have h : y ∈ nbr (V \ I) x := mem_nbr.mpr ⟨hy', fun e => hyS (e ▸ hx), hn⟩
  rw [← he] at h
  exact hyS (Finset.mem_of_mem_erase h)

/-- If the vectors with singleton support form a clique, then exactly
four occur and all other vectors outside I have support two. -/
theorem singles_cases (hV : Config V) (hI : MaxInd V I)
    (hs : #I + 1 = finrank ℝ E)
    (hcl : ∀ x ∈ singles V I, ∀ y ∈ singles V I, x ≠ y → inner ℝ x y ≠ 0) :
    #(singles V I) = 4 ∧
      (∀ x ∈ V \ I, x ∉ singles V I → #(hit I x) = 2) := by
  have hsub : singles V I ⊆ V \ I := Finset.filter_subset _ _
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hsize := Finset.card_sdiff_add_card_eq_card hI.sub
  have hv := hV.card
  have hone : ∀ x ∈ singles V I, #(hit I x) = 1 :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  have hlow : ∀ x ∈ (V \ I) \ singles V I, 2 ≤ #(hit I x) := by
    intro x hx
    obtain ⟨hx', hxn⟩ := Finset.mem_sdiff.mp hx
    have hp := Finset.card_pos.mpr (hI.dom x hx')
    have hn : #(hit I x) ≠ 1 := fun e => hxn (Finset.mem_filter.mpr ⟨hx', e⟩)
    omega
  have hsum : (∑ x ∈ (V \ I) \ singles V I, #(hit I x)) +
      (∑ x ∈ singles V I, #(hit I x)) = ∑ x ∈ V \ I, #(hit I x) :=
    Finset.sum_sdiff hsub
  rw [incidences hV hI, Finset.sum_const_nat hone] at hsum
  have hle := Finset.card_nsmul_le_sum _ (fun x => #(hit I x)) 2 hlow
  rw [smul_eq_mul] at hle
  have hfour : #(singles V I) = 4 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #(singles V I) by omega)
    have hupper := Finset.card_le_card (clique_subset hcl hx)
    rw [Finset.card_erase_of_mem hx, outer_degree hV hI hx] at hupper
    omega
  refine ⟨hfour, ?_⟩
  have he : (∑ _x ∈ (V \ I) \ singles V I, (2 : ℕ)) =
      ∑ x ∈ (V \ I) \ singles V I, #(hit I x) := by
    rw [Finset.sum_const, smul_eq_mul]
    omega
  intro x hx hn
  exact ((Finset.sum_eq_sum_iff_of_le (f := fun _ => 2) hlow).mp he x
    (Finset.mem_sdiff.mpr ⟨hx, hn⟩)).symm

end Erdos1085.Nine
