import Erdos1085.NineDefs
import Erdos1085.GeneralOddTwo

/-!
# Four-regularity and maximal orthogonal classes

The odd-dimensional correction persists when a line is removed. Thus
each degree is at most four, and the total forces equality. A maximal
orthogonal class dominates the graph. Every vertex outside it therefore
has at most three neighbours outside. We split the remaining vertices
into two classes, each of induced maximum degree one and hence linearly
independent.
-/

set_option autoImplicit false

open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085.Nine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {V I : Finset E}

omit [FiniteDimensional ℝ E] in
private theorem nine_erase {x : E} (hx : x ∈ V) :
    dn V = dn (V.erase x) + 2 * #(nbr V x) := by
  have hn : x ∉ nbr V x := fun h => (mem_nbr.mp h).2.1 rfl
  have he := dn_delete (Finset.singleton_subset_iff.mpr hx)
  rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sdiff_singleton_eq_erase,
    Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hn] at he
  omega

omit [FiniteDimensional ℝ E] in
private theorem nine_degree (hi : I ⊆ V) (x : E) :
    #(nbr (V \ I) x) + #(nbr I x) = #(nbr V x) := by
  have hs : nbr I x ⊆ nbr V x := by
    intro v hv
    obtain ⟨hvI, hne, h⟩ := mem_nbr.mp hv
    exact mem_nbr.mpr ⟨hi hvI, hne, h⟩
  have hsub : nbr V x \ nbr I x = nbr (V \ I) x := by
    ext v
    simp only [mem_nbr, Finset.mem_sdiff]
    tauto
  rw [← hsub, Finset.card_sdiff_add_card_eq_card hs]

/-- At the candidate size, deleting one line forces regularity. -/
theorem regular (V : Finset E) (hu : ∀ v ∈ V, ‖v‖ = 1)
    (hn : ∀ v ∈ V, -v ∉ V) (ho : Odd (finrank ℝ E))
    (hcard : 3 * finrank ℝ E ≤ #V + 1)
    (hbad : dn V + 12 * finrank ℝ E ≤ 8 * #V + 4) :
    Config V := by
  have hmax : ∀ x ∈ V, #(nbr V x) ≤ 4 := by
    intro x hx
    have hu' := general_lines_odd_two (V.erase x)
      (fun v hv => hu v (Finset.mem_of_mem_erase hv))
      (fun v hv h => hn v (Finset.mem_of_mem_erase hv) (Finset.mem_of_mem_erase h))
      ho
    have hcard' := Finset.card_erase_add_one hx
    have hstep := nine_erase hx
    omega
  have hsum : dn V ≤ #V * 4 := by
    unfold dn
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul V (fun x => #(nbr V x)) 4 hmax
  have hbound := general_lines_odd_two V hu hn ho
  refine ⟨hu, hn, ho, by omega, ?_⟩
  refine (Finset.sum_eq_sum_iff_of_le (g := fun _ => 4) hmax).mp ?_
  change dn V = ∑ _v ∈ V, (4 : ℕ)
  rw [Finset.sum_const, smul_eq_mul]
  omega

/-- Every maximal orthogonal class has size d or d minus one. -/
theorem maximal_size (hV : Config V) (hI : MaxInd V I) :
    #I + 1 = finrank ℝ E ∨ #I = finrank ℝ E := by
  have hsize : #I ≤ finrank ℝ E := by
    rw [← finrank_orthonormal (fun x hx => hV.unit x (hI.sub hx)) hI.orth]
    exact Submodule.finrank_le _
  let W := V \ I
  have hW : W ⊆ V := Finset.sdiff_subset
  have hrow : ∀ x ∈ W, #(nbr W x) ≤ 3 := by
    intro x hx
    obtain ⟨y, hy⟩ := hI.dom x hx
    obtain ⟨hyI, hxy⟩ := mem_hit.mp hy
    have hyx : y ≠ x := fun e => (Finset.mem_sdiff.mp hx).2 (e ▸ hyI)
    have hpos : 0 < #(nbr I x) :=
      Finset.card_pos.mpr ⟨y, mem_nbr.mpr ⟨hyI, hyx, hxy⟩⟩
    have hsum : #(nbr W x) + #(nbr I x) = 4 :=
      (nine_degree hI.sub x).trans (hV.reg x (hW hx))
    omega
  have hsmall : ∀ U ⊆ W, (∀ v ∈ U, #(nbr U v) ≤ 1) → #U ≤ finrank ℝ E :=
    fun U hu => general_independent U (fun x hx => hV.unit x (hW (hu hx)))
      (fun x hx h => hV.neg x (hW (hu hx)) (hW (hu h)))
  obtain ⟨J, hj, hdeg, hcut⟩ := general_split W
  have h₁ := hsmall J hj hdeg
  have h₂ := hsmall (W \ J) Finset.sdiff_subset (fun x hx => by
    have ha := hcut _ hx
    have hb := hrow x (Finset.sdiff_subset hx)
    omega)
  have hc := Finset.card_sdiff_add_card_eq_card hj
  have hwc : #W + #I = #V := Finset.card_sdiff_add_card_eq_card hI.sub
  have := hV.card
  omega

omit [FiniteDimensional ℝ E] in
private theorem insert_indep {B : Finset E} {x : E} (hoB : Indep B)
    (hzero : ∀ y ∈ B, inner ℝ x y = 0) : Indep (insert x B) := by
  intro y hy z hz hne
  rcases Finset.mem_insert.mp hy with rfl | hyB
  · exact hzero z ((Finset.mem_insert.mp hz).resolve_left hne.symm)
  rcases Finset.mem_insert.mp hz with rfl | hzB
  · rw [real_inner_comm]
    exact hzero y hyB
  exact hoB y hyB z hzB hne

/-- Extend an orthogonal class to one which dominates the graph. -/
theorem extend (_hV : Config V) (hI : I ⊆ V) (ho : Indep I) :
    ∃ B, I ⊆ B ∧ MaxInd V B := by
  let F := V.powerset.filter fun J => I ⊆ J ∧ Indep J
  have hf : I ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI, Finset.Subset.refl I, ho⟩
  obtain ⟨B, hB, hmax⟩ := F.exists_max_image Finset.card ⟨I, hf⟩
  obtain ⟨hb, hib, hoB⟩ := Finset.mem_filter.mp hB
  have hbv := Finset.mem_powerset.mp hb
  refine ⟨B, hib, hbv, hoB, ?_⟩
  intro x hx
  obtain ⟨hxv, hxb⟩ := Finset.mem_sdiff.mp hx
  by_contra hnone
  have hzero : ∀ y ∈ B, inner ℝ x y = 0 := by
    intro y hy
    by_contra h
    exact hnone ⟨y, mem_hit.mpr ⟨hy, h⟩⟩
  have hnew : insert x B ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxv hbv),
      hib.trans (Finset.subset_insert _ _), ?_⟩
    exact insert_indep hoB hzero
  have h := hmax _ hnew
  rw [Finset.card_insert_of_notMem hxb] at h
  omega

/-- Two perpendicular singletons using the same axis replace it in
the orthogonal class, giving a full basis. -/
theorem swap (hV : Config V) (hI : MaxInd V I) (hs : #I + 1 = finrank ℝ E)
    {x y : E} (hx : x ∈ singles V I) (hy : y ∈ singles V I)
    (hne : x ≠ y) (hxy : inner ℝ x y = 0) (he : hit I x = hit I y) :
    ∃ J, MaxInd V J ∧ #J = finrank ℝ E := by
  obtain ⟨hx', hcard⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy', _⟩ := Finset.mem_filter.mp hy
  obtain ⟨hxV, hxI⟩ := Finset.mem_sdiff.mp hx'
  obtain ⟨hyV, hyI⟩ := Finset.mem_sdiff.mp hy'
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hiI : i ∈ I := (mem_hit.mp (show i ∈ hit I x by simp [hi])).1
  have hzero : ∀ z, hit I z = {i} → ∀ u ∈ I.erase i, inner ℝ z u = 0 := by
    intro z hz u hu
    obtain ⟨hne', hu'⟩ := Finset.mem_erase.mp hu
    by_contra hn
    have hm : u ∈ hit I z := mem_hit.mpr ⟨hu', hn⟩
    rw [hz] at hm
    exact hne' (Finset.mem_singleton.mp hm)
  let B := insert x (insert y (I.erase i))
  have hB : B ⊆ V := Finset.insert_subset hxV
    (Finset.insert_subset hyV ((Finset.erase_subset _ _).trans hI.sub))
  have ho : Indep B := by
    have hrest : Indep (I.erase i) := fun u hu v hv =>
      hI.orth u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    refine insert_indep (insert_indep hrest (hzero y (he.symm.trans hi))) ?_
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzB
    · exact hxy
    exact hzero x hi z hzB
  have hsize : #B = finrank ℝ E := by
    have hy' : y ∉ I.erase i := fun h => hyI (Finset.mem_of_mem_erase h)
    have hx' : x ∉ insert y (I.erase i) :=
      fun h => hxI (Finset.mem_of_mem_erase ((Finset.mem_insert.mp h).resolve_left hne))
    rw [show B = insert x (insert y (I.erase i)) from rfl,
      Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy',
      Finset.card_erase_add_one hiI, hs]
  obtain ⟨J, hBJ, hJ⟩ := extend hV hB ho
  have hle := Finset.card_le_card hBJ
  have hmax := maximal_size hV hJ
  exact ⟨J, hJ, by omega⟩

end Erdos1085.Nine
