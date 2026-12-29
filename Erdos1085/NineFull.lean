import Erdos1085.NineFullGeom
import Erdos1085.NineFullCount

/-!
# The exceptional graph at slope nine has no full orthogonal basis

Every axis of such a basis meets four additional vectors. A vector
meeting exactly two axes forces the two sets of four to coincide.
Indeed, otherwise they overlap in exactly three vectors, and the two
other vectors in the overlap both have large support. Repeating this
argument for the fourth vector would place two independent lines in
a one-dimensional complement. Coincidence pairs up the axes, contrary
to odd dimension.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085.Nine

/-- If every point has exactly one other point with the same label, then
the ordered pairs of distinct points with the same label count the set. -/
private theorem even_by_label {α β : Type*} (S : Finset α) (f : α → β)
    (h : ∀ i ∈ S, ∃! j, j ∈ S ∧ j ≠ i ∧ f i = f j) : Even #S := by
  let R : α → α → Prop := fun i j => f i = f j
  let q : Sym2 α → Prop := Sym2.lift ⟨R, fun _ _ => propext eq_comm⟩
  have hp : ∀ i ∈ S, #{j ∈ S | j ≠ i ∧ R i j} = 1 := by
    intro i hi
    rw [Finset.card_eq_one_iff_existsUnique]
    simpa only [Finset.mem_filter, R] using h i hi
  have he : dnum R S = #S := by
    unfold dnum
    rw [Finset.sum_const_nat hp, mul_one]
  rw [dnum_eq_card] at he
  have ht := two_mul_card_sym2 q S
  change _ = #{p ∈ S.offDiag | R p.1 p.2} at ht
  rw [he] at ht
  exact ⟨_, by rw [← ht, two_mul]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V I : Finset E}


omit [FiniteDimensional ℝ E] in
private lemma axis_mem {x i : E} :
    x ∈ axisRows V I i ↔ x ∈ V \ I ∧ i ∈ hit I x := Finset.mem_filter

omit [FiniteDimensional ℝ E] in
private lemma large_mem {x : E} :
    x ∈ largeRows V I ↔ x ∈ V \ I ∧ 3 ≤ #(hit I x) := Finset.mem_filter

private lemma pair_of_row (hV : Config V) (hI : MaxInd V I) (hs : #I = finrank ℝ E)
    {i x : E} (hx : x ∈ axisRows V I i) (hsmall : x ∉ largeRows V I) :
    ∃ j ∈ I, i ≠ j ∧ hit I x = {i, j} := by
  obtain ⟨hx', hi⟩ := axis_mem.mp hx
  have hlo := full_min hV hI hs hx'
  have hhi : ¬ 3 ≤ #(hit I x) := fun h => hsmall (large_mem.mpr ⟨hx', h⟩)
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (s := hit I x) (by omega) i
  have hsub : ({i, j} : Finset E) ⊆ hit I x :=
    Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  refine ⟨j, (mem_hit.mp hj).1, hji.symm, (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [Finset.card_pair hji.symm]
  omega

/-- An ordinary row has exactly two neighbors outside the basis. -/
private lemma outside_two (hV : Config V) (hI : MaxInd V I) {i j x : E}
    (hij : i ≠ j) (hx : x ∈ V \ I) (hp : hit I x = {i, j}) :
    #(nbr (V \ I) x) = 2 := by
  obtain ⟨hxV, hxI⟩ := Finset.mem_sdiff.mp hx
  have he : nbr V x = hit I x ∪ nbr (V \ I) x := by
    ext y
    simp only [mem_nbr, Finset.mem_union, mem_hit, Finset.mem_sdiff]
    constructor
    · rintro ⟨hy, hne, hn⟩
      by_cases hyI : y ∈ I
      · exact .inl ⟨hyI, hn⟩
      · exact .inr ⟨⟨hy, hyI⟩, hne, hn⟩
    · rintro (⟨hyI, hn⟩ | ⟨⟨hy, -⟩, hne, hn⟩)
      · exact ⟨hI.sub hyI, fun h => hxI (h ▸ hyI), hn⟩
      · exact ⟨hy, hne, hn⟩
  have hdis : Disjoint (hit I x) (nbr (V \ I) x) := by
    rw [Finset.disjoint_left]
    intro y hy hyn
    exact (Finset.mem_sdiff.mp (mem_nbr.mp hyn).1).2 (mem_hit.mp hy).1
  have hc := hV.reg x hxV
  rw [he, Finset.card_union_of_disjoint hdis, hp, Finset.card_pair hij] at hc
  omega

/-- A row meeting just one of the two axes must meet the ordinary row. -/
private lemma one_axis_forces (hV : Config V) (hI : MaxInd V I) (hs : #I = finrank ℝ E)
    {i j x : E} (hij : i ≠ j) (hx : x ∈ V \ I) (hp : hit I x = {i, j}) :
    axisRows V I i \ axisRows V I j ⊆ nbr (V \ I) x := by
  have hi : i ∈ hit I x := by simp [hp]
  have hj : j ∈ hit I x := by simp [hp]
  have hjI := (mem_hit.mp hj).1
  have hsub : hit I j ⊆ hit I x := by
    intro k hk
    obtain ⟨hkI, hkne⟩ := mem_hit.mp hk
    have hjk : j = k := by
      by_contra h
      exact hkne (hI.orth j hjI k hkI h)
    exact hjk ▸ hj
  intro z hz
  obtain ⟨hzi, hzj⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hz', hiz⟩ := axis_mem.mp hzi
  have hzx : z ≠ x := fun e => hzj (e.symm ▸ axis_mem.mpr ⟨hx, hj⟩)
  refine mem_nbr.mpr ⟨hz', hzx, ?_⟩
  intro hxz
  refine full_plane hV hI hs (Finset.sdiff_subset hx) (hI.sub hjI)
    (fun e => (Finset.mem_sdiff.mp hx).2 (e.symm ▸ hjI)) ?_ hi hiz hxz ?_
  · rw [Finset.union_eq_left.mpr hsub, hp, Finset.card_pair hij]
  · rw [real_inner_comm]
    by_contra hn
    exact hzj (axis_mem.mpr ⟨hz', mem_hit.mpr ⟨hjI, hn⟩⟩)

/-- Unequal sets of rows force a three-element intersection. The two
neighbors of x outside the basis are then exactly the symmetric difference. -/
private lemma overlap (hV : Config V) (hI : MaxInd V I) (hs : #I = finrank ℝ E)
    {i j x : E} (hij : i ≠ j) (hx : x ∈ V \ I) (hp : hit I x = {i, j})
    (hne : axisRows V I i ≠ axisRows V I j) :
    #(axisRows V I i ∩ axisRows V I j) = 3 ∧
      ∀ z ∈ axisRows V I i ∩ axisRows V I j, z ≠ x → inner ℝ x z = 0 := by
  let A := axisRows V I i
  let B := axisRows V I j
  have ha : #A = 4 := axisRows_card hV hI (mem_hit.mp (show i ∈ hit I x by simp [hp])).1
  have hb : #B = 4 := axisRows_card hV hI (mem_hit.mp (show j ∈ hit I x by simp [hp])).1
  have hlt : ¬ A ⊆ B := fun h => hne (Finset.eq_of_subset_of_card_le h (hb.le.trans ha.ge))
  have hpos : 0 < #(A \ B) := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hlt)
  have hc := Finset.card_sdiff_add_card_inter A B
  have hd := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hd
  have hf : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    exact fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1
  have hg := Finset.card_union_of_disjoint hf
  have hu : (A \ B) ∪ (B \ A) ⊆ nbr (V \ I) x := Finset.union_subset
    (one_axis_forces hV hI hs hij hx hp)
    (one_axis_forces hV hI hs hij.symm hx (hp.trans (Finset.pair_comm _ _)))
  have hle := Finset.card_le_card hu
  have htwo := outside_two hV hI hij hx hp
  have he : (A \ B) ∪ (B \ A) = nbr (V \ I) x :=
    Finset.eq_of_subset_of_card_le hu (by omega)
  refine ⟨show #(A ∩ B) = 3 by omega, ?_⟩
  intro z hz hzx
  obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
  by_contra hn
  have hz' : z ∈ nbr (V \ I) x := mem_nbr.mpr ⟨(axis_mem.mp hzA).1, hzx, hn⟩
  rw [← he] at hz'
  rcases Finset.mem_union.mp hz' with h | h
  · exact (Finset.mem_sdiff.mp h).2 hzB
  · exact (Finset.mem_sdiff.mp h).2 hzA


/-- When the overlap is three, both remaining common rows must have
large support. If either had the same two-axis support as x, the third
would be perpendicular to the entire coordinate plane. -/
private lemma large_overlap (hV : Config V) (hI : MaxInd V I) (hs : #I = finrank ℝ E)
    (hL : #(largeRows V I) ≤ 2) {i j x : E} (hij : i ≠ j) (hx : x ∈ V \ I)
    (hp : hit I x = {i, j}) (hne : axisRows V I i ≠ axisRows V I j) :
    #(largeRows V I) = 2 ∧
      ∀ z ∈ largeRows V I, i ∈ hit I z ∧ j ∈ hit I z ∧ inner ℝ x z = 0 := by
  let D := axisRows V I i ∩ axisRows V I j
  have hxD : x ∈ D := Finset.mem_inter.mpr
    ⟨axis_mem.mpr ⟨hx, by simp [hp]⟩, axis_mem.mpr ⟨hx, by simp [hp]⟩⟩
  obtain ⟨hc, ho⟩ := overlap hV hI hs hij hx hp hne
  have hD : #(D.erase x) = 2 := by rw [Finset.card_erase_of_mem hxD, show #D = 3 from hc]
  have hsub : D.erase x ⊆ largeRows V I := by
    intro y hy
    obtain ⟨hyx, hyD⟩ := Finset.mem_erase.mp hy
    obtain ⟨hyi, hyj⟩ := Finset.mem_inter.mp hyD
    obtain ⟨hy', hiy⟩ := axis_mem.mp hyi
    have hjy := (axis_mem.mp hyj).2
    by_contra hsmall
    have hlo : ¬ 3 ≤ #(hit I y) := fun h => hsmall (large_mem.mpr ⟨hy', h⟩)
    have hpy : hit I y = {i, j} := by
      have ha : ({i, j} : Finset E) ⊆ hit I y :=
        Finset.insert_subset hiy (Finset.singleton_subset_iff.mpr hjy)
      refine (Finset.eq_of_subset_of_card_le ha ?_).symm
      rw [Finset.card_pair hij]
      omega
    obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne (s := D.erase x) (by omega) y
    obtain ⟨hzx, hzD⟩ := Finset.mem_erase.mp hz
    have hiz := (axis_mem.mp (Finset.mem_inter.mp hzD).1).2
    have hyz := (overlap hV hI hs hij hy' hpy hne).2 z hzD hzy
    refine full_plane hV hI hs (Finset.sdiff_subset hx) (Finset.sdiff_subset hy')
      hyx.symm ?_ (show i ∈ hit I x by simp [hp]) hiz (ho z hzD hzx) hyz
    rw [hp, hpy, Finset.union_idempotent, Finset.card_pair hij]
  have he : D.erase x = largeRows V I := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← he]
  refine ⟨hD, ?_⟩
  intro z hz
  obtain ⟨hzx, hzD⟩ := Finset.mem_erase.mp hz
  obtain ⟨hzi, hzj⟩ := Finset.mem_inter.mp hzD
  exact ⟨(axis_mem.mp hzi).2, (axis_mem.mp hzj).2, ho z hzD hzx⟩

/-- Two axes supporting one ordinary row meet the same four rows.
Otherwise a second ordinary row leads to the same two large rows, all
four confined to three axes with mutually perpendicular pair spans. -/
private lemma paired_axes (hV : Config V) (hI : MaxInd V I) (hs : #I = finrank ℝ E)
    {i j x : E} (hij : i ≠ j) (hx : x ∈ V \ I) (hp : hit I x = {i, j}) :
    axisRows V I i = axisRows V I j := by
  by_contra hne
  obtain ⟨hL, hthree⟩ := largeRows_bound hV hI hs (fun _ hx' => full_min hV hI hs hx')
  obtain ⟨hsize, hxL⟩ := large_overlap hV hI hs hL hij hx hp hne
  have hi := (mem_hit.mp (show i ∈ hit I x by simp [hp])).1
  have hj := (mem_hit.mp (show j ∈ hit I x by simp [hp])).1
  have ha := axisRows_card hV hI hi
  have hb := axisRows_card hV hI hj
  have hnot : ¬ axisRows V I i ⊆ axisRows V I j :=
    fun h => hne (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨y, hy⟩ := Finset.sdiff_nonempty.mpr hnot
  obtain ⟨hyi, hyj⟩ := Finset.mem_sdiff.mp hy
  have hy' := (axis_mem.mp hyi).1
  have hsmall : y ∉ largeRows V I :=
    fun h => hyj (axis_mem.mpr ⟨hy', (hxL y h).2.1⟩)
  obtain ⟨k, _, hik, hpy⟩ := pair_of_row hV hI hs hyi hsmall
  have hjk : j ≠ k := fun he => hyj (axis_mem.mpr ⟨hy', by simp [hpy, he]⟩)
  have hxy : x ≠ y := fun he => hyj (axis_mem.mpr ⟨hy', by rw [← he, hp]; simp⟩)
  have hne' : axisRows V I i ≠ axisRows V I k := by
    intro he
    have hxi : x ∈ axisRows V I i := axis_mem.mpr ⟨hx, by simp [hp]⟩
    rw [he] at hxi
    have hk := (axis_mem.mp hxi).2
    simp [hp, hik.symm, hjk.symm] at hk
  have hyL := (large_overlap hV hI hs hL hik hy' hpy hne').2
  let T : Finset E := {i, j, k}
  have hT : #T = 3 := Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩
  have hLT : ∀ z ∈ largeRows V I, hit I z ⊆ T := by
    intro z hz
    have hzT : T ⊆ hit I z := Finset.insert_subset (hxL z hz).1
      (Finset.insert_subset (hxL z hz).2.1 (Finset.singleton_subset_iff.mpr (hyL z hz).2.1))
    have hc := hthree hsize z hz
    exact (Finset.eq_of_subset_of_card_le hzT (by omega)).symm.subset
  obtain ⟨z, w, hzw, he⟩ := Finset.card_eq_two.mp hsize
  have hz : z ∈ largeRows V I := by rw [he]; simp
  have hw : w ∈ largeRows V I := by rw [he]; simp
  have hxT : hit I x ⊆ T := by
    rw [hp]
    exact Finset.insert_subset (by simp [T]) (Finset.singleton_subset_iff.mpr (by simp [T]))
  have hyT : hit I y ⊆ T := by
    rw [hpy]
    exact Finset.insert_subset (by simp [T]) (Finset.singleton_subset_iff.mpr (by simp [T]))
  exact full_three hV hI hs (Finset.sdiff_subset hx) (Finset.sdiff_subset hy')
    (Finset.sdiff_subset (large_mem.mp hz).1) (Finset.sdiff_subset (large_mem.mp hw).1)
    hxy hzw T hT.le hxT hyT (hLT z hz) (hLT w hw)
    (hxL z hz).2.2 (hxL w hw).2.2 (hyL z hz).2.2 (hyL w hw).2.2

/-- The regular counterexample cannot contain a full orthogonal basis. -/
theorem full_impossible (hV : Config V) (hI : MaxInd V I)
    (hs : #I = finrank ℝ E) : False := by
  have he : Even #I := by
    apply even_by_label I (axisRows V I)
    intro i hi
    have hl := (largeRows_bound hV hI hs (fun _ hx => full_min hV hI hs hx)).1
    have ha := axisRows_card hV hI hi
    obtain ⟨x, hxi, hsmall⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show #(largeRows V I) < #(axisRows V I i) by omega)
    obtain ⟨j, hj, hij, hp⟩ := pair_of_row hV hI hs hxi hsmall
    refine ⟨j, ⟨hj, hij.symm, paired_axes hV hI hs hij (axis_mem.mp hxi).1 hp⟩, ?_⟩
    rintro k ⟨-, hki, he⟩
    rw [he] at hxi
    have hk := (axis_mem.mp hxi).2
    simpa [hp, hki] using hk
  rw [hs] at he
  exact Nat.not_even_iff_odd.mpr hV.odd he

#print axioms full_impossible

end Erdos1085.Nine
