import Erdos1085.GeneralParity

/-!
# Excluding one extra edge at twice the dimension

An alleged example of 2d lines with 2d + 1 nonorthogonal pairs in odd
dimension d has degrees between one and three. For adjacent lines whose
degrees sum to at most four, the two neighbourhoods together have size
four. Their deletion can cost at most four edges, since a fifth would
give the parity obstruction in dimension d - 2. This rules out leaves
and lets us reduce by four vertices along an edge of degree-two vertices.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace OddCore

private structure Family (V : Finset E) (d : ℕ) : Prop where
  unit : ∀ v ∈ V, ‖v‖ = 1
  neg : ∀ v ∈ V, -v ∉ V
  odd : Odd d
  rank : finrank ℝ (Submodule.span ℝ (V : Set E)) ≤ d
  card : #V = 2 * d
  count : dn V = 4 * d + 2

variable {V : Finset E} {d : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem nbr_sub (V : Finset E) (v : E) : nbr V v ⊆ V :=
  fun _ hw => (mem_nbr.mp hw).1

-- The first line bound after deleting one vertex.
private theorem degree_upper (hV : ∀ v ∈ V, ‖v‖ = 1) (hneg : ∀ v ∈ V, -v ∉ V)
    (hr : finrank ℝ (Submodule.span ℝ (V : Set E)) ≤ d) (hc : #V = 2 * d)
    {j : ℕ} (he : dn V ≤ 4 * d + j) (v : E) (hv : v ∈ V) :
    2 * #(nbr V v) ≤ 4 + j := by
  have hn : v ∉ nbr V v := fun h => (mem_nbr.mp h).2.1 rfl
  have hd := dn_delete (V := V) (T := {v}) (Finset.singleton_subset_iff.mpr hv)
  simp only [Finset.sum_singleton, Finset.sdiff_singleton_eq_erase,
    Finset.erase_eq_of_notMem hn] at hd
  have hs := Finset.erase_subset v V
  have hle : finrank ℝ (Submodule.span ℝ ((V.erase v : Finset E) : Set E)) ≤ d :=
    (Submodule.finrank_mono (Submodule.span_mono (by exact_mod_cast hs))).trans hr
  have h := general_line_bound (V.erase v) (fun x hx => hV x (hs hx))
    (fun x hx h => hneg x (hs hx) (hs h)) 1
  rw [Finset.card_erase_of_mem hv] at h
  omega

-- The second line bound limits the number of edges touching any deletion.
private theorem deletion (c : Family V d) {T : Finset E} (hT : T ⊆ V) (k : ℕ)
    (hr : finrank ℝ (Submodule.span ℝ ((V \ T : Finset E) : Set E)) + k ≤ d) :
    (∑ x ∈ T, #(nbr V x)) + (∑ x ∈ T, #(nbr V x \ T)) + 12 * k ≤ 8 * #T + 2 := by
  have hw : V \ T ⊆ V := Finset.sdiff_subset
  have h := general_line_bound (V \ T) (fun x hx => c.unit x (hw hx))
    (fun x hx hn => c.neg x (hw hx) (hw hn)) 2
  have hc := Finset.card_sdiff_add_card_eq_card hT
  have hd := dn_delete hT
  have h₁ := c.card
  have h₂ := c.count
  omega

private theorem star (c : Family V d) {v : E} (hv : v ∈ V) :
    finrank ℝ (Submodule.span ℝ ((V \ insert v (nbr V v) : Finset E) : Set E)) + 1 ≤ d := by
  have hv0 : v ≠ 0 := by
    intro he
    have := c.unit v hv
    simp [he] at this
  have h := finrank_drop (V := V) (W := V \ insert v (nbr V v)) (X := {v})
    Finset.sdiff_subset (Finset.singleton_subset_iff.mpr hv) (by
      intro y hy x hx
      rw [Finset.mem_singleton] at hx
      subst x
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
      exact Classical.byContradiction fun hn => hy.2.2 (mem_nbr.mpr ⟨hy.1, hy.2.1, hn⟩))
  rw [Finset.coe_singleton, finrank_span_singleton hv0] at h
  exact h.trans c.rank

private theorem positive (c : Family V d) (v : E) (hv : v ∈ V) : 1 ≤ #(nbr V v) := by
  have h := deletion c (Finset.insert_subset hv (nbr_sub V v)) 1 (star c hv)
  have hcard := Finset.card_insert_le v (nbr V v)
  omega

private theorem small_pair (c : Family V d) {v w : E} (hv : v ∈ V) (hwv : w ∈ nbr V v)
    {T : Finset E} (hT : T = nbr V v ∪ nbr V w) (ht : #T ≤ 4) :
    #T = 4 ∧ finrank ℝ (Submodule.span ℝ ((V \ T : Finset E) : Set E)) + 2 ≤ d ∧
      (∑ x ∈ T, #(nbr V x)) + (∑ x ∈ T, #(nbr V x \ T)) ≤ 8 := by
  have hw := nbr_sub V v hwv
  have hsub : T ⊆ V := by rw [hT]; exact Finset.union_subset (nbr_sub V v) (nbr_sub V w)
  have hvT : v ∈ T := by rw [hT]; exact Finset.mem_union_right _ (nbr_symm hv hwv)
  have hwT : w ∈ T := by rw [hT]; exact Finset.mem_union_left _ hwv
  have hx : ({v,w} : Finset E) ⊆ V :=
    Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw)
  have hr := finrank_drop (W := V \ T) Finset.sdiff_subset hx (by
    intro y hy x hxy
    obtain ⟨hyV, hyT⟩ := Finset.mem_sdiff.mp hy
    by_contra hn
    rw [hT] at hyT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
    rcases hxy with rfl | rfl
    · exact hyT (Finset.mem_union_left _
        (mem_nbr.mpr ⟨hyV, fun e => hyT (hT ▸ e ▸ hvT), hn⟩))
    · exact hyT (Finset.mem_union_right _
        (mem_nbr.mpr ⟨hyV, fun e => hyT (hT ▸ e ▸ hwT), hn⟩)))
  rw [Finset.coe_pair, finrank_pair (c.unit v hv) (c.unit w hw) (mem_nbr.mp hwv).2.1
    (fun e => c.neg v hv (e ▸ hw))] at hr
  have hdrop := hr.trans c.rank
  have h := deletion c hsub 2 hdrop
  have hlow : #T ≤ ∑ x ∈ T, #(nbr V x) := by
    simpa using Finset.card_nsmul_le_sum T (fun x => #(nbr V x)) 1
      (fun x hx => positive c x (hsub hx))
  have ht4 : #T = 4 := by omega
  refine ⟨ht4, hdrop, ?_⟩
  -- Losing five unordered edges would leave an equality case in odd dimension d - 2.
  by_contra hbad
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have he := dn_delete hsub
  have he' := dn_eq (V \ T)
  have h₁ := c.card
  have h₂ := c.count
  have even := general_parity_two (V \ T) (fun x hx => c.unit x (Finset.sdiff_subset hx))
    (fun x hx hn => c.neg x (Finset.sdiff_subset hx) (Finset.sdiff_subset hn))
    (d - 2) (by omega) (by omega) (by omega)
  have odd : Odd (d - 2) := by
    have := Nat.odd_iff.mp c.odd
    rw [Nat.odd_iff]
    omega
  exact Nat.not_even_iff_odd.mpr odd even

-- A leaf and its neighbour would leave a graph of maximum degree two.
-- This bounds the degrees outside the small pair and contradicts the total.
private theorem no_leaf (c : Family V d) (v : E) (hv : v ∈ V) : 2 ≤ #(nbr V v) := by
  by_contra hn
  have hp := positive c v hv
  have h1 : #(nbr V v) = 1 := by omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
  have hwv : w ∈ nbr V v := by rw [hw]; exact Finset.mem_singleton_self _
  have hwV := nbr_sub V v hwv
  have hne := (mem_nbr.mp hwv).2.1.symm
  have hmax := degree_upper c.unit c.neg c.rank c.card (j := 2) c.count.le w hwV
  let T := nbr V v ∪ nbr V w
  have hsub : T ⊆ V := Finset.union_subset (nbr_sub V v) (nbr_sub V w)
  have ht : #T ≤ #(nbr V v) + #(nbr V w) := Finset.card_union_le _ _
  obtain ⟨ht4, -, hcut⟩ := small_pair c hv hwv (T := T) rfl (by omega)
  have h3 : #(nbr V w) = 3 := by omega
  have hs : ({v,w} : Finset E) ⊆ V :=
    Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hwV)
  let W := V \ ({v,w} : Finset E)
  have hW : W ⊆ V := Finset.sdiff_subset
  have hr : finrank ℝ (Submodule.span ℝ (W : Set E)) + 1 ≤ d := by
    have h := star c hv
    rw [hw] at h
    exact h
  have hcW : #W + 2 = #V := by
    have h := Finset.card_sdiff_add_card_eq_card hs
    rw [Finset.card_pair hne] at h
    exact h
  have hcnt := c.count
  have hcard := c.card
  have hle : dn W ≤ 4 * (d - 1) + 0 := by
    have he : nbr V w \ {v,w} = (nbr V w).erase v := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        mem_nbr]
      tauto
    have h := dn_delete hs
    rw [Finset.sum_pair hne, Finset.sum_pair hne, he,
      Finset.card_erase_of_mem (nbr_symm hv hwv)] at h
    unfold W
    omega
  have hout : ∀ x ∈ V \ T, #(nbr V x) ≤ 2 := by
    intro x hx
    obtain ⟨hxV, hxT⟩ := Finset.mem_sdiff.mp hx
    have hxW : x ∈ W := by
      refine Finset.mem_sdiff.mpr ⟨hxV, fun h => hxT ?_⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · exact Finset.mem_union_right _ (nbr_symm hv hwv)
      · rw [Finset.mem_singleton.mp h]
        exact Finset.mem_union_left _ hwv
    have he : nbr W x = nbr V x := by
      ext y
      constructor
      · intro h
        exact mem_nbr.mpr ⟨hW (nbr_sub W x h), (mem_nbr.mp h).2⟩
      · intro h
        refine mem_nbr.mpr ⟨Finset.mem_sdiff.mpr ⟨nbr_sub V x h, fun hy => hxT ?_⟩,
          (mem_nbr.mp h).2⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Finset.mem_union_left _ (nbr_symm hxV h)
        · rw [Finset.mem_singleton.mp hy] at h
          exact Finset.mem_union_right _ (nbr_symm hxV h)
    have h := degree_upper (V := W) (fun y hy => c.unit y (hW hy))
      (fun y hy hn => c.neg y (hW hy) (hW hn))
      (d := d - 1) (by omega) (by omega) hle x hxW
    rw [he] at h
    omega
  have hsum := Finset.sum_le_sum (g := fun _ => 2) hout
  rw [Finset.sum_const, smul_eq_mul] at hsum
  have htot : (∑ x ∈ V \ T, #(nbr V x)) + (∑ x ∈ T, #(nbr V x)) = dn V :=
    Finset.sum_sdiff hsub
  have := Finset.card_sdiff_add_card_eq_card hsub
  omega

-- At most two vertices have degree above two. If the others formed an
-- independent set, deleting them alone would lose too many edges.
private theorem find_pair (c : Family V d) :
    ∃ v ∈ V, ∃ w ∈ nbr V v, #(nbr V v) = 2 ∧ #(nbr V w) = 2 := by
  have hc := c.card
  have he := c.count
  have hd : 3 ≤ d := by
    by_contra hn
    have := Nat.odd_iff.mp c.odd
    have hm : ∀ x ∈ V, #(nbr V x) ≤ 2 := by
      intro x _
      have h := Finset.card_le_card (nbr_sub V x)
      omega
    have h := Finset.sum_le_sum (g := fun _ => 2) hm
    change dn V ≤ ∑ _x ∈ V, (2 : ℕ) at h
    rw [Finset.sum_const, smul_eq_mul] at h
    omega
  let L := V.filter (fun v => #(nbr V v) = 2)
  have hL : L ⊆ V := Finset.filter_subset _ _
  have low : ∀ x ∈ L, #(nbr V x) = 2 := fun _ h => (Finset.mem_filter.mp h).2
  have high : ∀ x ∈ V \ L, 3 ≤ #(nbr V x) := by
    intro x hx
    obtain ⟨hxV, hxL⟩ := Finset.mem_sdiff.mp hx
    have hm := no_leaf c x hxV
    have hne : #(nbr V x) ≠ 2 := fun h => hxL (Finset.mem_filter.mpr ⟨hxV, h⟩)
    omega
  have hsum : #(V \ L) * 3 ≤ ∑ x ∈ V \ L, #(nbr V x) := by
    simpa only [smul_eq_mul] using Finset.card_nsmul_le_sum (V \ L) (fun x => #(nbr V x)) 3 high
  have htot : (∑ x ∈ V \ L, #(nbr V x)) + (∑ x ∈ L, #(nbr V x)) = dn V :=
    Finset.sum_sdiff hL
  rw [Finset.sum_const_nat low] at htot
  have hcard := Finset.card_sdiff_add_card_eq_card hL
  by_contra hn
  have hcut : ∀ x ∈ L, #(nbr V x \ L) = 2 := by
    intro x hx
    have hdis : Disjoint (nbr V x) L := by
      refine Finset.disjoint_left.mpr fun y hy hyL => ?_
      exact hn ⟨x, hL hx, y, hy, low x hx, low y hyL⟩
    rw [Finset.sdiff_eq_self_of_disjoint hdis, low x hx]
  have h := dn_delete hL
  rw [Finset.sum_const_nat low, Finset.sum_const_nat hcut] at h
  omega

end OddCore

open OddCore in
/-- In odd dimension d, a family of 2d distinct lines cannot have
exactly 2d + 1 nonorthogonal pairs. -/
theorem general_odd_core (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hneg : ∀ v ∈ V, -v ∉ V) (d : ℕ) (hd : Odd d)
    (hr : finrank ℝ (Submodule.span ℝ (V : Set E)) ≤ d)
    (hc : #V = 2 * d) (hdn : dn V = 4 * d + 2) : False := by
  induction V using Finset.strongInduction generalizing d with
  | H V ih =>
  have c : Family V d := ⟨hV, hneg, hd, hr, hc, hdn⟩
  obtain ⟨v, hv, w, hwv, hv2, hw2⟩ := find_pair c
  let T := nbr V v ∪ nbr V w
  have hT : T ⊆ V := Finset.union_subset (nbr_sub V v) (nbr_sub V w)
  have ht : #T ≤ #(nbr V v) + #(nbr V w) := Finset.card_union_le _ _
  obtain ⟨ht4, hdrop, hcut⟩ := small_pair c hv hwv (T := T) rfl (by omega)
  have hsum : #T * 2 ≤ ∑ x ∈ T, #(nbr V x) := by
    simpa only [smul_eq_mul] using Finset.card_nsmul_le_sum T (fun x => #(nbr V x)) 2
      (fun x hx => no_leaf c x (hT hx))
  have he := dn_delete hT
  have hcard := Finset.card_sdiff_add_card_eq_card hT
  have hodd : Odd (d - 2) := by
    have := Nat.odd_iff.mp hd
    rw [Nat.odd_iff]
    omega
  have hne : T.Nonempty := ⟨w, Finset.mem_union_left _ hwv⟩
  exact ih _ (Finset.sdiff_ssubset hT hne)
    (fun x hx => hV x (Finset.sdiff_subset hx))
    (fun x hx hn => hneg x (Finset.sdiff_subset hx) (Finset.sdiff_subset hn))
    (d - 2) hodd (by omega) (by omega) (by omega)

end Erdos1085
