import Erdos1085.BandCommon

/-!
# Propagation on a connected subcubic support

At a row with at most two remaining neighbours, recording all but one of
their coordinates determines the last. We keep at least two unrecorded
vertices for the final step, where independence of triples takes over.

This uses the component and kernel definitions of Moreno Ruiz's
Erdos1085.Components. The coordinate restriction argument below follows
the proof of comp_bound there.
-/

open scoped Finset
open Module (finrank)
namespace Erdos1085

set_option autoImplicit false
variable {ι : Type*} [Fintype ι]

namespace BandForce

/-- Coordinates in S determine a kernel vector supported on W. -/
def Determines (M : Matrix ι ι ℝ) (W S : Finset ι) : Prop :=
  ∀ x ∈ kerOn M W, (∀ s ∈ S, x s = 0) → x = 0

lemma dim_le {M : Matrix ι ι ℝ} {W S : Finset ι}
    (h : Determines M W S) : finrank ℝ (kerOn M W) ≤ #S := by
  let ρ : kerOn M W →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x s => (x : ι → ℝ) s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact h x x.2 fun s hs => congrFun hx ⟨s, hs⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

open Classical in
/-- Use one nonzero entry to save a coordinate when removing the
remaining support T of row i. This includes a possible diagonal pivot. -/
lemma pivot {M : Matrix ι ι ℝ} {W S T : Finset ι} {i j : ι}
    (hij : M i j ≠ 0) (hrow : ∀ b ∈ W, M i b ≠ 0 → b ∈ T)
    (hS : Determines M (W \ T) S) :
    Determines M W (S ∪ T.erase j) := by
  intro x hx hzero
  have vanish : ∀ b ∈ T, b ≠ j → x b = 0 :=
    fun b hb hne => hzero b (Finset.mem_union.mpr (.inr (Finset.mem_erase.mpr ⟨hne, hb⟩)))
  have hj : x j = 0 := by
    have hr := hx.1 i
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_] at hr
    · exact (mul_eq_zero.mp hr).resolve_left hij
    · intro b _ hne
      by_cases hw : b ∈ W
      · by_cases hm : M i b = 0
        · exact mul_eq_zero_of_left hm _
        · exact mul_eq_zero_of_right _ (vanish b (hrow b hw hm) hne)
      · exact mul_eq_zero_of_right _ (hx.2 b hw)
  refine hS x ⟨hx.1, ?_⟩ fun s hs => hzero s (Finset.mem_union.mpr (.inl hs))
  intro b hb
  by_cases hw : b ∈ W
  · have ht : b ∈ T := Classical.byContradiction fun ht => hb (Finset.mem_sdiff.mpr ⟨hw, ht⟩)
    by_cases h : b = j
    · exact h.symm ▸ hj
    · exact vanish b ht h
  · exact hx.2 b hw

open Classical in
lemma propagate {M : Matrix ι ι ℝ} (hsymm : ∀ i j, M i j = M j i)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (W : Finset ι) (hW : W ⊆ U) (hsize : 2 ≤ #W) (hne : (U \ W).Nonempty)
    (hnear : ∀ i ∈ U \ W, ∃ k ∈ U \ W, adjM M i k) :
    ∃ S, 2 * #S + 2 ≤ #W ∧ Determines M W S := by
  induction W using Finset.strongInduction with
  | H W ih =>
  by_cases hsmall : #W ≤ 3
  · exact ⟨∅, by simp [hsize], fun x hx _ => hshort W hsmall x hx.1 hx.2⟩
  -- A nonempty proper marked set cannot be closed in a component.
  obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ U \ W, ∃ j ∈ W, adjM M i j := by
    by_contra h
    have hc : Closed (adjM M) (U \ W) := by
      intro i hi j hij
      exact Finset.mem_sdiff.mpr ⟨hU.1 i (Finset.mem_sdiff.mp hi).1 j hij,
        fun hj => h ⟨i, hi, j, hj, hij⟩⟩
    have he := hU.2 _ Finset.sdiff_subset hne hc
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < #W by omega)
    exact (Finset.mem_sdiff.mp (he.symm ▸ hW hv : v ∈ U \ W)).2 hv
  obtain ⟨k, hk, hik⟩ := hnear i hi
  let T := W.filter (adjM M i)
  have hTW : T ⊆ W := Finset.filter_subset _ _
  have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, hij⟩
  have hc : #T ≤ 2 := by
    have hkT : k ∉ T := fun ht => (Finset.mem_sdiff.mp hk).2 (hTW ht)
    have hsub : insert k T ⊆ ({b : ι | adjM M i b} : Finset ι) := by
      intro b hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hik
      · exact (Finset.mem_filter.mp hb).2
    have ht := (Finset.card_le_card hsub).trans (hdegree i)
    rw [Finset.card_insert_of_notMem hkT] at ht
    omega
  have hmark : U \ W ⊆ U \ (W \ T) := by
    intro b hb
    obtain ⟨hbu, hbw⟩ := Finset.mem_sdiff.mp hb
    exact Finset.mem_sdiff.mpr ⟨hbu, fun h => hbw (Finset.mem_sdiff.mp h).1⟩
  have hnew : ∀ b ∈ U \ (W \ T), ∃ c ∈ U \ (W \ T), adjM M b c := by
    intro b hb
    obtain ⟨hbu, hbt⟩ := Finset.mem_sdiff.mp hb
    by_cases hbw : b ∈ W
    · have h : b ∈ T := Classical.byContradiction fun h => hbt (Finset.mem_sdiff.mpr ⟨hbw, h⟩)
      have hib := (Finset.mem_filter.mp h).2
      exact ⟨i, hmark hi, hib.1.symm, by rw [hsymm]; exact hib.2⟩
    · obtain ⟨c, hc, hbc⟩ := hnear b (Finset.mem_sdiff.mpr ⟨hbu, hbw⟩)
      exact ⟨c, hmark hc, hbc⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hTW
  obtain ⟨S, hcost, hS⟩ := ih _ (Finset.sdiff_ssubset hTW ⟨j, hjT⟩)
    (Finset.Subset.trans Finset.sdiff_subset hW) (by omega) (hne.mono hmark) hnew
  refine ⟨S ∪ T.erase j, ?_, pivot hij.2 ?_ hS⟩
  · have h := Finset.card_union_le S (T.erase j)
    rw [Finset.card_erase_of_mem hjT] at h
    have := Finset.card_pos.mpr (show T.Nonempty from ⟨j, hjT⟩)
    omega
  · intro b hb hm
    have hib : i ≠ b := fun he => (Finset.mem_sdiff.mp hi).2 (he.symm ▸ hb)
    exact Finset.mem_filter.mpr ⟨hb, hib, hm⟩

end BandForce

open BandForce

/-- The row equation forces a coordinate once every other nonzero
entry of the row is paired with a zero coordinate. -/
theorem band_force_entry {M : Matrix ι ι ℝ} {U : Finset ι}
    {x : ι → ℝ} (hx : x ∈ kerOn M U) {i j : ι}
    (hij : M i j ≠ 0) (hknown : ∀ b, b ≠ j → M i b ≠ 0 → x b = 0) : x j = 0 := by
  classical
  have hr := hx.1 i
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_] at hr
  · exact (mul_eq_zero.mp hr).resolve_left hij
  · intro b _ hne
    by_cases hm : M i b = 0
    · exact mul_eq_zero_of_left hm _
    · exact mul_eq_zero_of_right _ (hknown b hne hm)

/-- Start after a previously established propagation from S to A.
Each marked vertex must already have at least one marked neighbour. -/
theorem band_start_bound {M : Matrix ι ι ℝ} (hsymm : ∀ i j, M i j = M j i)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    {U : Finset ι} (hU : IsComp (adjM M) U)
    (A S : Finset ι) (hA : A ⊆ U) (hne : A.Nonempty) (hsize : #A + 2 ≤ #U)
    (hnear : ∀ i ∈ A, ∃ k ∈ A, adjM M i k)
    (hforce : ∀ x ∈ kerOn M U, (∀ i ∈ S, x i = 0) → ∀ i ∈ A, x i = 0) :
    2 * finrank ℝ (kerOn M U) + #A + 2 ≤ #U + 2 * #S := by
  classical
  have hcard := Finset.card_sdiff_add_card_eq_card hA
  obtain ⟨P, hcost, hP⟩ := propagate hsymm hdegree hshort hU (U \ A) Finset.sdiff_subset
    (by omega) (by rwa [Finset.sdiff_sdiff_eq_self hA])
    (by rwa [Finset.sdiff_sdiff_eq_self hA])
  have hd : Determines M U (P ∪ S) := by
    intro x hx hz
    have ha := hforce x hx (fun i hi => hz i (Finset.mem_union.mpr (.inr hi)))
    refine hP x ⟨hx.1, ?_⟩ fun i hi => hz i (Finset.mem_union.mpr (.inl hi))
    intro i hi
    by_cases hu : i ∈ U
    · exact ha i (Classical.byContradiction fun hn => hi (Finset.mem_sdiff.mpr ⟨hu, hn⟩))
    · exact hx.2 i hu
  have hk := (dim_le hd).trans (Finset.card_union_le P S)
  omega

/-- Recording all but three coordinates always suffices. -/
theorem band_small_bound {M : Matrix ι ι ℝ} (hshort : ShortFree M) (U : Finset ι) :
    finrank ℝ (kerOn M U) ≤ #U - 3 := by
  classical
  obtain ⟨S, hsub, hc⟩ := Finset.exists_subset_card_eq (Nat.sub_le #U 3)
  refine (dim_le (S := S) ?_).trans hc.le
  intro x hx hS
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  apply hshort (U \ S) (by omega) x hx.1
  intro i hi
  by_cases hu : i ∈ U
  · exact hS i (Classical.byContradiction fun hn => hi (Finset.mem_sdiff.mpr ⟨hu, hn⟩))
  · exact hx.2 i hu

open Classical in
/-- Start at a vertex of arbitrary degree. The first pivot removes
its entire closed neighbourhood and costs only its degree. -/
theorem band_vertex_bound {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    {U : Finset ι} (hU : IsComp (adjM M) U) (hsize : 6 ≤ #U)
    {v : ι} (hv : v ∈ U) :
    2 * finrank ℝ (kerOn M U) + 3 ≤ #U + #{j : ι | adjM M v j} := by
  let N : Finset ι := {j : ι | adjM M v j}
  let T := insert v N
  have hvT : v ∈ T := Finset.mem_insert_self _ _
  have hvn : v ∉ N := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hT : #T = #N + 1 := Finset.card_insert_of_notMem hvn
  have hN : #N ≤ 3 := hdegree v
  have hsub : T ⊆ U := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hv
    · exact hU.1 v hv i (Finset.mem_filter.mp hi).2
  have hneigh : ∃ w, adjM M v w := by
    by_contra h
    have hc : Closed (adjM M) {v} := by
      intro i hi j hij
      rw [Finset.mem_singleton.mp hi] at hij
      exact False.elim (h ⟨j, hij⟩)
    have he := hU.2 _ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v) hc
    have := congrArg Finset.card he
    rw [Finset.card_singleton] at this
    omega
  have hnear : ∀ i ∈ T, ∃ k ∈ T, adjM M i k := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · obtain ⟨w, hw⟩ := hneigh
      exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩), hw⟩
    · have hvi := (Finset.mem_filter.mp hi).2
      exact ⟨v, hvT, hvi.1.symm, by rw [hsymm]; exact hvi.2⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  obtain ⟨S, hcost, hS⟩ := propagate hsymm hdegree hshort hU (U \ T) Finset.sdiff_subset
    (by omega) (by rw [Finset.sdiff_sdiff_eq_self hsub]; exact ⟨v, hvT⟩)
    (by rwa [Finset.sdiff_sdiff_eq_self hsub])
  have hrow : ∀ b ∈ U, M v b ≠ 0 → b ∈ T := by
    intro b _ hb
    by_cases h : v = b
    · exact h ▸ hvT
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hb⟩)
  have hk := dim_le (pivot (show M v v ≠ 0 by rw [hdiag]; exact one_ne_zero) hrow hS)
  have hu := Finset.card_union_le S (T.erase v)
  rw [Finset.card_erase_of_mem hvT] at hu
  change 2 * finrank ℝ (kerOn M U) + 3 ≤ #U + #N
  omega

/-- On each connected component the kernel dimension is at most
half the number of vertices. -/
theorem band_comp_bound {M : Matrix ι ι ℝ}
    (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hdegree : SubcubicM M) (hshort : ShortFree M)
    {U : Finset ι} (hU : IsComp (adjM M) U) :
    2 * finrank ℝ (kerOn M U) ≤ #U := by
  by_cases h : 6 ≤ #U
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < #U by omega)
    have := band_vertex_bound hsymm hdiag hdegree hshort hU h hv
    have hd := hdegree v
    omega
  · have := band_small_bound hshort U
    omega

end Erdos1085
