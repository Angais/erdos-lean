/-
Adapted from Nicolas Fernando Martini, erdos-1183-sublattice-bounds,
Erdos1183/Rounds.lean, Apache-2.0. See NOTICE and LICENSE.
Changes by Angaisb_ with OpenAI Codex (GPT-6.3 Astra), December 2026.
Charge one duplicate per round directly in the stopping test.
Use the resulting 14/11 ratio per consumed coordinate and 72-bit masks.
Split a full chain by colour at the terminal pool to reduce the additive constant.
Establish an interval of exact sizes from the same colour class.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset

public import Erdos1183.Cert

public import Erdos1183.Ramsey

/-!
# The transfer: from a passing certificate tree to a lower bound for `f`

A certificate tree (`Erdos1183/Cert.lean`) speaks about *rank colourings*: every binary word has a
prefix whose two colour classes carry certified families.  An arbitrary colouring `c` of the
finite subsets of a ground set need not be a rank colouring, but Ramsey's theorem
(`Erdos1183/Ramsey.lean`) produces large point sets on which the colouring depends only on the
size.

**The rounds.**  Fix a certificate tree `tree` of depth `K`, a pool bound `N` with `need K K ≤ N`,
a base set `A` and a pool `Q` disjoint from it.  While the pool has at least `N` points: select
`K` points `S ⊆ Q` on which `Z ↦ c (A ∪ Z)` depends only on `|Z|`; read the rank word
`w i = c (A ∪ {first i points})`; let the tree find a good prefix of length `ℓ ≤ K + 1`; build the
two recipe families of that prefix on the first `ℓ - 1` points of `S` and glue them on top of `A`;
continue with the base `A ∪ {first ℓ - 1 points}` and the pool minus those points.  `Run` is the
result of such a run.

**The count.** A prefix of ℓ letters uses ℓ - 1 fresh points. Its two closed
families have at least 1 + 14(ℓ - 1)/11 members in total. When these are
combined with the next families, the only possible common set is the new base,
and it belongs to a single colour. Thus each additional round adds at least
14/11 members per fresh coordinate, after paying for the possible overlap.

For the residual pool of size q < N, partition a maximal chain into its two
colour classes. They contain q + 1 members in total. The net paired size is
therefore at least (14(n - q) + 11(q + 1))/11 ≥ (14(n + 1) - 3N)/11.
The larger colour class has at least half the total.
-/

@[expose] public section

open scoped Classical

namespace Erdos1183

section Transfer

variable {α : Type} [DecidableEq α]

/-! ### Three elementary helpers -/

omit [DecidableEq α] in
/-- **Enumeration.**  A set of `K > 0` points is the image of the first `K` naturals under a
function that is injective there. -/
theorem exists_enumeration (S : Finset α) (K : ℕ) (hS : S.card = K) (hK : 0 < K) :
    ∃ e : ℕ → α, (∀ j, j < K → e j ∈ S) ∧ (∀ i, i < K → ∀ j, j < K → e i = e j → i = j) ∧
      ∀ x ∈ S, ∃ k, k < K ∧ e k = x := by
  have hcard : Fintype.card ↥S = K := by simp [hS]
  let iso : ↥S ≃ Fin K := (Fintype.equivFin ↥S).trans (finCongr hcard)
  refine ⟨fun j => if h : j < K then ((iso.symm ⟨j, h⟩ : ↥S) : α) else ((iso.symm ⟨0, hK⟩ : ↥S) : α),
    ?_, ?_, ?_⟩
  · intro j hj
    simp only [dite_eq_left hj]
    exact (iso.symm ⟨j, hj⟩).2
  · intro i hi j hj h
    simp only [dite_eq_left hi, dite_eq_left hj] at h
    have h1 : (iso.symm ⟨i, hi⟩ : ↥S) = (iso.symm ⟨j, hj⟩ : ↥S) := Subtype.ext h
    exact congrArg Fin.val (iso.symm.injective h1)
  · intro x hx
    refine ⟨iso ⟨x, hx⟩, Fin.isLt _, ?_⟩
    simp only [dite_eq_left (Fin.isLt _)]
    exact congrArg (fun y : ↥S => (y : α)) (iso.symm_apply_apply ⟨x, hx⟩)

/-- The image of `range i` under a function injective on the first `K ≥ i` indices has `i`
elements. -/
theorem card_image_range_of_inj (e : ℕ → α) {K i : ℕ} (hi : i ≤ K)
    (hinj : ∀ a, a < K → ∀ b, b < K → e a = e b → a = b) :
    ((Finset.range i).image e).card = i := by
  rw [Finset.card_image_of_injOn ?_, Finset.card_range]
  intro a ha b hb h
  exact hinj a (lt_of_lt_of_le (Finset.mem_range.mp ha) hi)
    b (lt_of_lt_of_le (Finset.mem_range.mp hb) hi) h

/-- Images under a function that is injective on both sets commute with their intersection. -/
theorem image_inter_of_injOn (e : ℕ → α) {K : ℕ}
    (hinj : ∀ a, a < K → ∀ b, b < K → e a = e b → a = b) {Y Z : Finset ℕ}
    (hY : Y ⊆ Finset.range K) (hZ : Z ⊆ Finset.range K) :
    (Y ∩ Z).image e = (Y.image e) ∩ (Z.image e) := by
  ext x
  constructor
  · intro h
    obtain ⟨y, hyz, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy, hz⟩ := Finset.mem_inter.mp hyz
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨y, hy, rfl⟩, Finset.mem_image.mpr ⟨y, hz, rfl⟩⟩
  · intro h
    obtain ⟨hm1, hm2⟩ := Finset.mem_inter.mp h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm1
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hm2
    have hzy : z = y :=
      hinj z (Finset.mem_range.mp (hZ hz)) y (Finset.mem_range.mp (hY hy)) (hzx.trans hyx.symm)
    exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hzy ▸ hy, hz⟩, hzx⟩

/-! ### One round -/

/-- **The family of one colour in one round.**  `A` is the current base, `S` the selected set
(enumerated by `e`, injective on the first `K` indices), `w` the rank word, `ℓ` the length of a
good prefix, and `r`, `z` the recipe and the rank mask of the colour `b` at that prefix.  The
family is the recipe family of `r` on the mask `z` with the base glued below.  It is
union/intersection-closed; its members lie between `A` and the new base `A ∪ {first ℓ - 1 points}`,
have colour `b`; there are at least `sizeN r z` of them; and the new base can be a member only if
the last letter of the prefix has colour `b`. -/
theorem round_family_spec (c : Finset α → Bool) (A S : Finset α) (e : ℕ → α) (K : ℕ)
    (he_mem : ∀ j, j < K → e j ∈ S) (he_inj : ∀ i, i < K → ∀ j, j < K → e i = e j → i = j)
    (hAS : A ∩ S = ∅) (w : ℕ → Bool) (ℓ : ℕ) (b : Bool) (r : Recipe) (z : ℕ)
    (hℓ : 2 ≤ ℓ) (hℓK : ℓ - 1 ≤ K) (hz : z < 2 ^ 72)
    (hzmask : ∀ i : ℕ, i ∈ bits z ↔ (i < ℓ ∧ w i = b))
    (hword : ∀ Y : Finset α, Y ⊆ S → ∀ i, Y.card = i → i ≤ K → c (A ∪ Y) = w i) :
    UIClosed ((build r z).image fun Y : Finset ℕ => A ∪ Y.image e) ∧
    (∀ X : Finset α, X ∈ (build r z).image (fun Y : Finset ℕ => A ∪ Y.image e) →
      A ⊆ X ∧ X ⊆ A ∪ (Finset.range (ℓ - 1)).image e ∧ c X = b) ∧
    sizeN r z ≤ ((build r z).image fun Y : Finset ℕ => A ∪ Y.image e).card ∧
    (A ∪ (Finset.range (ℓ - 1)).image e ∈
        (build r z).image (fun Y : Finset ℕ => A ∪ Y.image e) → w (ℓ - 1) = b) := by
  classical
  -- every member of the recipe family: inside the first ℓ - 1 ranks, of the colour of its size
  have hmem : ∀ Y : Finset ℕ, Y ∈ build r z → Y ⊆ Finset.range (ℓ - 1) ∧ Y.card < ℓ ∧ w Y.card = b := by
    intro Y hY
    obtain ⟨-, hcard, hne, hsub, htop, -⟩ := recipe_spec r z hz
    have h1 := (hzmask Y.card).mp (hcard Y hY)
    refine ⟨?_, h1.1, h1.2⟩
    by_cases hb : (build r z).Nonempty
    · have h3 := (hzmask _).mp (htop (hne.mp hb))
      exact hsub Y hY |>.trans (Finset.range_subset_range.mpr (by omega))
    · exact absurd ⟨Y, hY⟩ hb
  have hK : ∀ Y : Finset ℕ, Y ∈ build r z → Y ⊆ Finset.range K := fun Y hY =>
    (hmem Y hY).1.trans (Finset.range_subset_range.mpr hℓK)
  have himg : ∀ Y : Finset ℕ, Y ∈ build r z → (Y.image e).card = Y.card ∧ Y.image e ⊆ S := by
    intro Y hY
    have hinj : Set.InjOn e (Y : Set ℕ) := fun a ha a' ha' h =>
      he_inj a (Finset.mem_range.mp (hK Y hY ha)) a' (Finset.mem_range.mp (hK Y hY ha')) h
    exact ⟨Finset.card_image_of_injOn hinj,
      Finset.image_subset_iff.mpr fun j hj => he_mem j (Finset.mem_range.mp (hK Y hY hj))⟩
  -- equal unions with the base: intersect with S (the base misses S)
  have hthrough : ∀ T1 : Finset α, T1 ⊆ S → ∀ T2 : Finset α, A ∪ T1 = A ∪ T2 → T1 = T2 ∩ S := by
    intro T1 hT1 T2 h
    have hnotA : ∀ a : α, a ∈ S → a ∉ A := by
      intro a ha hA
      exact Finset.mem_inter.mpr ⟨hA, ha⟩ |> fun hmem => (by rw [hAS] at hmem; exact Finset.notMem_empty a hmem)
    ext a
    constructor
    · intro ha
      have ha1 : a ∈ S := hT1 ha
      have ha2 : a ∈ A ∪ T2 := by
        rw [← h]
        exact Finset.mem_union_right _ ha
      rcases Finset.mem_union.mp ha2 with hA | hT
      · exact absurd hA (hnotA a ha1)
      · exact Finset.mem_inter.mpr ⟨hT, ha1⟩
    · intro hmem
      obtain ⟨hT, hS'⟩ := Finset.mem_inter.mp hmem
      have ha2 : a ∈ A ∪ T1 := by
        rw [h]
        exact Finset.mem_union_right _ hT
      rcases Finset.mem_union.mp ha2 with hA | hT1
      · exact absurd hA (hnotA a hS')
      · exact hT1
  have hEsub : (Finset.range (ℓ - 1)).image e ⊆ S :=
    Finset.image_subset_iff.mpr fun j hj => he_mem j (lt_of_lt_of_le (Finset.mem_range.mp hj) hℓK)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- closed under union and intersection
    intro X hX Y hY
    obtain ⟨Y1, hY1, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨Y2, hY2, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨hc, hi⟩ := (recipe_spec r z hz).1 hY1 hY2
    constructor
    · refine Finset.mem_image.mpr ⟨Y1 ∪ Y2, hc, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.image_union, Finset.mem_image]
      constructor
      · rintro (hA | (⟨a, ha1, rfl⟩ | ⟨a, ha2, rfl⟩))
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr ⟨a, ha1, rfl⟩)
        · exact Or.inr (Or.inr ⟨a, ha2, rfl⟩)
      · rintro ((hA | ⟨a, ha, rfl⟩) | (hA | ⟨a, ha, rfl⟩))
        · exact Or.inl hA
        · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
        · exact Or.inl hA
        · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
    · refine Finset.mem_image.mpr ⟨Y1 ∩ Y2, hi, ?_⟩
      rw [image_inter_of_injOn e he_inj (hK Y1 hY1) (hK Y2 hY2)]
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
  · -- members: above the base, inside the new base, of the right colour
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨hYr, -, hwc⟩ := hmem Y hY
    obtain ⟨hic, his⟩ := himg Y hY
    have hcard : Y.card ≤ K := by
      have h3 := Finset.card_le_card hYr
      rw [Finset.card_range] at h3
      omega
    refine ⟨Finset.subset_union_left,
      Finset.union_subset_union Finset.Subset.rfl
        (Finset.image_subset_iff.mpr fun j hj => Finset.mem_image.mpr ⟨j, hYr hj, rfl⟩), ?_⟩
    rw [hword _ his Y.card hic hcard]
    exact hwc
  · -- the certified size
    have hinj : Set.InjOn (fun Y : Finset ℕ => A ∪ Y.image e) (build r z) := by
      intro Y1 hY1 Y2 hY2 h
      have h1 : Y1.image e = Y2.image e :=
        (hthrough _ (himg Y1 hY1).2 _ h).trans (Finset.inter_eq_left.mpr (himg Y2 hY2).2)
      apply Finset.ext
      intro j
      constructor
      · intro hj
        have hj1 : e j ∈ Y1.image e := Finset.mem_image.mpr ⟨j, hj, rfl⟩
        rw [h1] at hj1
        obtain ⟨j', hmem', hj'j⟩ := Finset.mem_image.mp hj1
        have heq : j' = j :=
          he_inj j' (Finset.mem_range.mp (hK Y2 hY2 hmem')) j (Finset.mem_range.mp (hK Y1 hY1 hj)) hj'j
        exact heq ▸ hmem'
      · intro hj
        have hj2 : e j ∈ Y2.image e := Finset.mem_image.mpr ⟨j, hj, rfl⟩
        rw [← h1] at hj2
        obtain ⟨j', hmem', hj'j⟩ := Finset.mem_image.mp hj2
        have heq : j' = j :=
          he_inj j' (Finset.mem_range.mp (hK Y1 hY1 hmem')) j (Finset.mem_range.mp (hK Y2 hY2 hj)) hj'j
        exact heq ▸ hmem'
    rw [Finset.card_image_of_injOn hinj]
    exact (recipe_spec r z hz).2.2.2.2.2
  · -- the new base is a member only if the last letter of the prefix has colour b
    intro hA
    obtain ⟨Y, hY, hYe⟩ := Finset.mem_image.mp hA
    have h1 : Y.image e = (Finset.range (ℓ - 1)).image e :=
      (hthrough _ (himg Y hY).2 _ hYe).trans (Finset.inter_eq_left.mpr hEsub)
    have h2 : Y.card = ℓ - 1 := by
      rw [← (himg Y hY).1, h1, card_image_range_of_inj e hℓK he_inj]
    rw [← h2]
    exact (hmem Y hY).2.2

/-! ### The rounds -/

/-- A maximal chain from the current base to the full remaining ground set.
Splitting this chain by colour retains all residual coordinates. -/
theorem full_chain (A Q : Finset α) (hAQ : Disjoint A Q) :
    ∃ G : Finset (Finset α), G.card = Q.card + 1 ∧
      (∀ X ∈ G, A ⊆ X ∧ X ⊆ A ∪ Q) ∧
      ∀ X ∈ G, ∀ Y ∈ G, X ⊆ Y ∨ Y ⊆ X := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨{A}, by simp, by simp, by simp⟩
  | @insert x Q hx ih =>
    obtain ⟨G, hcard, hmem, hlin⟩ := ih (hAQ.mono Finset.Subset.rfl (Finset.subset_insert x Q))
    have hxA : x ∉ A := fun h =>
      Finset.disjoint_left.mp hAQ h (Finset.mem_insert_self x Q)
    let T := A ∪ insert x Q
    have hsub : A ∪ Q ⊆ T := Finset.union_subset_union Finset.Subset.rfl (Finset.subset_insert x Q)
    have htop : T ∉ G := by
      intro ht
      have hxT : x ∈ T := Finset.mem_union_right A (Finset.mem_insert_self x Q)
      exact (Finset.mem_union.mp ((hmem T ht).2 hxT)).elim hxA hx
    refine ⟨insert T G, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem htop, Finset.card_insert_of_notMem hx, hcard]
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | h
      · exact ⟨Finset.subset_union_left, Finset.Subset.rfl⟩
      · exact ⟨(hmem X h).1, (hmem X h).2.trans hsub⟩
    · intro X hX Y hY
      rcases Finset.mem_insert.mp hX with rfl | h <;> rcases Finset.mem_insert.mp hY with rfl | k
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inr ((hmem Y k).2.trans hsub)
      · exact Or.inl ((hmem X h).2.trans hsub)
      · exact hlin X h Y k

/-- A subfamily of a chain is a sublattice, even if the subfamily is empty. -/
theorem closed_of_chain {G H : Finset (Finset α)}
    (hlin : ∀ X ∈ G, ∀ Y ∈ G, X ⊆ Y ∨ Y ⊆ X) (h : H ⊆ G) :
    UIClosed H := by
  intro X hx Y hy
  rcases hlin X (h hx) Y (h hy) with hXY | hYX
  · rw [Finset.union_eq_right.mpr hXY, Finset.inter_eq_left.mpr hXY]
    exact ⟨hy, hx⟩
  · rw [Finset.union_eq_left.mpr hYX, Finset.inter_eq_right.mpr hYX]
    exact ⟨hx, hy⟩

/-- One round consumes `ℓ-1` points. It pays the entire merge loss and
preserves the affine inequality for the rest of the pool. -/
theorem rounds_arithmetic {N q t f0 f1 h0 h1 g0 i0 g1 i1 v0 v1 ℓ : ℕ}
    (hval : 14 * (ℓ - 1) + 11 ≤ 11 * (v0 + v1)) (hf0 : v0 ≤ f0) (hf1 : v1 ≤ f1)
    (hh : 14 * (t + 1) ≤ 11 * (h0 + h1) + 3 * N)
    (hg0 : g0 + i0 = f0 + h0) (hg1 : g1 + i1 = f1 + h1)
    (hjoint : i0 + i1 ≤ 1) (hq : t + (ℓ - 1) = q) :
    14 * (q + 1) ≤ 11 * (g0 + g1) + 3 * N := by omega

/-! ### Prescribed sublattice sizes -/

/-- Every nonterminal piece uses at most 71 coordinates. -/
def pieceBound : ℕ := 2 ^ 71

/-- Two sufficient conditions for attaining a target cardinality initial + r.
The first reserves a constant number of sets. The second permits spending
up to one whole piece per desired set and is useful for small targets. -/
def Room (r initial total : ℕ) : Prop :=
  initial + r + pieceBound * pieceBound ≤ total ∨ initial + pieceBound * r ≤ total

/-- Which exact sizes can be obtained when preceded by an arbitrary closed family? -/
def Flexible (F : Finset (Finset α)) : Prop :=
  ∀ (H : Finset (Finset α)), UIClosed H → (∀ X ∈ H, ∀ Y ∈ F, X ⊆ Y) →
    ∀ r : ℕ, Room r H.card (H ∪ F).card →
      ∃ T : Finset (Finset α), T ⊆ H ∪ F ∧ UIClosed T ∧ T.card = H.card + r

variable {G F : Finset (Finset α)}

theorem flexible_chain (lin : ∀ X ∈ G, ∀ Y ∈ G, X ⊆ Y ∨ Y ⊆ X) :
    Flexible G := by
  intro H hc hl r hr
  have hr' : r ≤ (G \ H).card := by
    have hu := Finset.card_sdiff_of_subset
      (show H ⊆ H ∪ G from Finset.subset_union_left)
    rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.empty_union] at hu
    unfold Room pieceBound at hr
    omega
  obtain ⟨K,hK,hcard⟩ := Finset.exists_subset_card_eq hr'
  have ks : K ⊆ G := hK.trans Finset.sdiff_subset
  have kd : Disjoint H K := Finset.disjoint_of_subset_right hK Finset.disjoint_sdiff
  refine ⟨H ∪ K, Finset.union_subset_union Finset.Subset.rfl ks,
    UIClosed_union_of_le hc (closed_of_chain lin ks) ?_, ?_⟩
  · exact fun X hx Y hy => hl X hx Y (ks hy)
  · rw [Finset.card_union_of_disjoint kd, hcard]

theorem room_whole {r i j k : ℕ} (h : Room r i k) (hij : i ≤ j) (hj : j ≤ i + r) :
    Room (i + r - j) j k := by
  unfold Room pieceBound at *
  omega

theorem room_one {r i j k : ℕ} (h : Room r i k) (hn : r > 0) (hr : r < pieceBound)
    (hj : k ≤ j + pieceBound - 1) : Room (r - 1) (i+1) j := by
  right
  unfold Room pieceBound at *
  omega

/-- Prepending a bounded closed piece preserves flexibility. If all its new
members fit, take them together and continue. Otherwise the remaining target
is smaller than the size bound. Take one new member and continue with the
second inequality in Room. -/
theorem flexible_prepend (hc : UIClosed F) (hf : F.card ≤ pieceBound) (hg : Flexible G)
    (hle : ∀ X ∈ F, ∀ Y ∈ G, X ⊆ Y) : Flexible (F ∪ G) := by
  intro H hH hlow r hr
  have hlof : ∀ X ∈ H, ∀ Y ∈ F, X ⊆ Y :=
    fun X hx Y hy => hlow X hx Y (Finset.mem_union_left _ hy)
  have hlo : ∀ X ∈ H ∪ F, ∀ Y ∈ G, X ⊆ Y := by
    intro X hx Y hy
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hlow X hx Y (Finset.mem_union_right _ hy)
    · exact hle X hx Y hy
  rw [← Finset.union_assoc] at hr ⊢
  by_cases h : (H ∪ F).card ≤ H.card + r
  · have hlo' := Finset.card_le_card (show H ⊆ H ∪ F from Finset.subset_union_left)
    obtain ⟨T,ht,hct,he⟩ :=
      hg (H ∪ F) (UIClosed_union_of_le hH hc hlof) hlo _ (room_whole hr hlo' h)
    exact ⟨T,ht,hct,by omega⟩
  by_cases hn : r = 0
  · exact ⟨H, Finset.subset_union_left.trans Finset.subset_union_left, hH, by omega⟩
  have c := Finset.card_union_le H F
  have small : r < pieceBound := by omega
  have hdiff : (F \ H).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro hsub
    rw [Finset.union_eq_left.mpr hsub] at h
    omega
  obtain ⟨X,hx⟩ := hdiff
  obtain ⟨xf,xh⟩ := Finset.mem_sdiff.mp hx
  let H' := insert X H
  have hs : H' ⊆ H ∪ F := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right _ xf, Finset.subset_union_left⟩
  have hsize : H'.card = H.card + 1 := Finset.card_insert_of_notMem xh
  have hclosed : UIClosed H' := by
    have sx : UIClosed ({X} : Finset (Finset α)) := by
      intro A ha B hb
      simp only [Finset.mem_singleton] at ha hb
      subst A B
      simp
    have he : H' = H ∪ {X} := by simp [H']
    rw [he]
    exact UIClosed_union_of_le hH sx
      (fun Z hz Y hy => by rw [Finset.mem_singleton.mp hy]; exact hlof Z hz X xf)
  have rem : (H ∪ F ∪ G).card ≤ (H' ∪ G).card + pieceBound - 1 := by
    have sub : H ∪ F ∪ G ⊆ H' ∪ G ∪ F.erase X := by
      intro Z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hz))
        · by_cases he : Z = X
          · subst Z
            exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he,hz⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
    have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem xf] at hcard
    have hxpos := Finset.card_pos.mpr (show F.Nonempty from ⟨X,xf⟩)
    omega
  have room : Room (r-1) H'.card (H' ∪ G).card := by
    rw [hsize]
    exact room_one hr (by omega) small rem
  obtain ⟨T,ht,hct,he⟩ :=
    hg H' hclosed (fun Z hz => hlo Z (hs hz)) _ room
  exact ⟨T, ht.trans (Finset.union_subset_union hs Finset.Subset.rfl), hct, by omega⟩

/-- Strip the common base to see that only the fresh coordinates count. -/
theorem small_piece (A S : Finset α) (hs : S.card ≤ 71)
    (h : ∀ X ∈ F, A ⊆ X ∧ X ⊆ A ∪ S) : F.card ≤ pieceBound := by
  have hsub : F ⊆ S.powerset.image (fun Y => A ∪ Y) := by
    intro X hx
    obtain ⟨hl,hu⟩ := h X hx
    refine Finset.mem_image.mpr ⟨X \ A, Finset.mem_powerset.mpr ?_,
      Finset.union_sdiff_of_subset hl⟩
    intro x hxin
    obtain ⟨hx',hna⟩ := Finset.mem_sdiff.mp hxin
    exact (Finset.mem_union.mp (hu hx')).resolve_left hna
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_powerset] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hs)

theorem flexible_sizes (G : Finset (Finset α)) (h : Flexible G) {m : ℕ}
    (hm : m + pieceBound * pieceBound ≤ G.card) :
    ∃ T : Finset (Finset α), T ⊆ G ∧ UIClosed T ∧ T.card = m := by
  have he : UIClosed (∅ : Finset (Finset α)) := by
    intro X hx
    simp at hx
  obtain ⟨T,hT,hc,hs⟩ := h ∅ he (by simp) m (Or.inl (by simpa using hm))
  exact ⟨T, by simpa using hT, hc, by simpa using hs⟩

/-- A run yields two families, one for each colour, in the interval from A to A ∪ Q. -/
structure Run (c : Finset α → Bool) (N : ℕ) (A Q : Finset α) (G0 G1 : Finset (Finset α)) : Prop where
  mem0 : ∀ X ∈ G0, A ⊆ X ∧ X ⊆ A ∪ Q
  mem1 : ∀ X ∈ G1, A ⊆ X ∧ X ⊆ A ∪ Q
  closed0 : UIClosed G0
  closed1 : UIClosed G1
  mono0 : ∀ X ∈ G0, c X = false
  mono1 : ∀ X ∈ G1, c X = true
  flex0 : Flexible G0
  flex1 : Flexible G1
  count : 14 * (Q.card + 1) ≤ 11 * (G0.card + G1.card) + 3 * N

/-- At the final pool of size q < N a full chain gives q + 1 members
across the two colours. This leaves an error of only 3N in the integer bound. -/
theorem terminal_run (c : Finset α → Bool) {A Q : Finset α} {N : ℕ}
    (hAQ : Disjoint A Q) (hQN : Q.card < N) : ∃ G0 G1, Run c N A Q G0 G1 := by
  obtain ⟨G, hcard, hmem, hlin⟩ := full_chain A Q hAQ
  let G0 := G.filter (fun X => c X = false)
  let G1 := G.filter (fun X => ¬ c X = false)
  have heq : G0.card + G1.card = G.card :=
    Finset.card_filter_add_card_filter_not (s := G) (fun X => c X = false)
  have hs0 : G0 ⊆ G := Finset.filter_subset _ _
  have hs1 : G1 ⊆ G := Finset.filter_subset _ _
  refine ⟨G0, G1, fun X h => hmem X (hs0 h), fun X h => hmem X (hs1 h),
    closed_of_chain hlin hs0, closed_of_chain hlin hs1, ?_, ?_,
    flexible_chain (fun X hx Y hy => hlin X (hs0 hx) Y (hs0 hy)),
    flexible_chain (fun X hx Y hy => hlin X (hs1 hx) Y (hs1 hy)), ?_⟩
  · intro X h
    exact (Finset.mem_filter.mp h).2
  · intro X h
    simpa using (Finset.mem_filter.mp h).2
  · omega

/-- **The rounds exist.**  For a passing certificate tree of depth `K` (at most `71`, so that the
masks of its prefixes fit in 72 bits), any base and any pool. -/
theorem rounds_exist (c : Finset α → Bool) (tree : Cert) (K : ℕ)
    (hok : ok 0 0 0 (Cert.node tree (mirror tree)) = true) (hdepth : depth tree ≤ K)
    (h71 : depth tree ≤ 71) (hK : 0 < K) (N : ℕ) (hN : need K K ≤ N) :
    ∀ (m : ℕ) (A Q : Finset α), Q.card = m → Disjoint A Q →
      ∃ G0 G1, Run c N A Q G0 G1 := by
  classical
  intro m
  refine Nat.strong_induction_on m fun m ih => ?_
  intro A Q hQ hAQ
  by_cases hQN : Q.card < N
  · exact terminal_run c hAQ hQN
  · -- one round
    have hNQ : N ≤ Q.card := by omega
    obtain ⟨S, hSQ, hScard, hspec⟩ :=
      select_rank_homogeneous K α (fun Z => c (A ∪ Z)) Q (hN.trans hNQ)
    obtain ⟨e, he_mem, he_inj, he_onto⟩ := exists_enumeration S K hScard hK
    have hE_sub : ∀ i, i ≤ K → (Finset.range i).image e ⊆ S := fun i hi =>
      Finset.image_subset_iff.mpr fun j hj => he_mem j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)
    have hE_card : ∀ i, i ≤ K → ((Finset.range i).image e).card = i := fun i hi =>
      card_image_range_of_inj e hi he_inj
    have hAS : A ∩ S = ∅ := by
      have hd := Finset.disjoint_left.mp (hAQ.mono Finset.Subset.rfl hSQ)
      refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ha
      exact hd h1 h2
    -- the rank word of the selected set
    have hword : ∀ Y : Finset α, Y ⊆ S → ∀ i, Y.card = i → i ≤ K →
        c (A ∪ Y) = c (A ∪ (Finset.range i).image e) := by
      intro Y hYS i hYi hi
      have h1 := hspec Y (Finset.mem_powerset.mpr hYS) ((Finset.range i).image e)
        (Finset.mem_powerset.mpr (hE_sub i hi)) (hYi.trans (hE_card i hi).symm)
      exact h1
    -- the good prefix
    obtain ⟨ℓ, r0, r1, h2ℓ, hℓK, hval⟩ :=
      cert_sound tree (fun i => c (A ∪ (Finset.range i).image e)) hok
    have hℓ1K : ℓ - 1 ≤ K := by omega
    have hℓ72 : ℓ ≤ 72 := by omega
    have h1ℓ : 1 ≤ ℓ - 1 := by omega
    have hz : ∀ b : Bool, maskOf (fun i => c (A ∪ (Finset.range i).image e)) ℓ b < 2 ^ 72 := by
      intro b
      exact lt_of_lt_of_le (maskOf_lt _ b ℓ) ((Nat.pow_le_pow_iff_right (by norm_num)).mpr hℓ72)
    -- the two families of the round
    obtain ⟨hF0c, hF0m, hF0s, hF0j⟩ :=
      round_family_spec c A S e K he_mem he_inj hAS _ ℓ false r0 _ h2ℓ hℓ1K (hz false)
        (fun i => mem_bits_maskOf hℓ72) hword
    obtain ⟨hF1c, hF1m, hF1s, hF1j⟩ :=
      round_family_spec c A S e K he_mem he_inj hAS _ ℓ true r1 _ h2ℓ hℓ1K (hz true)
        (fun i => mem_bits_maskOf hℓ72) hword
    -- the new base and the new pool
    have hES : (Finset.range (ℓ - 1)).image e ⊆ S := hE_sub (ℓ - 1) hℓ1K
    have hAS' : Disjoint (A ∪ (Finset.range (ℓ - 1)).image e)
        (Q \ (Finset.range (ℓ - 1)).image e) := by
      rw [Finset.disjoint_left]
      intro a ha haQ
      rcases Finset.mem_union.mp ha with ha | ha
      · exact (Finset.disjoint_left.mp hAQ) ha ((Finset.mem_sdiff.mp haQ).1)
      · exact (Finset.mem_sdiff.mp haQ).2 ha
    have hQ'card : (Q \ (Finset.range (ℓ - 1)).image e).card +
        ((Finset.range (ℓ - 1)).image e).card = Q.card :=
      Finset.card_sdiff_add_card_eq_card (hES.trans hSQ)
    have hm' : (Q \ (Finset.range (ℓ - 1)).image e).card < m := by
      rw [hE_card (ℓ - 1) hℓ1K, hQ] at hQ'card
      omega
    obtain ⟨H0, H1, hH0mem, hH1mem, hH0cl, hH1cl, hH0mono, hH1mono, hH0flex, hH1flex, hHcount⟩ :=
      ih _ hm' (A ∪ (Finset.range (ℓ - 1)).image e) (Q \ (Finset.range (ℓ - 1)).image e) rfl hAS'
    let U' := Q \ (Finset.range (ℓ - 1)).image e
    have hsplit : (Finset.range (ℓ - 1)).image e ∪ U' = Q :=
      Finset.union_sdiff_of_subset (hES.trans hSQ)
    -- the merge, for one colour
    have hmerge : ∀ (b : Bool) (F Hb : Finset (Finset α)),
        UIClosed F → (∀ X ∈ F, A ⊆ X ∧ X ⊆ A ∪ (Finset.range (ℓ - 1)).image e ∧ c X = b) →
        (∀ X ∈ Hb, A ∪ (Finset.range (ℓ - 1)).image e ⊆ X ∧
          X ⊆ (A ∪ (Finset.range (ℓ - 1)).image e) ∪ U') →
        UIClosed Hb → (∀ X ∈ Hb, c X = b) →
        (A ∪ (Finset.range (ℓ - 1)).image e ∈ F → c (A ∪ (Finset.range (ℓ - 1)).image e) = b) →
        UIClosed (F ∪ Hb) ∧
        (∀ X ∈ F ∪ Hb, A ⊆ X ∧ X ⊆ A ∪ ((Finset.range (ℓ - 1)).image e ∪ U')) ∧
        (∀ X ∈ F ∪ Hb, c X = b) ∧
        ((F ∪ Hb).card + (F ∩ Hb).card = F.card + Hb.card) ∧
        ((F ∩ Hb).card ≤ 1 ∧ ((F ∩ Hb).Nonempty → c (A ∪ (Finset.range (ℓ - 1)).image e) = b)) := by
      intro b F Hb hFc hFm hHm hHc hHmono hFj
      have hXe : ∀ X : Finset α, X ∈ F ∩ Hb → X = A ∪ (Finset.range (ℓ - 1)).image e := by
        intro X hX
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hX
        exact Finset.Subset.antisymm ((hFm X h1).2.1) ((hHm X h2).1)
      refine ⟨UIClosed_union_of_le hFc hHc
        (fun X hX Y hY => (hFm X hX).2.1.trans (hHm Y hY).1), ?_, ?_, Finset.card_union_add_card_inter F Hb,
        ⟨Finset.card_le_one.mpr fun X hX Y hY => hXe X hX |>.trans (hXe Y hY).symm, ?_⟩⟩
      · intro X hX
        rcases Finset.mem_union.mp hX with h | h
        · obtain ⟨h1, h2, -⟩ := hFm X h
          refine ⟨h1, fun x hx => ?_⟩
          rcases Finset.mem_union.mp (h2 hx) with hA | hE
          · exact Finset.mem_union_left _ hA
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hE)
        · obtain ⟨h1, h2⟩ := hHm X h
          refine ⟨Finset.Subset.trans Finset.subset_union_left h1, ?_⟩
          rw [← Finset.union_assoc]
          exact h2
      · intro X hX
        rcases Finset.mem_union.mp hX with h | h
        · exact (hFm X h).2.2
        · exact hHmono X h
      · rintro ⟨X, hX⟩
        obtain ⟨h1, -⟩ := Finset.mem_inter.mp hX
        exact hFj (hXe X hX ▸ h1)
    obtain ⟨hG0c, hG0m, hG0mono, hG0card, hG0le, hG0j⟩ :=
      hmerge false _ _ hF0c hF0m hH0mem hH0cl hH0mono (fun h => hF0j h)
    obtain ⟨hG1c, hG1m, hG1mono, hG1card, hG1le, hG1j⟩ :=
      hmerge true _ _ hF1c hF1m hH1mem hH1cl hH1mono (fun h => hF1j h)
    -- the shared member can occur for at most one colour
    have hjoint : ((build r0 (maskOf (fun i => c (A ∪ (Finset.range i).image e)) ℓ false)).image
          (fun Y : Finset ℕ => A ∪ Y.image e) ∩ H0).card +
        ((build r1 (maskOf (fun i => c (A ∪ (Finset.range i).image e)) ℓ true)).image
          (fun Y : Finset ℕ => A ∪ Y.image e) ∩ H1).card ≤ 1 := by
      by_contra hcon
      have h01 : ((build r0 (maskOf (fun i => c (A ∪ (Finset.range i).image e)) ℓ false)).image
          (fun Y : Finset ℕ => A ∪ Y.image e) ∩ H0).card = 1 := by omega
      have h11 : ((build r1 (maskOf (fun i => c (A ∪ (Finset.range i).image e)) ℓ true)).image
          (fun Y : Finset ℕ => A ∪ Y.image e) ∩ H1).card = 1 := by omega
      have h0ne : ((build r0 (maskOf (fun i => c (A ∪ (Finset.range i).image e)) ℓ false)).image
          (fun Y : Finset ℕ => A ∪ Y.image e) ∩ H0).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.card_empty] at h01
        exact absurd h01 (by decide)
      have h1ne : ((build r1 (maskOf (fun i => c (A ∪ (Finset.range i).image e)) ℓ true)).image
          (fun Y : Finset ℕ => A ∪ Y.image e) ∩ H1).Nonempty := by
        by_contra h1
        rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.card_empty] at h11
        exact absurd h11 (by decide)
      rw [hG0j h0ne] at hG1j
      exact Bool.noConfusion (hG1j h1ne)
    -- The smaller pool and this prefix partition the original pool.
    rw [hsplit] at hG0m hG1m
    have hw : ((Finset.range (ℓ - 1)).image e).card ≤ 71 := by
      rw [hE_card (ℓ - 1) hℓ1K]
      omega
    refine ⟨_, _, hG0m, hG1m, hG0c, hG1c, hG0mono, hG1mono, ?_, ?_, ?_⟩
    · refine flexible_prepend hF0c (small_piece A _ hw ?_) hH0flex ?_
      · exact fun X hx => ⟨(hF0m X hx).1, (hF0m X hx).2.1⟩
      · exact fun X hx Y hy => (hF0m X hx).2.1.trans (hH0mem Y hy).1
    · refine flexible_prepend hF1c (small_piece A _ hw ?_) hH1flex ?_
      · exact fun X hx => ⟨(hF1m X hx).1, (hF1m X hx).2.1⟩
      · exact fun X hx Y hy => (hF1m X hx).2.1.trans (hH1mem Y hy).1
    rw [hE_card (ℓ - 1) hℓ1K] at hQ'card
    exact rounds_arithmetic hval hF0s hF1s hHcount hG0card hG1card hjoint hQ'card

/-- **A big monochromatic closed family.**  From a pool of `Q.card` points: one colour has a
union/intersection-closed family of at least `7 / 11` per guaranteed consumed point. -/
theorem exists_flexible_family (c : Finset α → Bool) (tree : Cert)
    (hok : ok 0 0 0 (Cert.node tree (mirror tree)) = true) (h71 : depth tree ≤ 71)
    (Q : Finset α) :
    ∃ (b : Bool) (G : Finset (Finset α)), UIClosed G ∧ (∀ X ∈ G, c X = b) ∧ Flexible G ∧
      14 * (Q.card + 1) ≤ 22 * G.card + 3 * need (depth tree) (depth tree) := by
  classical
  have hK : 0 < depth tree := by
    obtain ⟨ℓ, -, -, h2, hℓ, -⟩ := cert_sound tree (fun _ => false) hok
    omega
  obtain ⟨G0, G1, -, -, h0cl, h1cl, h0mono, h1mono, h0flex, h1flex, hcount⟩ :=
    rounds_exist c tree (depth tree) hok (Nat.le_refl _) h71 hK _ (Nat.le_refl _) Q.card ∅ Q rfl
      (by simp)
  have hmax0 : G0.card ≤ max G0.card G1.card := le_max_left _ _
  have hmax1 : G1.card ≤ max G0.card G1.card := le_max_right _ _
  have h1 : 14 * (Q.card + 1) ≤ 22 * max G0.card G1.card + 3 * need (depth tree) (depth tree) := by
    omega
  by_cases h : G1.card ≤ G0.card
  · rw [Nat.max_eq_left h] at h1
    exact ⟨false, G0, h0cl, h0mono, h0flex, h1⟩
  · rw [Nat.max_eq_right (by omega)] at h1
    exact ⟨true, G1, h1cl, h1mono, h1flex, h1⟩

theorem exists_big_family (c : Finset α → Bool) (tree : Cert)
    (hok : ok 0 0 0 (Cert.node tree (mirror tree)) = true) (h71 : depth tree ≤ 71)
    (Q : Finset α) :
    ∃ (b : Bool) (G : Finset (Finset α)), UIClosed G ∧ (∀ X ∈ G, c X = b) ∧
      14 * (Q.card + 1) ≤ 22 * G.card + 3 * need (depth tree) (depth tree) := by
  obtain ⟨b,G,hc,hm,_,hl⟩ := exists_flexible_family c tree hok h71 Q
  exact ⟨b,G,hc,hm,hl⟩

end Transfer

end Erdos1183
