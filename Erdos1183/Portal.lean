/-
A rank construction for problem 1183, using two distinguished blocks.
Developed for Angaisb_ with OpenAI Codex (GPT-6.3 Astra), December 2026.
-/
module

public import Mathlib.Data.Finset.Basic
public import Erdos1183.Basic
public import Erdos1183.CertCore

/-!
For each two-block recipe we construct a sublattice on any finite ground
set with the specified cardinality. The two distinguished blocks can be
added at the bottom and removed at the top. They need not be distinct.
At a join these operations allow the insertion of one additional member.
-/

@[expose] public section

namespace Erdos1183
namespace PortalProof

abbrev Points := Finset ℕ
abbrev Family := Finset Points

/-- Conditions preserved when adjoining a block and joining two families. -/
structure Model (d : PortalData) (U A B : Points) (F : Family) : Prop where
  closed : UIClosed F
  width : U.card = d.width
  bot : ∅ ∈ F
  top : U ∈ F
  sub : ∀ X ∈ F, X ⊆ U
  ranks : ∀ X ∈ F, d.ranks.testBit X.card = true
  count : d.count ≤ F.card
  firstSize : A.card = d.first
  lastSize : B.card = d.last
  firstInside : A ⊆ U
  lastInside : B ⊆ U
  firstPos : A.Nonempty
  lastPos : B.Nonempty
  separated : A = B ∨ Disjoint A B
  firstWhole : ∀ X ∈ F, A ⊆ X ∨ Disjoint A X
  lastWhole : ∀ X ∈ F, B ⊆ X ∨ Disjoint B X
  add : ∀ X ∈ F, X ∪ A ∈ F
  remove : ∀ X ∈ F, X \ B ∈ F

variable {u v : PortalData} {U V A B C D : Points} {F G : Family}

theorem bit_zero : (1 : ℕ).testBit 0 = true := by decide

theorem bit_left {x y i : ℕ} (h : x.testBit i = true) :
    (x ||| y).testBit i = true := by simp [Nat.testBit_or, h]

theorem bit_right {x y i : ℕ} (h : y.testBit i = true) :
    (x ||| y).testBit i = true := by simp [Nat.testBit_or, h]

theorem bit_shift {x i : ℕ} (d : ℕ) (h : x.testBit i = true) :
    (x <<< d).testBit (i + d) = true := by
  rw [Nat.testBit_shiftLeft]
  simp [h]

theorem bit_single (d : ℕ) : ((1 : ℕ) <<< d).testBit d = true := by
  simpa only [Nat.zero_add] using bit_shift d bit_zero

theorem Model.edge (hU : U.Nonempty) : Model (.edge U.card) U U U {∅, U} := by
  refine ⟨?_, rfl, by simp, by simp, ?_, ?_, ?_, rfl, rfl,
    Finset.Subset.rfl, Finset.Subset.rfl, hU, hU, Or.inl rfl, ?_, ?_, ?_, ?_⟩
  · intro X hX Y hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp
  · simp
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact bit_left bit_zero
    · exact bit_right (bit_single _)
  · rw [Finset.card_pair hU.ne_empty.symm]
    exact le_rfl
  · simp
  · simp
  · simp
  · simp

theorem excl (huv : Disjoint U V) (hx : A ⊆ U) (hy : B ⊆ V) : Disjoint A B :=
  Finset.disjoint_of_subset_left hx (Finset.disjoint_of_subset_right hy huv)

theorem no_cover (ha : A.Nonempty) (h : Disjoint A U) : ¬ A ⊆ U := by
  obtain ⟨a, ha⟩ := ha
  exact fun hs => Finset.disjoint_left.mp h ha (hs ha)

theorem minus_union (hd : Disjoint A U) : (U ∪ A) \ U = A := by
  rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.empty_union,
    Finset.sdiff_eq_self_of_disjoint hd]

def lift (U : Points) (G : Family) : Family := G.image (fun Y => U ∪ Y)

theorem mem_lift {X : Points} : X ∈ lift U G ↔ ∃ Y ∈ G, U ∪ Y = X := Finset.mem_image

theorem in_lift {X : Points} (U : Points) (hX : X ∈ G) : U ∪ X ∈ lift U G :=
  mem_lift.mpr ⟨X, hX, rfl⟩

theorem lift_card (h : ∀ Y ∈ G, Disjoint Y U) : (lift U G).card = G.card := by
  apply Finset.card_image_of_injOn
  intro X hx Y hy hxy
  change U ∪ X = U ∪ Y at hxy
  have he := congrArg (fun Z => Z \ U) hxy
  simpa only [minus_union (h X hx), minus_union (h Y hy)] using he

theorem lift_closed (U : Points) (hg : UIClosed G) : UIClosed (lift U G) := by
  intro X hx Y hy
  obtain ⟨X,hx₀,rfl⟩ := mem_lift.mp hx
  obtain ⟨Y,hy₀,rfl⟩ := mem_lift.mp hy
  constructor
  · refine mem_lift.mpr ⟨X ∪ Y, (hg hx₀ hy₀).1, ?_⟩
    ext x
    simp only [Finset.mem_union]
    grind
  · refine mem_lift.mpr ⟨X ∩ Y, (hg hx₀ hy₀).2, ?_⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    grind

theorem glue_closed (hF : UIClosed F) (hG : UIClosed G)
    (mixed : ∀ X ∈ F, ∀ Y ∈ G, X ∪ Y ∈ F ∪ G ∧ X ∩ Y ∈ F ∪ G) :
    UIClosed (F ∪ G) := by
  intro X hX Y hY
  rcases Finset.mem_union.mp hX with hx | hx <;>
      rcases Finset.mem_union.mp hY with hy | hy
  · exact ⟨Finset.mem_union_left _ (hF hx hy).1, Finset.mem_union_left _ (hF hx hy).2⟩
  · exact mixed _ hx _ hy
  · rw [Finset.union_comm X Y, Finset.inter_comm X Y]
    exact mixed _ hy _ hx
  · exact ⟨Finset.mem_union_right _ (hG hx hy).1, Finset.mem_union_right _ (hG hx hy).2⟩

theorem double_closed (hF : UIClosed F) (dis : ∀ X ∈ F, Disjoint X V) :
    UIClosed (F ∪ lift V F) := by
  apply glue_closed hF (lift_closed _ hF)
  intro X hx Y hy
  obtain ⟨Y,hy₀,rfl⟩ := mem_lift.mp hy
  constructor
  · rw [Finset.union_left_comm]
    exact Finset.mem_union_right _ (in_lift _ (hF hx hy₀).1)
  · have he : X ∩ (V ∪ Y) = X ∩ Y := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      have hd : x ∈ X → x ∉ V := fun h => Finset.disjoint_left.mp (dis _ hx) h
      grind
    rw [he]
    exact Finset.mem_union_left _ (hF hx hy₀).2

theorem Model.double (h : Model u U A B F) (hd : Disjoint U V) (hv : V.Nonempty) :
    Model (.double V.card u) (U ∪ V) V V (F ∪ lift V F) := by
  have dis : ∀ X ∈ F, Disjoint X V := fun X hx => Finset.disjoint_of_subset_left (h.sub X hx) hd
  refine ⟨double_closed h.closed dis, ?_, Finset.mem_union_left _ h.bot, ?_, ?_, ?_, ?_,
    rfl, rfl, Finset.subset_union_right, Finset.subset_union_right, hv, hv, Or.inl rfl, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd, h.width]; rfl
  · rw [Finset.union_comm U V]
    exact Finset.mem_union_right _ (in_lift _ h.top)
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (h.sub X hx).trans Finset.subset_union_left
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      exact Finset.union_subset Finset.subset_union_right
        ((h.sub _ hy).trans Finset.subset_union_left)
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact bit_left (h.ranks _ hx)
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      rw [Finset.union_comm V Y, Finset.card_union_of_disjoint (dis _ hy)]
      exact bit_right (bit_shift _ (h.ranks _ hy))
  · have hdj : Disjoint F (lift V F) := by
      refine Finset.disjoint_left.mpr ?_
      intro X hx hy
      obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hy
      exact no_cover hv (dis _ hx).symm Finset.subset_union_left
    rw [Finset.card_union_of_disjoint hdj, lift_card dis]
    change 2 * u.count ≤ _
    rw [Nat.two_mul]
    exact Nat.add_le_add h.count h.count
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inr (dis _ hx).symm
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      exact Or.inl Finset.subset_union_left
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inr (dis _ hx).symm
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      exact Or.inl Finset.subset_union_left
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [Finset.union_comm X V]
      exact Finset.mem_union_right _ (in_lift _ hx)
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      rw [Finset.union_eq_left.mpr Finset.subset_union_left]
      exact Finset.mem_union_right _ (in_lift _ hy)
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [Finset.sdiff_eq_self_of_disjoint (dis _ hx)]
      exact Finset.mem_union_left _ hx
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      rw [minus_union (dis _ hy)]
      exact Finset.mem_union_left _ hy

/-- The two families meet in exactly the shared endpoint. -/
theorem join_inter (h : Model u U A B F) (k : Model v V C D G) :
    F ∩ lift U G = {U} := by
  ext X
  rw [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨Y,_,rfl⟩ := mem_lift.mp hy
    exact Finset.Subset.antisymm (h.sub _ hx) Finset.subset_union_left
  · rintro rfl
    exact ⟨h.top, mem_lift.mpr ⟨∅,k.bot,Finset.union_empty _⟩⟩

theorem Model.joinPlain (h : Model u U A B F) (k : Model v V C D G)
    (hd : Disjoint U V) :
    Model (.join false u v) (U ∪ V) A D (F ∪ lift U G) := by
  have dis : ∀ Y ∈ G, Disjoint Y U := fun _ hy => Finset.disjoint_of_subset_left (k.sub _ hy) hd.symm
  have hdu := Finset.disjoint_of_subset_left k.lastInside hd.symm
  refine ⟨?_, ?_, Finset.mem_union_left _ h.bot, Finset.mem_union_right _ (in_lift _ k.top),
    ?_, ?_, ?_, h.firstSize, k.lastSize, h.firstInside.trans Finset.subset_union_left,
    k.lastInside.trans Finset.subset_union_right, h.firstPos, k.lastPos,
    Or.inr (excl hd h.firstInside k.lastInside), ?_, ?_, ?_, ?_⟩
  · apply glue_closed h.closed (lift_closed _ k.closed)
    intro X hx Y hy
    obtain ⟨Z,hz,rfl⟩ := mem_lift.mp hy
    have hle : X ⊆ U ∪ Z := (h.sub _ hx).trans Finset.subset_union_left
    rw [Finset.union_eq_right.mpr hle, Finset.inter_eq_left.mpr hle]
    exact ⟨Finset.mem_union_right _ (in_lift _ hz), Finset.mem_union_left _ hx⟩
  · rw [Finset.card_union_of_disjoint hd, h.width, k.width]; rfl
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (h.sub _ hx).trans Finset.subset_union_left
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      exact Finset.union_subset Finset.subset_union_left
        ((k.sub _ hy).trans Finset.subset_union_right)
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact bit_left (bit_left (h.ranks _ hx))
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      rw [Finset.union_comm U Y, Finset.card_union_of_disjoint (dis _ hy), h.width]
      exact bit_left (bit_right (bit_shift _ (k.ranks _ hy)))
  · have hc := Finset.card_union_add_card_inter F (lift U G)
    rw [join_inter h k, Finset.card_singleton, lift_card dis] at hc
    change u.count + v.count - 1 + 0 ≤ _
    have := h.count
    have := k.count
    omega
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact h.firstWhole _ hx
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      exact Or.inl (h.firstInside.trans Finset.subset_union_left)
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inr (Finset.disjoint_of_subset_right (h.sub _ hx) hdu)
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      rcases k.lastWhole _ hy with hs | hs
      · exact Or.inl (hs.trans Finset.subset_union_right)
      · exact Or.inr (Finset.disjoint_union_right.mpr ⟨hdu,hs⟩)
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (h.add _ hx)
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      rw [Finset.union_eq_left.mpr (h.firstInside.trans (Finset.subset_union_left (s₂ := Y)))]
      exact Finset.mem_union_right _ (in_lift _ hy)
  · intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_of_subset_right (h.sub _ hx) hdu).symm]
      exact Finset.mem_union_left _ hx
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdu.symm]
      exact Finset.mem_union_right _ (in_lift _ (k.remove _ hy))

/-- The new member omits the last block of the left piece and includes
the first block of the right piece. -/
def cross (U B C : Points) : Points := U \ B ∪ C

theorem cross_new (h : Model u U A B F) (k : Model v V C D G)
    (hd : Disjoint U V) : cross U B C ∉ F ∪ lift U G := by
  intro he
  rcases Finset.mem_union.mp he with he | he
  · have hcu := Finset.disjoint_of_subset_left k.firstInside hd.symm
    exact no_cover k.firstPos hcu (Finset.subset_union_right.trans (h.sub _ he))
  · have he' : U ⊆ cross U B C := by
      obtain ⟨X,_,hx⟩ := mem_lift.mp he
      rw [← hx]
      exact Finset.subset_union_left
    have hbe : Disjoint B (cross U B C) :=
      Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, excl hd h.lastInside k.firstInside⟩
    exact no_cover h.lastPos hbe (h.lastInside.trans he')

theorem cross_card (h : Model u U A B F) (k : Model v V C D G) (hd : Disjoint U V) :
    (cross U B C).card = u.width - u.last + v.first := by
  have hdis : Disjoint (U \ B) C := excl hd Finset.sdiff_subset k.firstInside
  rw [cross, Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset h.lastInside,
    h.width, h.lastSize, k.firstSize]

/-- Closure against a member of the left piece uses its last block. -/
theorem cross_left (h : Model u U A B F) (k : Model v V C D G)
    (hd : Disjoint U V) (X : Points) (hx : X ∈ F) :
    X ∪ cross U B C ∈ insert (cross U B C) (F ∪ lift U G) ∧
    X ∩ cross U B C ∈ insert (cross U B C) (F ∪ lift U G) := by
  have hxu := h.sub _ hx
  have hxc := excl hd hxu k.firstInside
  constructor
  · rcases h.lastWhole X hx with hs | hs
    · have he : X ∪ cross U B C = U ∪ C := by
        ext t
        have h1 : t ∈ X → t ∈ U := fun ht => hxu ht
        have h2 : t ∈ B → t ∈ X := fun ht => hs ht
        simp only [cross, Finset.mem_union, Finset.mem_sdiff]
        grind
      have hc : C ∈ G := by simpa using k.add ∅ k.bot
      rw [he]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (in_lift _ hc))
    · have hsub : X ⊆ U \ B := fun _ ht =>
        Finset.mem_sdiff.mpr ⟨hxu ht, Finset.disjoint_left.mp hs.symm ht⟩
      have hx' : X ⊆ cross U B C := hsub.trans Finset.subset_union_left
      rw [Finset.union_eq_right.mpr hx']
      exact Finset.mem_insert_self _ _
  · have he : X ∩ cross U B C = X \ B := by
      ext t
      have h1 : t ∈ X → t ∈ U := fun ht => hxu ht
      have h2 : t ∈ X → t ∉ C := fun ht => Finset.disjoint_left.mp hxc ht
      simp only [cross, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      grind
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (h.remove X hx))

/-- Closure against a member of the right piece uses its first block. -/
theorem cross_right (h : Model u U A B F) (k : Model v V C D G)
    (hd : Disjoint U V) (Y : Points) (hy : Y ∈ G) :
    (U ∪ Y) ∪ cross U B C ∈ insert (cross U B C) (F ∪ lift U G) ∧
    (U ∪ Y) ∩ cross U B C ∈ insert (cross U B C) (F ∪ lift U G) := by
  constructor
  · have he : (U ∪ Y) ∪ cross U B C = U ∪ (Y ∪ C) := by
      ext t
      simp only [cross, Finset.mem_union, Finset.mem_sdiff]
      grind
    rw [he]
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (in_lift U (k.add Y hy)))
  · rcases k.firstWhole Y hy with hs | hs
    · have hic : cross U B C ⊆ U ∪ Y :=
        Finset.union_subset_union Finset.sdiff_subset hs
      rw [Finset.inter_eq_right.mpr hic]
      exact Finset.mem_insert_self _ _
    · have he : (U ∪ Y) ∩ cross U B C = U \ B := by
        ext t
        have h1 : t ∈ C → t ∉ U := fun ht =>
          Finset.disjoint_left.mp hd.symm (k.firstInside ht)
        have h2 : t ∈ C → t ∉ Y := fun ht => Finset.disjoint_left.mp hs ht
        simp only [cross, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        grind
      rw [he]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (h.remove U h.top))

theorem closed_insert {E : Points} (h : UIClosed F)
    (hm : ∀ X ∈ F, X ∪ E ∈ insert E F ∧ X ∩ E ∈ insert E F) :
    UIClosed (insert E F) := by
  intro X hx Y hy
  rcases Finset.mem_insert.mp hx with rfl | hxm <;>
      rcases Finset.mem_insert.mp hy with rfl | hym
  · simp
  · rw [Finset.union_comm, Finset.inter_comm]
    exact hm _ hym
  · exact hm _ hxm
  · exact ⟨Finset.mem_insert_of_mem (h hxm hym).1, Finset.mem_insert_of_mem (h hxm hym).2⟩

theorem Model.joinCross (h : Model u U A B F) (k : Model v V C D G)
    (hd : Disjoint U V) :
    Model (.join true u v) (U ∪ V) A D (insert (cross U B C) (F ∪ lift U G)) := by
  have t := h.joinPlain k hd
  have hcu := Finset.disjoint_of_subset_left k.firstInside hd.symm
  have hdu := Finset.disjoint_of_subset_left k.lastInside hd.symm
  refine ⟨?_, t.width, Finset.mem_insert_of_mem t.bot, Finset.mem_insert_of_mem t.top,
    ?_, ?_, ?_, t.firstSize, t.lastSize, t.firstInside, t.lastInside,
    t.firstPos, t.lastPos, t.separated, ?_, ?_, ?_, ?_⟩
  · apply closed_insert t.closed
    intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact cross_left h k hd _ hx
    · obtain ⟨Y,hy,rfl⟩ := mem_lift.mp hx
      exact cross_right h k hd _ hy
  · intro X hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.union_subset_union Finset.sdiff_subset k.firstInside
    · exact t.sub _ hx
  · intro X hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [cross_card h k hd]
      exact bit_right (bit_single _)
    · have hx' := t.ranks _ hx
      simp only [PortalData.join, Bool.false_eq_true, ite_false, Nat.or_zero] at hx'
      exact bit_left hx'
  · rw [Finset.card_insert_of_notMem (cross_new h k hd)]
    exact Nat.add_le_add_right t.count 1
  · intro X hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases h.separated with he | he
      · rw [he]
        exact Or.inr (Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_sdiff, excl hd h.lastInside k.firstInside⟩)
      · have hais : A ⊆ U \ B := fun _ ht =>
          Finset.mem_sdiff.mpr ⟨h.firstInside ht, Finset.disjoint_left.mp he ht⟩
        exact Or.inl (hais.trans Finset.subset_union_left)
    · exact t.firstWhole _ hx
  · intro X hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases k.separated with he | he
      · rw [← he]
        exact Or.inl Finset.subset_union_right
      · exact Or.inr (Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hdu, he.symm⟩)
    · exact t.lastWhole _ hx
  · intro X hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases h.separated with he | he
      · have heq : cross U B C ∪ A = U ∪ C := by
          rw [he, cross, Finset.union_right_comm, Finset.sdiff_union_of_subset h.lastInside]
        have hc : C ∈ G := by simpa using k.add ∅ k.bot
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (in_lift _ hc))
      · have hais : A ⊆ U \ B := fun _ ht =>
          Finset.mem_sdiff.mpr ⟨h.firstInside ht, Finset.disjoint_left.mp he ht⟩
        have hsub : A ⊆ cross U B C := hais.trans Finset.subset_union_left
        rw [Finset.union_eq_left.mpr hsub]
        exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (t.add _ hx)
  · intro X hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases k.separated with he | he
      · have heq : cross U B C \ D = U \ B := by
          rw [← he, cross, Finset.union_comm]
          exact minus_union (Finset.disjoint_of_subset_right Finset.sdiff_subset hcu).symm
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (h.remove _ h.top))
      · have hdis : Disjoint D (cross U B C) := Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hdu, he.symm⟩
        rw [Finset.sdiff_eq_self_of_disjoint hdis.symm]
        exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (t.remove _ hx)

theorem split_ground (W : Points) (a b : ℕ) (hw : W.card = a + b) :
    ∃ U V : Points, U.card = a ∧ V.card = b ∧ Disjoint U V ∧ W = U ∪ V := by
  obtain ⟨U,hu,hc⟩ := Finset.exists_subset_card_eq (s := W) (n := a) (by omega)
  refine ⟨U,W \ U,hc,?_,Finset.disjoint_sdiff,(Finset.union_sdiff_of_subset hu).symm⟩
  rw [Finset.card_sdiff_of_subset hu, hw, hc]
  omega

theorem realization (p : Portal) (W : Points) (hw : W.card = p.info.width) :
    ∃ A B F, Model p.info W A B F := by
  induction p generalizing W with
  | edge w =>
    change W.card = w + 1 at hw
    have hpos : W.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨W,W,{∅,W},?_⟩
    rw [Portal.info, ← hw]
    exact Model.edge hpos
  | double w p ih =>
    change W.card = p.info.width + (w+1) at hw
    obtain ⟨U,V,hu,hv,hd,rfl⟩ := split_ground W _ _ hw
    obtain ⟨A,B,F,h⟩ := ih _ hu
    have hpos : V.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨V,V,F ∪ lift V F,?_⟩
    rw [Portal.info, ← hv]
    exact h.double hd hpos
  | join swap l r ihl ihr =>
    change W.card = l.info.width + r.info.width at hw
    obtain ⟨U,V,hu,hv,hd,rfl⟩ := split_ground W _ _ hw
    obtain ⟨A,B,F,h⟩ := ihl _ hu
    obtain ⟨C,D,G,k⟩ := ihr _ hv
    cases swap
    · exact ⟨A,D,_,h.joinPlain k hd⟩
    · exact ⟨A,D,_,h.joinCross k hd⟩

end PortalProof

/-- Each arithmetic summary is backed by a concrete closed family. -/
theorem portal_exists (p : Portal) (U : Finset ℕ) (hU : U.card = p.info.width) :
    ∃ F : Finset (Finset ℕ), UIClosed F ∧ U ∈ F ∧ (∀ X ∈ F, X ⊆ U) ∧
      (∀ X ∈ F, p.info.ranks.testBit X.card = true) ∧ p.info.count ≤ F.card := by
  obtain ⟨_,_,F,h⟩ := PortalProof.realization p U hU
  exact ⟨F,h.closed,h.top,h.sub,h.ranks,h.count⟩

end Erdos1183
