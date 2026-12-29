import Erdos1011.Dense

/-!
A variant of Mycielski's construction. Extra independent vertices see a
chosen independent set in the original copy. Each apex sees these extra
vertices as well as all the usual shadow vertices.
-/

open SimpleGraph Finset

namespace Erdos1011

variable {V : Type} {t b k : ℕ}

def padAdj (F : SimpleGraph V) (A : Finset V) :
    (V ⊕ V ⊕ Fin t ⊕ Fin b) → (V ⊕ V ⊕ Fin t ⊕ Fin b) → Prop
  | .inl x, .inl y => F.Adj x y
  | .inl x, .inr (.inl y) => F.Adj x y
  | .inr (.inl x), .inl y => F.Adj x y
  | .inl x, .inr (.inr (.inl _)) => x ∈ A
  | .inr (.inr (.inl _)), .inl x => x ∈ A
  | .inr (.inl _), .inr (.inr (.inr _)) => True
  | .inr (.inr (.inr _)), .inr (.inl _) => True
  | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => True
  | .inr (.inr (.inr _)), .inr (.inr (.inl _)) => True
  | _, _ => False

def padded (F : SimpleGraph V) (A : Finset V) (t b : ℕ) :
    SimpleGraph (V ⊕ V ⊕ Fin t ⊕ Fin b) where
  Adj := padAdj F A
  symm.symm := by
    rintro (x | x | x | x) (y | y | y | y) <;>
      first | exact F.adj_symm | exact id
  loopless.irrefl := by
    rintro (x | x | x | x) <;> simp [padAdj]

lemma padded_free (F : SimpleGraph V) (A : Finset V)
    (ht : F.CliqueFree 3) (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) :
    (padded F A t b).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp hs
  have tri : ∀ x y z, F.Adj x y → F.Adj x z → F.Adj y z → False :=
    fun _ _ _ a b c ↦ ht _ (is3Clique_triple_iff.mpr ⟨a, b, c⟩)
  rcases x with x | x | x | x <;> rcases y with y | y | y | y <;>
    rcases z with z | z | z | z <;> simp [padded, padAdj] at hxy hxz hyz
  all_goals first
    | exact tri _ _ _ hxy hxz hyz
    | exact hi _ hxz _ hyz hxy
    | exact hi _ hxy _ hyz hxz
    | exact hi _ hxy _ hxz hyz

lemma padded_chromatic (F : SimpleGraph V) (A : Finset V)
    (hc : k ≤ F.chromaticNumber) (hb : 1 ≤ b) :
    ↑(k + 1 : ℕ) ≤ (padded F A t b).chromaticNumber := by
  apply le_chromaticNumber_iff_coloring.mpr
  intro m c
  by_contra! h
  have hm : m ≤ k := by omega
  let apex := c (.inr (.inr (.inr ⟨0, hb⟩)))
  let recolor (x : V) :=
    if c (.inl x) = apex then c (.inr (.inl x)) else c (.inl x)
  have old {x y : V} (hxy : F.Adj x y) : c (.inl x) ≠ c (.inl y) := c.valid hxy
  have proper : ∀ {x y}, F.Adj x y → recolor x ≠ recolor y := by
    intro x y hxy
    unfold recolor
    split_ifs with hx hy
    · exact (old hxy (hx.trans hy.symm)).elim
    · exact c.valid hxy
    · exact c.valid hxy
    · exact old hxy
  let d : F.Coloring (Fin m) := Coloring.mk recolor proper
  have hm' : m ≤ F.chromaticNumber := (Nat.cast_le.mpr hm).trans hc
  obtain ⟨x, hx⟩ := le_chromaticNumber_iff_forall_surjective.mp hm' d apex
  change recolor x = apex at hx
  unfold recolor at hx
  split_ifs at hx with hx'
  · exact c.valid (show (padded F A t b).Adj (.inr (.inl x))
      (.inr (.inr (.inr ⟨0, hb⟩))) from trivial) hx
  · exact hx' hx

private noncomputable def mark (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

private lemma twice_edges {W : Type} [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj] :
    2 * J.edgeSet.ncard = ∑ x, ∑ y, mark (J.Adj x y) := by
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet, ← sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ ↦ ?_
  have h : ∀ y, mark (J.Adj x y) = if J.Adj x y then 1 else 0 := by
    intro y
    by_cases hxy : J.Adj x y <;> simp [mark, hxy]
  simp_rw [h]
  rw [← sum_filter]
  simp [← neighborFinset_eq_filter]

lemma padded_edges [Fintype V] (F : SimpleGraph V) (A : Finset V) :
    3 * F.edgeSet.ncard + (Fintype.card V + t) * b + t * A.card ≤
       (padded F A t b).edgeSet.ncard := by
  classical
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [twice_edges]
  have he := twice_edges F
  have hA : (∑ x : V, mark (x ∈ A)) = A.card := by
    calc
      _ = ∑ x : V, if x ∈ A then 1 else 0 := by
        refine sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ A <;> simp [mark, hx]
      _ = A.card := by simp
  have h0 : mark False = 0 := by simp [mark]
  have h1 : mark True = 1 := by simp [mark]
  simp only [Fintype.sum_sum_type]
  simp [padded, padAdj, sum_add_distrib, h0, h1, hA, ← he, ← mul_sum]
  exact le_of_eq (by ring)

/-- There is a triangle-free graph of the larger order, with at least the
claimed number of edges and chromatic number at least one higher. -/
theorem padded_mycielski [Fintype V] {n t b k : ℕ} (F : SimpleGraph V)
    (ht : F.CliqueFree 3) (hc : k ≤ F.chromaticNumber)
    (A : Finset V) (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (hb : 1 ≤ b) (hn : Fintype.card V + (Fintype.card V + t) + b = n) :
    ∃ U : SimpleGraph (Fin n), U.CliqueFree 3 ∧ ↑(k + 1 : ℕ) ≤ U.chromaticNumber ∧
      3 * F.edgeSet.ncard + (Fintype.card V + t) * b + t * A.card ≤ U.edgeSet.ncard := by
  exact realise_on_fin (padded F A t b) (padded_free F A ht hi)
    (padded_chromatic F A hc hb) (padded_edges F A) (by simpa [add_assoc] using hn)

end Erdos1011
