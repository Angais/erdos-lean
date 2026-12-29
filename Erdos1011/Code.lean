import Erdos1011.Threshold

/-!
# Finite tests for the core data

Every tested adjacency is between two points of the small core. Testing
the color obstruction uses functions on that core and subsets of its
power set. There is no graph on an order supplied by a query in these
definitions.
-/

namespace Erdos1011

open SimpleGraph Finset

abbrev Bits (m : ℕ) := Fin m → Fin m → Bool
abbrev Family (m : ℕ) := Finset (Finset (Fin m))
abbrev Code (m : ℕ) :=
  Bits m × Family m × Family m × Finset (Fin m) × Finset (Fin m)

namespace Code
variable {m : ℕ}

/-- Only the strictly upper triangular entries matter. -/
def graph (e : Bits m) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ e (min i j) (max i j) = true
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, by rw [min_comm, max_comm]; exact h.2⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance (e : Bits m) : DecidableRel (graph e).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ e (min i j) (max i j) = true))

def row (x : Code m) : Row m := ⟨graph x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩

theorem onto (D : Row m) : ∃ x : Code m, row x = D := by
  classical
  let e : Bits m := fun i j => decide (D.core.Adj i j)
  have he : graph e = D.core := by
    ext i j
    change (i ≠ j ∧ decide (D.core.Adj (min i j) (max i j)) = true) ↔ _
    rw [decide_eq_true_eq]
    rcases le_total i j with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact ⟨And.right,fun a => ⟨a.ne,a⟩⟩
    · rw [min_eq_right h,max_eq_left h]
      exact ⟨fun a => a.2.symm,fun a => ⟨a.ne,a.symm⟩⟩
  exact ⟨(e,D.left,D.right,D.a,D.b),by simp [row, he]⟩

variable (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]

def triangleTest : Decidable (G.CliqueFree 3) := by
  apply decidable_of_iff (∀ i j k, G.Adj i j → G.Adj i k → ¬G.Adj j k)
  constructor
  · intro h s hs
    obtain ⟨i,j,k,a,b,c,_⟩ := is3Clique_iff.mp hs
    exact h i j k a b c
  · exact fun h _ _ _ a b => no_triangle h a b

def paintTest (k : ℕ) : Decidable (G.Colorable k) := by
  apply decidable_of_iff (∃ f : Fin m → Fin k, ∀ i j, G.Adj i j → f i ≠ f j)
  exact ⟨fun ⟨f,h⟩ => ⟨Coloring.mk f (fun {i j} => h i j)⟩,
    fun ⟨f⟩ => ⟨f,fun _ _ h => f.valid h⟩⟩

def exactTest (k : ℕ) : Decidable (G.chromaticNumber = ↑k) := by
  letI := paintTest G k
  letI := paintTest G (k-1)
  apply decidable_of_iff (G.Colorable k ∧ (0 < k → ¬G.Colorable (k-1)))
  rw [← chromaticNumber_le_iff_colorable]
  constructor
  · rintro ⟨a,b⟩
    refine le_antisymm a ?_
    by_cases h : 0 < k
    · exact (color_threshold h).mpr (b h)
    · simp [Nat.eq_zero_of_not_pos h]
  · exact fun h => ⟨h.le,fun a => (color_threshold a).mp h.ge⟩

def stableTest (L : Family m) : Decidable (∀ U ∈ L, Stable G U) := by
  unfold Stable
  infer_instance

def labelTest (A : Finset (Fin m)) : Decidable (Stable G A) := by
  unfold Stable
  infer_instance

/-- It suffices to assign each left label to one eligible cut. Decisions
for right labels are then independent. -/
def Single (k : ℕ) (X Y : Family m) : Prop :=
  ∃ (f : Fin m → Fin k) (p : ↥X → Fin k),
    (∀ i j, G.Adj i j → f i ≠ f j) ∧
    (∀ A : ↥X, ∀ a ∈ A.val, f a ≠ p A) ∧
    (∀ B ∈ Y, ∃ i, (∀ b ∈ B, f b ≠ i) ∧ ∀ A : ↥X, p A = i → ¬Disjoint A.val B)

omit [DecidableRel G.Adj] in
theorem single_iff (k : ℕ) (X Y : Family m) : Single G k X Y ↔ Passes k G X Y := by
  constructor
  · rintro ⟨f,p,hf,hl,hr⟩
    let U (i : Fin k) := (univ.filter fun A : ↥X => p A = i).image Subtype.val
    refine ⟨f,U,hf,?_,?_,?_⟩
    · intro i A ha
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      exact a.property
    · intro A hA
      exact ⟨p ⟨A,hA⟩,hl ⟨A,hA⟩,mem_image.mpr
        ⟨⟨A,hA⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
    · intro B hB
      obtain ⟨i,hi,hui⟩ := hr B hB
      refine ⟨i,hi,?_⟩
      intro A ha
      obtain ⟨a,h,rfl⟩ := mem_image.mp ha
      exact hui _ (mem_filter.mp h).2
  · rintro ⟨f,U,hf,_,hl,hr⟩
    choose p hp hu using fun A : ↥X => hl A.val A.property
    refine ⟨f,p,hf,hp,?_⟩
    intro B hB
    obtain ⟨i,hi,hui⟩ := hr B hB
    exact ⟨i,hi,fun A ha => hui _ (ha ▸ hu A)⟩

def passesTest (k : ℕ) (X Y : Family m) : Decidable (Passes k G X Y) := by
  refine @decidable_of_iff _ (Single G k X Y) (single_iff G k X Y) ?_
  unfold Single
  refine @Fintype.decidableExistsFintype _ _ (fun f => ?_) inferInstance
  refine @Fintype.decidableExistsFintype _ _ (fun p => ?_) inferInstance
  infer_instance

def minimalTest (k : ℕ) (X Y : Family m) : Decidable (MinimalHit k G X Y) := by
  letI : ∀ (P Q : Family m), Decidable (Passes k G P Q) := passesTest G k
  letI : Decidable (Hits k G X Y) := decidable_of_iff _ hits_iff.symm
  unfold MinimalHit
  infer_instance

def indicator (A B : Finset (Fin m)) : ℕ := if Disjoint A B then 1 else 0

theorem indicator_eq (A B : Finset (Fin m)) :
    indicator A B = flag (Disjoint A B) := by
  simp [indicator,flag]

def leftTest (A : Finset (Fin m)) (Y : Family m) : Decidable (Y.card ≤ gainL A Y) := by
  apply decidable_of_iff (Y.card ≤ A.card + ∑ B ∈ Y, indicator A B)
  simp only [indicator_eq, gainL]

def rightTest (X : Family m) (B : Finset (Fin m)) : Decidable (X.card ≤ gainR X B) := by
  apply decidable_of_iff (X.card ≤ B.card + ∑ A ∈ X, indicator A B)
  simp only [indicator_eq, gainR]

def test (r : ℕ) (x : Code m) : Decidable ((row x).valid r) := by
  letI := triangleTest (graph x.1)
  letI := exactTest (graph x.1) (r-2)
  letI := stableTest (graph x.1) x.2.1
  letI := stableTest (graph x.1) x.2.2.1
  letI := labelTest (graph x.1) x.2.2.2.1
  letI := labelTest (graph x.1) x.2.2.2.2
  letI := minimalTest (graph x.1) (r-1) x.2.1 x.2.2.1
  letI := leftTest x.2.2.2.1 x.2.2.1
  letI := rightTest x.2.1 x.2.2.2.2
  unfold Row.valid row
  dsimp only
  infer_instance

def edges : ℕ := G.edgeFinset.card

theorem edges_eq : edges G = G.edgeSet.ncard := by
  unfold edges
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

end Code
end Erdos1011
