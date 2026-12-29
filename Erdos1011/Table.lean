import Erdos1011.Blocking

/-!
# An exact numerical entry for each minimal transversal and padding choice

The data in a row use only the m points of the core. The graph on n
vertices is used in the proof of attainment, not in the definition of
the test or the numerical value.
-/

namespace Erdos1011
open SimpleGraph Finset

structure Row (m : ℕ) where
  core : SimpleGraph (Fin m)
  left : Finset (Finset (Fin m))
  right : Finset (Finset (Fin m))
  a : Finset (Fin m)
  b : Finset (Fin m)

namespace Row

variable {m n r : ℕ}

/-- Only graphs with exactly r−2 colors occur in this test. -/
def valid (D : Row m) (r : ℕ) : Prop :=
  D.core.CliqueFree 3 ∧ D.core.chromaticNumber = ↑(r-2 : ℕ) ∧
  Stable D.core D.a ∧ Stable D.core D.b ∧
  Disjoint D.a D.b ∧ D.right.card ≤ gainL D.a D.right ∧ D.left.card ≤ gainR D.left D.b ∧
  (∀ U ∈ D.left, Stable D.core U) ∧
  (∀ V ∈ D.right, Stable D.core V) ∧
  MinimalHit (r-1) D.core D.left D.right

def width (D : Row m) : ℕ := m + D.left.card + D.right.card

/-- The maximum number of edges for this row and this order. A row is
used only at orders at least its width. -/
noncomputable def value (D : Row m) (n : ℕ) : ℕ :=
  baseCount D.core D.left D.right +
  peak (gainL D.a D.right) (gainR D.left D.b) 1 (n - D.width)

theorem attains (D : Row m) (hr : 0 < r) (hd : D.valid r) (hn : D.width ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ r ≤ G.chromaticNumber ∧
      G.edgeSet.ncard = D.value n := by
  classical
  rcases hd with ⟨ht,_,ha,hb,hdj,_,_,hl,hr',hp⟩
  obtain ⟨x,y,hxy,hp'⟩ := peak_attained (gainL D.a D.right) (gainR D.left D.b)
    1 (n-D.width) le_rfl
  let l := copies D.left D.a x
  let q := copies D.right D.b y
  let H := completed D.core l q
  have hc : H.CliqueFree 3 :=
    completed_free ht (copies_stable hl ha) (copies_stable hr' hb)
  have hchi : r ≤ H.chromaticNumber := by
    apply (color_threshold hr).mpr
    intro h
    exact hits_iff.mp hp.1 (passes_mono (passes_of_coloring h)
      (labels_le_copies _ _ _) (labels_le_copies _ _ _))
  have he : H.edgeSet.ncard = D.value n := by
    unfold H value l q
    rw [count_completed, count_copies, show flag (Disjoint D.a D.b) = 1 by simp [flag,hdj], hp']
  let e : Fin n ≃ (Fin m ⊕ (↥D.left ⊕ Fin x) ⊕ (↥D.right ⊕ Fin y)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_coe]
      unfold width at hn hxy
      omega)
  let G := H.comap e
  have iso : G ≃g H := Iso.comap e H
  refine ⟨G,?_,(chromaticNumber_congr iso).symm ▸ hchi,(ncard_iso iso).trans he⟩
  intro s hs
  obtain ⟨a,b,c,h1,h2,h3,_⟩ := is3Clique_iff.mp hs
  exact no_triangle hc (x := e a) (y := e b) (z := e c) h1 h2 h3

theorem upper {L R : Type} [Fintype L] [Fintype R]
    (F : SimpleGraph (Fin m)) (l : L → Finset (Fin m)) (q : R → Finset (Fin m))
    (hr : 0 < r) (hn : m + Fintype.card L + Fintype.card R = n)
    (ht : F.CliqueFree 3) (hc : F.chromaticNumber = ↑(r-2 : ℕ))
    (hl : (labels l).Nonempty) (hq : (labels q).Nonempty)
    (hsl : ∀ i, Stable F (l i)) (hsq : ∀ j, Stable F (q j))
    (hchi : r ≤ (completed F l q).chromaticNumber) :
    ∃ D : Row m, D.valid r ∧ D.width ≤ n ∧ total F l q ≤ D.value n := by
  have obs : ¬Passes (r-1) F (labels l) (labels q) :=
    fun hp => (color_threshold hr).mp hchi (coloring_of_passes hp)
  obtain ⟨X,hX,Y,hY,hmin⟩ := minimal_hit_exists obs
  have stL (A) (hA : A ∈ labels l) : Stable F A := by
    obtain ⟨i,rfl⟩ := mem_labels.mp hA
    exact hsl i
  have stR (B) (hB : B ∈ labels q) : Stable F B := by
    obtain ⟨j,rfl⟩ := mem_labels.mp hB
    exact hsq j
  obtain ⟨A,hA,B,hB,x,y,hx,hy,hu⟩ := compress F l q hl hq hX hY
  obtain ⟨U,V,hU,hV,hUV,h1,h2,hbest⟩ := normalize X Y (stL A hA) (stR B hB) x y
  let D : Row m := ⟨F,X,Y,U,V⟩
  have he : D.width + (x+y) = n := by
    change m + X.card + Y.card + (x+y) = n
    omega
  refine ⟨D,⟨ht,hc,hU,hV,hUV,h1,h2,fun _ h => stL _ (hX h),
    fun _ h => stR _ (hY h),hmin⟩,by omega,hu.trans ?_⟩
  rw [count_copies, value, show n - D.width = x+y by omega]
  exact Nat.add_le_add_left hbest _

end Row

/-- All scores, counting the extra edge that forces a triangle.
The cutoff is a bound on the number of core vertices, independent of the
sizes of the two outer color classes. -/
def scores (r n limit : ℕ) : Set ℕ :=
  {z | ∃ m ≤ limit, r*m ≤ (r-2)*n ∧ ∃ D : Row m,
    D.valid r ∧ D.width ≤ n ∧ z = D.value n + 1}

/-- Maximum over a finite table. The empty table gives zero. -/
noncomputable def envelope (r n limit : ℕ) := sSup (scores r n limit)

end Erdos1011
