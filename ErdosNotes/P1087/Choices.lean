import ErdosNotes.P1087.SamplingDefs
import ErdosNotes.P1087.LinesPlanes
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# From a fixed distance pattern to an orthogonality graph

This formalizes the geometric reduction of Daniel Seijo,
[Three-point sets and direction spaces, Lemma 3](https://github.com/palmentropyc/erdos-1087/blob/4fd74d1/PROOF.md).
If every transversal has the same distance equalities, every repeated
distance forces a fork or a matching in the direction graph.
-/

set_option autoImplicit false

namespace D9
open Module
open scoped RealInnerProductSpace
noncomputable section

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Difference vectors with a common base point. -/
private def dirs (A : Fin 3 → E) (i : Fin 2) : E := A i.succ - A 0

private def direction (A : Fin 3 → E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (dirs A))

/-- The equation of a sphere relative to a point on it. -/
private theorem sphere_eq {x y z : E} (h : dist x y = dist x z) :
    2 * ⟪x - z, y - z⟫ = ⟪y - z, y - z⟫ := by
  have he : ‖(x - z) - (y - z)‖ ^ 2 = ‖x - z‖ ^ 2 := by
    rw [← dist_eq_norm, dist_sub_right, h, dist_eq_norm]
  rw [norm_sub_sq_real] at he
  rw [real_inner_self_eq_norm_sq]
  linarith only [he]

/-- Three distinct points on a sphere are noncollinear. -/
private theorem sphere_plane {A : Fin 3 → E} {x : E} (hinj : Function.Injective A)
    (h : ∀ i, dist x (A i) = dist x (A 0)) :
    finrank ℝ (direction A) = 2 := by
  have nz (i : Fin 2) : dirs A i ≠ 0 :=
    sub_ne_zero.mpr (hinj.ne (Fin.succ_ne_zero i))
  have hs (i : Fin 2) : 2 * ⟪x - A 0, dirs A i⟫ = ⟪dirs A i, dirs A i⟫ :=
    sphere_eq (h i.succ)
  have lin : LinearIndependent ℝ (dirs A) := by
    refine linearIndependent_fin2.mpr ⟨nz 1, ?_⟩
    intro t ht
    have ht0 : t ≠ 0 := by
      intro hz
      exact nz 0 (ht.symm.trans (by rw [hz, zero_smul]))
    have hh := hs 0
    rw [← ht, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right] at hh
    have hne : ⟪dirs A 1, dirs A 1⟫ ≠ 0 :=
      fun h0 => nz 1 (inner_self_eq_zero.mp h0)
    have eq : t * ⟪dirs A 1, dirs A 1⟫ =
        t * (t * ⟪dirs A 1, dirs A 1⟫) := by
      rw [← hh]
      linear_combination -t * hs 1
    have ht1 : t = 1 :=
      mul_right_cancel₀ hne ((mul_left_cancel₀ ht0 eq).symm.trans (one_mul _).symm)
    rw [ht1, one_smul] at ht
    exact (by decide : (2 : Fin 3) ≠ 1) (hinj (sub_left_inj.mp ht))
  rw [direction, finrank_span_eq_card lin, Fintype.card_fin]

/-- An equal-distance row for every center makes the direction spaces
orthogonal, by subtracting two sphere equations. -/
private theorem ortho_directions {A B : Fin 3 → E}
    (h : ∀ i j, dist (A i) (B j) = dist (A i) (B 0)) :
    direction A ⟂ direction B := by
  apply Submodule.isOrtho_span.mpr
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  unfold dirs
  have hp := sphere_eq (h i.succ j.succ)
  have hq := sphere_eq (h 0 j.succ)
  rw [← sub_sub_sub_cancel_right (A i.succ) (A 0) (B 0), inner_sub_left]
  linarith only [hp, hq]

/-- For distinct labels, a clean tuple forces its six distances to be
distinct under every fixed pattern of distance equalities. There is no
requirement that triples belonging to different labels be disjoint. -/
theorem choices_clean [FiniteDimensional ℝ E]
    (A : V → Fin 3 → E) (hinj : ∀ i, Function.Injective (A i))
    (hpat : ∀ (f : V → Fin 3) (i j k l : V),
      (dist (A i (f i)) (A j (f j)) = dist (A k (f k)) (A l (f l))) ↔
      (dist (A i 0) (A j 0) = dist (A k 0) (A l 0))) :
    ∃ U : V → Submodule ℝ E, ∀ i j k l, distinct4 i j k l → Clean U i j k l →
      rainbow (A i 0) (A j 0) (A k 0) (A l 0) := by
  classical
  let U := fun i => direction (A i)
  -- Vary only the second endpoint. The other pair may use the first
  -- endpoint, so this one observation handles both kinds of equality.
  have arrow {i j k l : V} (ij : i ≠ j) (jk : j ≠ k) (jl : j ≠ l)
      (he : dist (A i 0) (A j 0) = dist (A k 0) (A l 0)) :
      Arrow U i j := by
    have hh (a b : Fin 3) : dist (A i a) (A j b) = dist (A k a) (A l a) := by
      simpa [ij, jk.symm, jl.symm] using
        (hpat (fun t => if t = j then b else a) i j k l).mpr he
    have rows (a b : Fin 3) : dist (A i a) (A j b) = dist (A i a) (A j 0) :=
      (hh a b).trans (hh a 0).symm
    exact ⟨sphere_plane (hinj j) (rows 0), ortho_directions rows⟩
  have fork {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (h : ¬ (Arrow U i j ∧ Arrow U i k)) :
      dist (A i 0) (A j 0) ≠ dist (A i 0) (A k 0) :=
    fun he => h ⟨arrow ij ij.symm jk he, arrow ik ik.symm jk.symm he.symm⟩
  have matching {i j k l : V}
      (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
      (h : ¬ (Mutual U i j ∧ Mutual U k l)) :
      dist (A i 0) (A j 0) ≠ dist (A k 0) (A l 0) := by
    intro he
    apply h
    exact ⟨⟨arrow ij jk jl he, arrow ij.symm ik il ((dist_comm _ _).trans he)⟩,
      ⟨arrow kl il.symm jl.symm he.symm,
       arrow kl.symm ik.symm jk.symm ((dist_comm _ _).trans he.symm)⟩⟩
  refine ⟨U, ?_⟩
  rintro a b c d ⟨ab,ac,ad,bc,bd,cd⟩
    ⟨⟨a1,a2,a3⟩,⟨b1,b2,b3⟩,⟨c1,c2,c3⟩,⟨d1,d2,d3⟩,p,q,r⟩
  simp only [rainbow, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨fork ab ac bc a1, fork ab ad bd a2, ?_, ?_, matching ab ac ad bc bd cd p⟩,
    ⟨fork ac ad cd a3, ?_, matching ac ab ad bc.symm cd bd q, ?_⟩,
    ⟨matching ad ab ac bd.symm cd.symm bc r, ?_, ?_⟩, ⟨fork bc bd cd b3, ?_⟩, ?_⟩
  · rw [dist_comm (A a 0) (A b 0)]
    exact fork ab.symm bc ac b1
  · rw [dist_comm (A a 0) (A b 0)]
    exact fork ab.symm bd ad b2
  · rw [dist_comm (A a 0) (A c 0), dist_comm (A b 0) (A c 0)]
    exact fork ac.symm bc.symm ab c1
  · rw [dist_comm (A a 0) (A c 0)]
    exact fork ac.symm cd ad c2
  · rw [dist_comm (A a 0) (A d 0), dist_comm (A b 0) (A d 0)]
    exact fork ad.symm bd.symm ab d1
  · rw [dist_comm (A a 0) (A d 0), dist_comm (A c 0) (A d 0)]
    exact fork ad.symm cd.symm ac d2
  · rw [dist_comm (A b 0) (A c 0)]
    exact fork bc.symm cd bd c3
  · rw [dist_comm (A b 0) (A d 0), dist_comm (A c 0) (A d 0)]
    exact fork bd.symm cd.symm bc d3

end
end D9
