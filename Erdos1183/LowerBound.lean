/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
Copied definitions IsMonochromatic and f from FormalConjectures/ErdosProblems/1183.lean,
revision 064100a8918e62900d24066f9c66a6976d8366bb, via Martini's Upstream.lean.
-/
/-
Adapted from Nicolas Fernando Martini, erdos-1183-sublattice-bounds,
Erdos1183/LowerBound.lean, Apache-2.0. See NOTICE and LICENSE.
Changes by Angaisb_ with OpenAI Codex (GPT-6.3 Astra), December 2026.
Inline the definitions and the needed bridge from Upstream.lean.
Prove the sharpened coefficient 7/11 for trees with the new leaf test.
Obtain a single colour containing all exact sizes up to any smaller linear coefficient.
-/
module

public import Mathlib.Order.SupClosed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Erdos1183.Rounds

/-!
# A uniform bound for all two-colourings of the Boolean lattice

The definition of `f` here matches Formal Conjectures. The paired score of the
certificate is applied to an arbitrary colouring by the finite Ramsey argument.
The explicit constant is large and independent of the ground set size.
-/

@[expose] public section
open scoped Classical
namespace Erdos1183.Upstream

/-- A family `ℱ` of subsets is monochromatic for the colouring `c` if all its members have the
same colour. -/
def IsMonochromatic {n : ℕ} (c : Finset (Fin n) → Bool) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∃ b : Bool, ∀ A ∈ ℱ, c A = b

/-- $f(n)$: the largest $m$ such that every $2$-colouring `c` of the subsets of
$\{1,\ldots,n\}$ has a monochromatic family of at least $m$ sets that is closed under unions and
intersections (`IsSublattice`). -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ c : Finset (Fin n) → Bool, ∃ ℱ : Finset (Finset (Fin n)),
    m ≤ ℱ.card ∧ IsMonochromatic c ℱ ∧ IsSublattice (ℱ : Set (Finset (Fin n)))}

theorem isSublattice_of_UIClosed {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (h : UIClosed ℱ) : IsSublattice ((ℱ : Set (Finset (Fin n)))) :=
  ⟨fun _ hA _ hB => h (Finset.mem_coe.mp hA) (Finset.mem_coe.mp hB) |>.1,
    fun _ hA _ hB => h (Finset.mem_coe.mp hA) (Finset.mem_coe.mp hB) |>.2⟩

/-- **The uniform lower bound for `f`.** For a passing certificate tree of depth `K ≤ 71`,
all prefix masks fit in 72 bits. The conclusion is `14 * (n + 1) ≤ 22 * f n + 3 * need K K`. -/
theorem f_lower_thm (tree : Cert) (hok : ok 0 0 0 (Cert.node tree (mirror tree)) = true)
    (h71 : depth tree ≤ 71) (n : ℕ) :
    14 * (n + 1) ≤ 22 * f n + 3 * need (depth tree) (depth tree) := by
  classical
  have key : ∀ c : Finset (Fin n) → Bool, ∃ (b : Bool) (G : Finset (Finset (Fin n))),
      UIClosed G ∧ (∀ X ∈ G, c X = b) ∧
        14 * (n + 1) ≤ 22 * G.card + 3 * need (depth tree) (depth tree) := by
    intro c
    obtain ⟨b, G, hcl, hmono, hcard⟩ :=
      exists_big_family c tree hok h71 (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact ⟨b, G, hcl, hmono, hcard⟩
  -- the ceiling of the bound is a uniform lower bound, hence at most f n
  have hm : (14 * (n + 1) - 3 * need (depth tree) (depth tree) + 21) / 22 ≤ f n := by
    unfold f
    refine le_csSup ⟨Fintype.card (Finset (Fin n)), fun m' hm' => ?_⟩ ?_
    · obtain ⟨ℱ, h, -, -⟩ := hm' (fun _ => true)
      exact h.trans (Finset.card_le_univ ℱ)
    · show ∀ c : Finset (Fin n) → Bool, _
      intro c
      obtain ⟨b, G, hcl, hmono, hcard⟩ := key c
      exact ⟨G, by omega, ⟨b, hmono⟩, isSublattice_of_UIClosed hcl⟩
  have hdiv := Nat.div_add_mod (14 * (n + 1) - 3 * need (depth tree) (depth tree) + 21) 22
  have hmod : (14 * (n + 1) - 3 * need (depth tree) (depth tree) + 21) % 22 < 22 :=
    Nat.mod_lt _ (by norm_num)
  omega

/-- **The uniform lower bound for `f`, specialized to a given depth.** -/
theorem f_lower_thm' (tree : Cert) (hok : ok 0 0 0 (Cert.node tree (mirror tree)) = true)
    (h71 : depth tree ≤ 71) (n K : ℕ) (hK : depth tree = K) :
    14 * (n + 1) ≤ 22 * f n + 3 * need K K := by
  have h := f_lower_thm tree hok h71 n
  rw [hK] at h
  exact h

/-- **The uniform lower bound for `f` over the reals.** -/
theorem lower_bound_real (n K : ℕ) (h : 14 * (n + 1) ≤ 22 * f n + 3 * need K K) :
    (7 / 11 : ℝ) * (n + 1) - (3 / 22) * ((need K K : ℕ) : ℝ) ≤ (f n : ℝ) := by
  have h' : (14 * (n + 1) : ℝ) ≤ 22 * (f n : ℝ) + 3 * ((need K K : ℕ) : ℝ) := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ (22 : ℝ)⁻¹ by positivity)
  ring_nf at h2 ⊢
  linarith

/-- Converting a uniform estimate with an additive constant to an asymptotic one. -/
theorem lower_bound_eventually (K : ℕ)
    (h : ∀ n : ℕ, (7 / 11 : ℝ) * (n + 1) - (3 / 22) * (need K K : ℝ) ≤ (f n : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (7 / 11 - ε) * (n : ℝ) ≤ (f n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((3 / 22 : ℝ) * (need K K : ℝ) / ε)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn' : (3 / 22 : ℝ) * (need K K : ℝ) ≤ (n : ℝ) * ε :=
    le_trans (le_of_lt ((div_lt_iff₀ hε).mp hN)) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hn) hε.le)
  linarith only [hn', h n]

/-! ### Sublattices of every prescribed size -/

/-- The same colour works for every admissible size, with a fixed extra loss
of at most 2¹⁴² compared to the bound on the largest family. -/
theorem prescribed_sizes_of_tree (tree : Cert)
    (hok : ok 0 0 0 (Cert.node tree (mirror tree)) = true)
    (h71 : depth tree ≤ 71) (K : ℕ) (hK : depth tree = K)
    (n : ℕ) (c : Finset (Fin n) → Bool) :
    ∃ b : Bool, ∀ m : ℕ, 22 * (m + 2 ^ 142) + 3 * need K K ≤ 14 * (n + 1) + 21 →
      ∃ F : Finset (Finset (Fin n)), F.card = m ∧ (∀ X ∈ F, c X = b) ∧
        IsSublattice (F : Set (Finset (Fin n))) := by
  obtain ⟨b, G, -, hmono, hflex, hsize⟩ :=
    exists_flexible_family c tree hok h71 (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin, hK] at hsize
  refine ⟨b, ?_⟩
  intro m hm
  have ht : m + pieceBound * pieceBound ≤ G.card := by
    have hx : pieceBound * pieceBound = 2 ^ 142 := by decide
    rw [hx]
    omega
  obtain ⟨F, hs, hc, he⟩ := flexible_sizes _ hflex ht
  exact ⟨F, he, fun X hx => hmono X (hs hx), isSublattice_of_UIClosed hc⟩

/-- All sizes up to any smaller linear coefficient are guaranteed in a single
colour for every sufficiently large ground set. -/
theorem eventually_prescribed_sizes_of_tree (tree : Cert)
    (hok : ok 0 0 0 (Cert.node tree (mirror tree)) = true)
    (h71 : depth tree ≤ 71) (K : ℕ) (hK : depth tree = K)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ c : Finset (Fin n) → Bool,
      ∃ b : Bool, ∀ m : ℕ, (m : ℝ) ≤ (7 / 11 - ε) * (n : ℝ) →
        ∃ F : Finset (Finset (Fin n)), F.card = m ∧ (∀ X ∈ F, c X = b) ∧
          IsSublattice (F : Set (Finset (Fin n))) := by
  let D : ℝ := 2 ^ 142 + (3 / 22 : ℝ) * (need K K : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (D / ε)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hd : D ≤ (n : ℝ) * ε :=
    le_trans (le_of_lt ((div_lt_iff₀ hε).mp hN))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hε.le)
  unfold D at hd
  intro c
  obtain ⟨b, hb⟩ := prescribed_sizes_of_tree tree hok h71 K hK n c
  refine ⟨b, ?_⟩
  intro m hm
  apply hb m
  have hi : 22 * ((m : ℝ) + 2 ^ 142) + 3 * (need K K : ℝ) ≤
      14 * ((n : ℝ) + 1) + 21 := by linarith only [hm, hd]
  exact_mod_cast hi

end Erdos1183.Upstream
