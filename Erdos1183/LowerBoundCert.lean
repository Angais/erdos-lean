/-
Adapted from Nicolas Fernando Martini, erdos-1183-sublattice-bounds,
Erdos1183/LowerBoundCert.lean, Apache-2.0. See NOTICE and LICENSE.
Changes by Angaisb_ with OpenAI Codex (GPT-6.3 Astra), December 2026.
Apply the new certificate, including the bound for exact sizes.
-/
module

public import Erdos1183.LowerBound
public import Erdos1183.Certificate

/-!
# A 7/11 lower bound for Erdős problem 1183, part I

For every two-colouring of subsets of an n-element set, one colour contains
a sublattice of size at least 7n/11 up to an absolute additive constant.
The asymptotic order of the extremal function remains open.
-/

@[expose] public section

namespace Erdos1183.Upstream

/-- Uniform integer form. The pool size depends only on the depth of the tree. -/
theorem f_lower_bound (n : ℕ) : 14 * (n + 1) ≤ 22 * f n + 3 * need 64 64 :=
  f_lower_thm' certSkel cert_ok ((Nat.le_of_eq cert_depth_eq).trans (by decide))
    n 64 cert_depth_eq

/-- The uniform estimate in real numbers. -/
theorem f_lower_bound_real (n : ℕ) :
    (7 / 11 : ℝ) * (n + 1) - (3 / 22) * (need 64 64 : ℝ) ≤ (f n : ℝ) :=
  lower_bound_real n 64 (f_lower_bound n)

/-- An eventual lower bound arbitrarily close to 7/11, with no pool size in the statement. -/
theorem f_lower_bound_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (7 / 11 - ε) * (n : ℝ) ≤ (f n : ℝ) :=
  lower_bound_eventually 64 f_lower_bound_real ε hε

#print axioms Erdos1183.Upstream.f_lower_bound
#print axioms Erdos1183.Upstream.f_lower_bound_real
#print axioms Erdos1183.Upstream.f_lower_bound_eventually

/-- Uniform guarantee for all exact sizes, with a single colour. -/
theorem prescribed_sizes (n : ℕ) (c : Finset (Fin n) → Bool) :
    ∃ b : Bool, ∀ m : ℕ, 22 * (m + 2 ^ 142) + 3 * need 64 64 ≤ 14 * (n + 1) + 21 →
      ∃ F : Finset (Finset (Fin n)), F.card = m ∧ (∀ X ∈ F, c X = b) ∧
        IsSublattice (F : Set (Finset (Fin n))) :=
  prescribed_sizes_of_tree certSkel cert_ok ((Nat.le_of_eq cert_depth_eq).trans (by decide))
    64 cert_depth_eq n c

/-- The same colour contains all exact sizes up to any slope below 7/11. -/
theorem eventually_prescribed_sizes (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ c : Finset (Fin n) → Bool,
      ∃ b : Bool, ∀ m : ℕ, (m : ℝ) ≤ (7 / 11 - ε) * (n : ℝ) →
        ∃ F : Finset (Finset (Fin n)), F.card = m ∧ (∀ X ∈ F, c X = b) ∧
          IsSublattice (F : Set (Finset (Fin n))) :=
  eventually_prescribed_sizes_of_tree certSkel cert_ok
    ((Nat.le_of_eq cert_depth_eq).trans (by decide)) 64 cert_depth_eq ε hε

#print axioms Erdos1183.Upstream.prescribed_sizes
#print axioms Erdos1183.Upstream.eventually_prescribed_sizes

end Erdos1183.Upstream
