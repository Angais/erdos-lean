/-
Adapted from Nicolás Fernando Martini, erdos-1183-sublattice-bounds,
https://github.com/rolottr/erdos-1183-sublattice-bounds/tree/a1c81ca81ad44fcfa26f567f0010a88f257502d1
under the Apache License, Version 2.0. See LICENSE and NOTICE.
Changes by Angaisb_ with OpenAI Codex (2026-12-29) include the 72-rank bound,
the amortized threshold, the faster population count and the two-block recipes.
-/
module

public import Std

/-!
# The certificate core: recipes, size shadow, prefix trees and the kernel-checked test

The generated chunk modules import this core through `Erdos1183.Words`.
The core uses only `Std`, so checking those files does not require loading Mathlib.

* `Recipe` includes the `chain`, `join` and `double` constructions of Ali Uyar's
  rank-word framework together with `portal`, the shifted two-block construction.
* `popc` counts the ranks and `sizeN` computes a lower bound for each recipe.
* `Cert` is a binary prefix tree with one recipe per colour at each leaf.
* `ok` requires each leaf to have length `n ≥ 2` and
  `11 * (sizeN r0 z0 + sizeN r1 z1) ≥ 14 * (n - 1) + 11`.
  This gives at least `14 / 11` members per coordinate after the merge loss.
* `mirror` exchanges colours and `mirror_ok` transports the test.

The link between `sizeN` and union/intersection-closed families is `recipe_spec`
in `Erdos1183.Recipe`. The soundness theorem is `cert_sound` in `Erdos1183.Cert`.
-/

@[expose] public section

namespace Erdos1183

/-! ### Recipes -/

/-- A recipe with two distinguished blocks. Widths in the two basic
constructors are encoded as their predecessor, so both blocks are nonempty. -/
inductive Portal where
  | edge (w : Nat) : Portal
  | double (w : Nat) (base : Portal) : Portal
  | join (swap : Bool) (left right : Portal) : Portal

/-- An arithmetic summary of a construction, evaluated by the kernel. -/
structure PortalData where
  width : Nat
  first : Nat
  last : Nat
  count : Nat
  ranks : Nat

def PortalData.edge (d : Nat) : PortalData :=
  ⟨d, d, d, 2, 1 ||| (1 <<< d)⟩

def PortalData.double (d : Nat) (v : PortalData) : PortalData :=
  ⟨v.width + d, d, d, 2 * v.count, v.ranks ||| (v.ranks <<< d)⟩

def PortalData.join (swap : Bool) (u v : PortalData) : PortalData :=
  ⟨u.width + v.width, u.first, v.last,
    u.count + v.count - 1 + swap.toNat,
    u.ranks ||| (v.ranks <<< u.width) |||
      (if swap then 1 <<< (u.width - u.last + v.first) else 0)⟩

def Portal.info : Portal → PortalData
  | .edge w => PortalData.edge (w + 1)
  | .double w p => PortalData.double (w + 1) p.info
  | .join b l r => PortalData.join b l.info r.info

def portalOK (s : Nat) (p : Portal) (z : Nat) : Bool :=
  let m := p.info.ranks <<< s
  (m &&& z) == m

/-- The rank constructions, including shifted two-block recipes. -/
inductive Recipe where
  | portal (shift : Nat) (p : Portal) : Recipe
  | chain : Recipe
  | join (j : Nat) (left right : Recipe) : Recipe
  | double (d : Nat) (base : Recipe) : Recipe

/-- The mask of the lowest `j + 1` bits, equal to `2 ^ (j + 1) - 1`. -/
def lowMask (j : Nat) : Nat := Nat.pow 2 (j + 1) - 1

/-- The bit at position `i`, as the digit `0` or `1`. -/
def bitOf (z i : Nat) : Nat := (z >>> i) % 2

/-- The mask picks one bit in each of nine bytes, starting at rank zero. -/
def lane (z : Nat) : Nat := z &&& 0x010101010101010101

/-- Count the low 72 bits. The nine bytes cannot carry after the eight lanes are
added, and 256 is one modulo 255, so reducing the result adds the bytes.
See `popc_eq_sum` in `Erdos1183.Popcount` for the kernel-checked identity. -/
def popc (z : Nat) : Nat :=
  (lane z + lane (z >>> 1) + lane (z >>> 2) + lane (z >>> 3) +
    lane (z >>> 4) + lane (z >>> 5) + lane (z >>> 6) + lane (z >>> 7)) % 255

/-- The Nat-valued size shadow used by the kernel-checked certificate test. -/
def sizeN : Recipe → Nat → Nat
  | .portal s p, z => if portalOK s p z then p.info.count else 0
  | .chain, z => popc z
  | .join j l r, z => sizeN l (z &&& lowMask j) + (sizeN r (z >>> j) - 1)
  | .double d b, z => if d = 0 then sizeN b (z &&& (z >>> d)) else 2 * sizeN b (z &&& (z >>> d))

/-! ### Prefix trees -/

/-- A prefix-tree certificate for the rank words. -/
inductive Cert where
  | leaf (r0 r1 : Recipe) : Cert
  | node (c0 c1 : Cert) : Cert

/-- Tree height (longest root-to-leaf path length in edges); for a half-tree `c` placed below the
root in `Cert.node c (mirror c)`, the longest word length at a leaf is `depth c + 1`. -/
def depth : Cert → Nat
  | .leaf _ _ => 0
  | .node a b => 1 + max (depth a) (depth b)

theorem depth_le_left (a b : Cert) : depth a ≤ depth (Cert.node a b) := by
  rw [depth]
  omega

theorem depth_le_right (a b : Cert) : depth b ≤ depth (Cert.node a b) := by
  rw [depth]
  omega

theorem depth_node (a b : Cert) : depth (Cert.node a b) = 1 + max (depth a) (depth b) := rfl

/-- Colour exchange: swap the two letters at every node and the two recipes at every leaf. -/
def mirror : Cert → Cert
  | .leaf a b => .leaf b a
  | .node x y => .node (mirror y) (mirror x)

theorem mirror_mirror (c : Cert) : mirror (mirror c) = c := by
  induction c with
  | leaf a b => rfl
  | node x y ihx ihy => rw [mirror, mirror, ihx, ihy]

/-- The kernel-checked test of the whole tree.  A node of word length `n` branches on the letter of
rank `n`: the masks are the rank sets of the prefix reached (bit `i` is set iff rank `i` has the
colour), and the new rank `n` is recorded by adding `2 ^ n` (written `Nat.pow 2 n`, see `lowMask`),
which is the same as `z ||| 2 ^ n` because no rank `≥ n` has been recorded yet. -/
def ok : Nat → Nat → Nat → Cert → Bool
  | n, z0, z1, .leaf r0 r1 => decide (2 ≤ n) && decide (11 * (sizeN r0 z0 + sizeN r1 z1) ≥ 14 * (n - 1) + 11)
  | n, z0, z1, .node c0 c1 =>
      ok (n + 1) (z0 + Nat.pow 2 n) z1 c0 && ok (n + 1) z0 (z1 + Nat.pow 2 n) c1

theorem ok_node (n z0 z1 : Nat) (c0 c1 : Cert) :
    ok n z0 z1 (Cert.node c0 c1) =
      (ok (n + 1) (z0 + Nat.pow 2 n) z1 c0 && ok (n + 1) z0 (z1 + Nat.pow 2 n) c1) := rfl

theorem ok_leaf (n z0 z1 : Nat) (r0 r1 : Recipe) :
    ok n z0 z1 (Cert.leaf r0 r1) =
      (decide (2 ≤ n) && decide (11 * (sizeN r0 z0 + sizeN r1 z1) ≥ 14 * (n - 1) + 11)) := rfl

theorem mirror_ok : ∀ (c : Cert) (n z0 z1 : Nat), ok n z0 z1 (mirror c) = ok n z1 z0 c := by
  intro c
  induction c with
  | leaf a b =>
    intro n z0 z1
    rw [mirror, ok, ok, Nat.add_comm (sizeN a z1)]
  | node x y ihx ihy =>
    intro n z0 z1
    rw [mirror, ok, ok, ihy, ihx, Bool.and_comm]

/-- Both halves of a passing root must pass. -/
theorem ok_node_left {n z0 z1 : Nat} {c0 c1 : Cert} (h : ok n z0 z1 (Cert.node c0 c1) = true) :
    ok (n + 1) (z0 + Nat.pow 2 n) z1 c0 = true := by
  rw [ok_node, Bool.and_eq_true] at h
  exact h.1

/-- Both halves of a passing root must pass. -/
theorem ok_node_right {n z0 z1 : Nat} {c0 c1 : Cert} (h : ok n z0 z1 (Cert.node c0 c1) = true) :
    ok (n + 1) z0 (z1 + Nat.pow 2 n) c1 = true := by
  rw [ok_node, Bool.and_eq_true] at h
  exact h.2

end Erdos1183
