import ErdosNotes.P789.Linear
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-!
# Checking certificates of linear dependence

The coefficient vector of a list of indices is stored as one natural
number. The digit in position i counts the occurrences of i. Before
any equality is used we check a bound on the total number of terms.
This prevents carries, so equality of the packed numbers implies a
permutation of the two lists. A linear dependence can then be checked
by natural number arithmetic in the kernel.
-/

set_option autoImplicit false

namespace Erdos789.Linear

private def signal (l : List Nat) : Nat := (l.map (65536 ^ ·)).sum

private theorem split_signal (l : List Nat) (i : Nat) :
    ∃ a b : Nat, signal l = a + 65536^i * (l.count i + 65536*b) ∧
      65536 * a ≤ l.length * 65536^i := by
  induction l with
  | nil => exact ⟨0, 0, by simp [signal]⟩
  | cons j l ih =>
    obtain ⟨a, b, hi, hle⟩ := ih
    rw [show signal (j :: l) = 65536^j + signal l from rfl, hi,
      List.count_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    rcases lt_trichotomy j i with h | h | h
    · have hsmall : 65536 * 65536^j ≤ 65536^i := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) h
      rw [ite_eq_right (by simpa using h.ne)]
      exact ⟨65536^j + a, b, by ring, by rw [Nat.mul_add]; omega⟩
    · subst j
      simp only [beq_self_eq_true, ite_true]
      exact ⟨a, b, by ring, hle.trans (Nat.le_add_right _ _)⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from h)
      rw [ite_eq_right (by simpa using h.ne.symm), hk, Nat.pow_add, Nat.pow_succ]
      exact ⟨a, b + 65536^k, by ring, hle.trans (Nat.le_add_right _ _)⟩

private theorem signal_digit (l : List Nat) (hl : l.length < 65536) (i : Nat) :
    signal l / 65536^i % 65536 = l.count i := by
  obtain ⟨a, b, hi, hle⟩ := split_signal l i
  have hp : 0 < 65536^i := Nat.pow_pos (by decide)
  have ha := (Nat.mul_lt_mul_left (by decide : 0 < 65536)).mp
    (hle.trans_lt (Nat.mul_lt_mul_of_pos_right hl hp))
  rw [hi, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (List.count_le_length.trans_lt hl)]

private theorem signal_perm (l r : List Nat) (hl : l.length < 65536)
    (hr : r.length < 65536) (he : signal l = signal r) : l.Perm r := by
  apply List.perm_iff_count.mpr
  intro i
  rw [← signal_digit _ hl, ← signal_digit _ hr, he]

/-- A list of six-bit nonnegative coefficients, least significant digit first. -/
def dot (w : Nat) (l : List Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => Nat.add (Nat.mul (Nat.mod w 64) a) (dot (Nat.div w 64) t)

def evalDot (x : Nat → ℤ) (w : Nat) (L : List Form) : ℤ :=
  match L with
  | [] => 0
  | f :: t => ((w % 64 : Nat) : ℤ) * value x f + evalDot x (w / 64) t

private def repeatList (n : Nat) (l : List Nat) : List Nat :=
  match n with
  | 0 => []
  | k+1 => l ++ repeatList k l

private theorem repeatList_spec (n : Nat) (l : List Nat) (x : Nat → ℤ) :
    (repeatList n l).length = n * l.length ∧
    signal (repeatList n l) = n * signal l ∧
    ((repeatList n l).map x).sum = (n : ℤ) * (l.map x).sum := by
  induction n with
  | zero => simp [repeatList, signal]
  | succ n ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    simp only [repeatList, List.length_append, ha, List.map_append, List.sum_append, hc,
      show ∀ a b, signal (a ++ b) = signal a + signal b from
        fun a b => by simp [signal], hb, Nat.cast_add, Nat.cast_one]
    exact ⟨by ring, by ring, by ring⟩

private def expand (w : Nat) (L : List Form) (p : Form → List Nat) : List Nat :=
  match L with
  | [] => []
  | f :: t => repeatList (w % 64) (p f) ++ expand (w / 64) t p

private def weight (L : List Form) (p : Form → List Nat) : Nat :=
  (L.map (fun f => (p f).length)).sum

private theorem expand_spec (w : Nat) (L : List Form) (p : Form → List Nat) :
    (expand w L p).length ≤ 64 * weight L p ∧
    signal (expand w L p) = dot w (L.map (fun f => signal (p f))) := by
  induction L generalizing w with
  | nil => simp [expand, signal, weight, dot]
  | cons f t ih =>
    obtain ⟨ha, hb⟩ := ih (w / 64)
    obtain ⟨hc, hd, _⟩ := repeatList_spec (w % 64) (p f) (fun _ => 0)
    rw [expand, List.length_append, hc, show ∀ a b, signal (a ++ b) = signal a + signal b
      from fun a b => by simp [signal], hd, hb]
    constructor
    · change _ ≤ 64 * ((p f).length + weight t p)
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide)).le) ha
    · rfl

private theorem evalDot_eq (x : Nat → ℤ) (w : Nat) (L : List Form) :
    evalDot x w L = ((expand w L Prod.fst).map x).sum -
      ((expand w L Prod.snd).map x).sum := by
  induction L generalizing w with
  | nil => simp [evalDot, expand]
  | cons f t ih =>
    rw [evalDot, ih, expand, expand, List.map_append, List.map_append, List.sum_append,
      List.sum_append, (repeatList_spec _ _ _).2.2, (repeatList_spec _ _ _).2.2]
    unfold value
    ring

/-- Summary of a collection of forms used in a kernel calculation. -/
structure Packed where
  left : List Nat
  right : List Nat
  fits : Bool

def pack (L : List Form) : Packed :=
  ⟨L.map (fun f => signal f.1), L.map (fun f => signal f.2),
    Nat.blt (weight L Prod.fst) 1024 && Nat.blt (weight L Prod.snd) 1024⟩

def Packed.balanced (A : Packed) (w : Nat) : Bool :=
  A.fits && Nat.beq (dot w A.left) (dot w A.right)

theorem balanced_sound (x : Nat → ℤ) (L : List Form) (w : Nat)
    (h : (pack L).balanced w = true) : evalDot x w L = 0 := by
  simp only [Packed.balanced, pack, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨hl, hr⟩, he⟩ := h
  obtain ⟨ha, hb⟩ := expand_spec w L Prod.fst
  obtain ⟨hc, hd⟩ := expand_spec w L Prod.snd
  have hp := signal_perm _ _ (ha.trans_lt (by omega)) (hc.trans_lt (by omega))
    (hb.trans (he.trans hd.symm))
  rw [evalDot_eq, (hp.map x).sum_eq, sub_self]

end Erdos789.Linear
