import ErdosNotes.P789.Balance

/-!
# Branching on the possible collisions

At any node P lists strict inequalities and E lists vanishing forms.
One seven-subset is examined. Each of its potential collisions is either
excluded by a linear combination of P and E or passed to a child with
that additional equality. A leaf may also show that E forces two
entries to sum to zero. The initial data exclude such a pair.
-/

set_option autoImplicit false

namespace Erdos789.Linear

def Positive (x : Nat → ℤ) (P : List Form) : Prop := ∀ f ∈ P, 0 < value x f
def Vanish (x : Nat → ℤ) (E : List Form) : Prop := ∀ f ∈ E, value x f = 0

def both (E : List Form) : List Form := E ++ E.map Prod.swap

private theorem both_zero {x : Nat → ℤ} {E : List Form} (h : Vanish x E) :
    Vanish x (both E) := by
  intro f hf
  rcases List.mem_append.mp hf with h' | h'
  · exact h f h'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h'
  have := h g hg
  simp only [value, Prod.fst_swap, Prod.snd_swap] at this ⊢
  omega

private theorem dot_zero {x : Nat → ℤ} {E : List Form} (h : Vanish x E) (w : Nat) :
    evalDot x w E = 0 := by
  induction E generalizing w with
  | nil => rfl
  | cons f t ih =>
    rw [evalDot, h f (by simp), ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    simp

private theorem dot_positive {x : Nat → ℤ} {P E : List Form}
    (hp : Positive x P) (he : Vanish x E) (w : Nat) :
    0 ≤ evalDot x w (P ++ E) ∧
      (0 < w % 64^P.length → 0 < evalDot x w (P ++ E)) := by
  induction P generalizing w with
  | nil => simp [dot_zero he, Nat.mod_one]
  | cons f t ih =>
    have hf := hp f (by simp)
    obtain ⟨h0, h1⟩ := ih (fun g hg => hp g (List.mem_cons_of_mem _ hg)) (w / 64)
    rw [List.cons_append, evalDot]
    refine ⟨add_nonneg (Int.mul_nonneg (by omega) hf.le) h0, ?_⟩
    intro h
    by_cases hw : w % 64 = 0
    · have h' : 0 < (w / 64) % 64^t.length := by
        by_contra hn
        have hd := Nat.dvd_of_mod_eq_zero (show w / 64 % 64^t.length = 0 by omega)
        have hd' := Nat.mul_dvd_mul_right hd 64
        rw [← Nat.pow_succ, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hw)] at hd'
        rw [List.length_cons, Nat.mod_eq_zero_of_dvd hd'] at h
        exact (Nat.lt_irrefl _ h)
      simpa only [hw, Nat.cast_zero, zero_mul, zero_add] using h1 h'
    · exact add_pos_of_pos_of_nonneg (Int.mul_pos (by omega) hf) h0

def conflict (P E : List Form) (w : Nat) : Bool :=
  Nat.blt 0 (Nat.mod w (64^P.length)) &&
    (pack (P ++ both E)).balanced w

private theorem conflict_sound {x : Nat → ℤ} {P E : List Form} {w : Nat}
    (h : conflict P E w = true) (hp : Positive x P) (he : Vanish x E) : False := by
  simp only [conflict, Bool.and_eq_true, Nat.blt_eq] at h
  exact ((dot_positive hp (both_zero he) w).2 h.1).ne' (balanced_sound _ _ _ h.2)

def test (P E : List Form) (C : List Form) (F : List Form) (W : List Nat) : Bool :=
  match F, W with
  | [], _ => true
  | f :: ft, w :: wt =>
    (bif Nat.beq w 0 then C.contains f else conflict P (f :: E) w) && test P E C ft wt
  | _ :: _, [] => false

private theorem test_sound {x : Nat → ℤ} {P E C F : List Form} {W : List Nat}
    (hp : Positive x P) (he : Vanish x E) (hf : Fails x F)
    (ht : test P E C F W = true) : Fails x C := by
  induction F generalizing W with
  | nil => obtain ⟨f, h, _⟩ := hf; contradiction
  | cons f ft ih =>
    cases W with
    | nil => contradiction
    | cons w wt =>
      rw [test, Bool.and_eq_true] at ht
      obtain ⟨g, hg, hzero⟩ := hf
      rcases List.mem_cons.mp hg with rfl | hg
      · rcases ht with ⟨h, _⟩
        cases hb : Nat.beq w 0 <;> rw [hb] at h
        · exact False.elim (conflict_sound h hp (by
            intro a ha
            rcases List.mem_cons.mp ha with h' | h'
            · exact h'.symm ▸ hzero
            · exact he _ h'))
        · exact ⟨_, List.contains_iff_mem.mp h, hzero⟩
      · exact ih ⟨_, hg, hzero⟩ ht.2

def AllFail (x : Nat → ℤ) : Prop :=
  ∀ l : List Nat, l.Nodup → l.length = 7 → (∀ i ∈ l, i < 12) → Fails x (sevenForms l)

def NoOpposites (x : Nat → ℤ) : Prop :=
  ∀ i < 12, ∀ j < 12, x i + x j ≠ 0

def Refuted (P E : List Form) : Prop :=
  ∀ x : Nat → ℤ, NoOpposites x → AllFail x → Positive x P → Vanish x E → False

def Children (P E : List Form) : List Form → Prop
  | [] => True
  | f :: t => Refuted P (f :: E) ∧ Children P E t

private theorem child {P E C : List Form} (hs : Children P E C) (f : Form) (hf : f ∈ C) :
    Refuted P (f :: E) := by
  induction C with
  | nil => contradiction
  | cons g t ih =>
    rw [Children] at hs
    rcases List.mem_cons.mp hf with rfl | h
    · exact hs.1
    · exact ih hs.2 h

def valid (l : List Nat) (P E C : List Form) (W : List Nat) : Bool :=
  decide (l.Nodup ∧ l.length = 7 ∧ ∀ i ∈ l, i < 12) &&
    test P E C (sevenForms l) W

theorem branch {P E : List Form} (l : List Nat) (C : List Form) (W : List Nat)
    (h : valid l P E C W = true) (hs : Children P E C) : Refuted P E := by
  intro x hn hf hp he
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, h⟩ := h
  obtain ⟨f, hmem, hzero⟩ := test_sound hp he (hf l h1 h2 h3) h
  refine child hs _ hmem x hn hf hp ?_
  intro g hg
  rcases List.mem_cons.mp hg with rfl | h'
  · exact hzero
  · exact he g h'

theorem opposite {P E : List Form} (i j w : Nat)
    (h : i < 12 ∧ j < 12 ∧ 0 < w % 64 ∧
      (pack (([i, j], []) :: both E)).balanced w = true) : Refuted P E := by
  intro x hn _ _ he
  have hh := balanced_sound x _ _ h.2.2.2
  rw [evalDot, dot_zero (both_zero he), add_zero] at hh
  have hne : (w % 64 : Nat) ≠ 0 := h.2.2.1.ne'
  have hzero := (mul_eq_zero.mp hh).resolve_left (by omega)
  exact hn i h.1 j h.2.1 (by simpa [value] using hzero)

/-- Eleven consecutive positive differences in sorted order. -/
def gaps : List Form := (List.range 11).map (fun i => ([i + 1], [i]))

def middle : Form := ([4, 5, 6, 7], [])

theorem refutation_sound (pos : Refuted (gaps ++ [middle]) [])
    (zero : Refuted gaps [middle]) (x : Nat → ℤ)
    (hx : ∀ i < 12, ∀ j < 12, i < j → x i < x j)
    (hn : NoOpposites x) (hc : 0 ≤ x 4 + x 5 + x 6 + x 7)
    (hf : AllFail x) : False := by
  have hp : Positive x gaps := by
    intro f h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    have hlt := hx i (by omega) (i+1) (by omega) (by omega)
    simp [value]
    omega
  have hm : 0 ≤ value x middle := by simp [value, middle]; omega
  rcases hm.eq_or_lt with he | h
  · exact zero x hn hf hp (by simpa [Vanish] using he.symm)
  · refine pos x hn hf ?_ (by simp [Vanish])
    intro f h'
    rcases List.mem_append.mp h' with hg | hg
    · exact hp f hg
    · exact (List.mem_singleton.mp hg).symm ▸ h

end Erdos789.Linear
