import ErdosNotes.P864Fold

/-!
# Updating the forbidden sums when a new largest mark is added

All coordinates are natural numbers. Differences are expressed by
equalities to avoid truncated subtraction. The three update identities
are restricted to the ranges needed when extending a ruler. They concern
the underlying finite-set calculations, independent of the search code.
-/

set_option autoImplicit false

namespace Erdos864.Folding

def Insert (B : Nat → Prop) (x t : Nat) : Prop := B t ∨ t = x

def T (B : Nat → Prop) (t : Nat) : Prop :=
  ∃ a b, B a ∧ B b ∧ a = t + b

def U (B : Nat → Prop) (t : Nat) : Prop :=
  ∃ a b c, B a ∧ B b ∧ B c ∧ a + b = t + c

def V (B : Nat → Prop) (t : Nat) : Prop :=
  ∃ a b c d, B a ∧ B b ∧ B c ∧ B d ∧ a + b + c = t + d

variable {B : Nat → Prop} {x t D : Nat}

theorem avoidThree_iff : AvoidThree B D ↔ ¬ V B D := by
  constructor
  · rintro h ⟨a, b, c, d, ha, hb, hc, hd, he⟩
    exact h a b c d ha hb hc hd he
  · intro hn a b c d ha hb hc hd he
    exact hn ⟨a, b, c, d, ha, hb, hc, hd, he⟩

theorem avoidMidpoint_iff : AvoidMidpoint B (2*x) ↔ ¬ U B x := by
  constructor
  · rintro h ⟨a, b, c, ha, hb, hc, he⟩
    exact h a b c ha hb hc (by omega)
  · intro hn a b c ha hb hc he
    exact hn ⟨a, b, c, ha, hb, hc, by omega⟩

theorem extend_sidon (larger : ∀ a, B a → a < x) :
    Sidon (Insert B x) ↔ Sidon B ∧ ¬ U B x := by
  constructor
  · intro h
    refine ⟨fun a b c d ha hb hc hd =>
      h a b c d (Or.inl ha) (Or.inl hb) (Or.inl hc) (Or.inl hd), ?_⟩
    rintro ⟨a, b, c, ha, hb, hc, he⟩
    have := h a b x c (Or.inl ha) (Or.inl hb) (Or.inr rfl) (Or.inl hc) he
    have := larger a ha
    have := larger b hb
    omega
  · rintro ⟨sid, free⟩ a b c d ha hb hc hd hs
    rcases ha with ha | rfl <;> rcases hb with hb | hb <;>
      rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact sid a b c d ha hb hc hd hs
    · exact False.elim (free ⟨a,b,c,ha,hb,hc,by omega⟩)
    · exact False.elim (free ⟨a,b,d,ha,hb,hd,by omega⟩)
    · have := larger a ha
      have := larger b hb
      omega
    · exact False.elim (free ⟨c,d,a,hc,hd,ha,by omega⟩)
    · omega
    · omega
    · omega
    · exact False.elim (free ⟨c,d,b,hc,hd,hb,by omega⟩)
    · omega
    · omega
    · omega
    · have := larger c hc
      have := larger d hd
      omega
    · omega
    · omega
    · omega

theorem update_T (larger : ∀ a, B a → a < x) (ht : 0 < t) :
    T (Insert B x) t ↔ T B t ∨ ∃ b, B b ∧ x = t + b := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    rcases hb with hb | hb
    · rcases ha with ha | ha
      · exact Or.inl ⟨a,b,ha,hb,he⟩
      · exact Or.inr ⟨b,hb,by omega⟩
    · rcases ha with ha | ha
      · have := larger a ha
        omega
      · omega
  · rintro (⟨a,b,ha,hb,he⟩ | ⟨b,hb,he⟩)
    · exact ⟨a,b,Or.inl ha,Or.inl hb,he⟩
    · exact ⟨x,b,Or.inr rfl,Or.inl hb,he⟩

theorem update_U (larger : ∀ a, B a → a < x) (ht : x < t) :
    U (Insert B x) t ↔ U B t ∨ T (Insert B x) (t - x) := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,he⟩
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · rcases hc with hc | hc
        · exact Or.inl ⟨a,b,c,ha,hb,hc,he⟩
        · have := larger a ha
          have := larger b hb
          omega
      · exact Or.inr ⟨a,c,Or.inl ha,hc,by omega⟩
    · exact Or.inr ⟨b,c,hb,hc,by omega⟩
  · rintro (⟨a,b,c,ha,hb,hc,he⟩ | ⟨b,c,hb,hc,he⟩)
    · exact ⟨a,b,c,Or.inl ha,Or.inl hb,Or.inl hc,he⟩
    · exact ⟨x,b,c,Or.inr rfl,hb,hc,by omega⟩

theorem update_V (larger : ∀ a, B a → a < x) (ht : 2 * x < t) :
    V (Insert B x) t ↔ V B t ∨ U (Insert B x) (t - x) := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,he⟩
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · rcases hc with hc | hc
        · rcases hd with hd | hd
          · exact Or.inl ⟨a,b,c,d,ha,hb,hc,hd,he⟩
          · have := larger a ha
            have := larger b hb
            have := larger c hc
            omega
        · exact Or.inr ⟨a,b,d,Or.inl ha,Or.inl hb,hd,by omega⟩
      · exact Or.inr ⟨a,c,d,Or.inl ha,hc,hd,by omega⟩
    · exact Or.inr ⟨b,c,d,hb,hc,hd,by omega⟩
  · rintro (⟨a,b,c,d,ha,hb,hc,hd,he⟩ | ⟨b,c,d,hb,hc,hd,he⟩)
    · exact ⟨a,b,c,d,Or.inl ha,Or.inl hb,Or.inl hc,Or.inl hd,he⟩
    · exact ⟨x,b,c,d,Or.inr rfl,hb,hc,hd,by omega⟩

#print axioms avoidThree_iff
#print axioms avoidMidpoint_iff
#print axioms extend_sidon
#print axioms update_T
#print axioms update_U
#print axioms update_V

end Erdos864.Folding
