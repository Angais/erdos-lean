import Init

/-!
# An exact criterion for folding a Sidon set

Use zero-based coordinates and a reflection sum D. All points of B
are strictly below D/2. Reflect B in D/2 and optionally include the
midpoint when it is integral. Sums other than D have at most one
representation exactly when three elementary tests on B hold.

The characterization concerns this family of constructions only.
No symmetry assumption is made about optimal sets in problem 864.
-/

set_option autoImplicit false

namespace Erdos864.Folding

def Fold (B : Nat → Prop) (D : Nat) (mid : Prop) (x : Nat) : Prop :=
  B x ∨ (∃ t, B t ∧ x + t = D) ∨ (mid ∧ 2 * x = D)

def Sidon (B : Nat → Prop) : Prop :=
  ∀ a b c d, B a → B b → B c → B d → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def UniqueOff (A : Nat → Prop) (D : Nat) : Prop :=
  ∀ a b c d, A a → A b → A c → A d → a ≤ b → c ≤ d →
    a + b = c + d → a + b ≠ D → a = c ∧ b = d

def AvoidThree (B : Nat → Prop) (D : Nat) : Prop :=
  ∀ x y z w, B x → B y → B z → B w → x + y + z ≠ D + w

def AvoidMidpoint (B : Nat → Prop) (D : Nat) : Prop :=
  ∀ x y z, B x → B y → B z → 2 * (x + y) ≠ D + 2 * z

variable {B A : Nat → Prop} {D : Nat} {mid : Prop}

private theorem permute (h : UniqueOff A D)
    {a b c d : Nat} (ha : A a) (hb : A b) (hc : A c) (hd : A d)
    (hs : a + b = c + d) (hne : a + b ≠ D) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases Nat.le_total a b with hab | hba <;> rcases Nat.le_total c d with hcd | hdc
  · exact Or.inl (h a b c d ha hb hc hd hab hcd hs hne)
  · exact Or.inr (h a b d c ha hb hd hc hab hdc (by omega) hne)
  · exact Or.inr (h b a c d hb ha hc hd hba hcd (by omega) (by omega)).symm
  · exact Or.inl (h b a d c hb ha hd hc hba hdc (by omega) (by omega)).symm

private theorem necessary (small : ∀ t, B t → 2 * t < D)
    (h : UniqueOff (Fold B D mid) D) :
    Sidon B ∧ AvoidThree B D ∧ (mid → AvoidMidpoint B D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d ha hb hc hd hs
    have := small a ha
    have := small b hb
    exact permute h (Or.inl ha) (Or.inl hb) (Or.inl hc) (Or.inl hd) hs (by omega)
  · intro x y z w hx hy hz hw hbad
    have := small x hx
    have := small y hy
    have := small z hz
    have ht : Fold B D mid (D-z) := Or.inr (Or.inl ⟨z, hz, by omega⟩)
    have := permute h (Or.inl hx) (Or.inl hy) ht (Or.inl hw) (by omega) (by omega)
    omega
  · intro hm x y z hx hy hz hbad
    have := small x hx
    have := small y hy
    have ht : Fold B D mid (D/2) := Or.inr (Or.inr ⟨hm, by omega⟩)
    have := permute h (Or.inl hx) (Or.inl hy) ht (Or.inl hz) (by omega) (by omega)
    omega

private theorem low {x : Nat} (small : ∀ t, B t → 2 * t < D)
    (h : Fold B D mid x) (hx : 2 * x < D) : B x := by
  rcases h with h | ⟨t, ht, _⟩ | ⟨_, _⟩
  · exact h
  · have := small t ht
    omega
  · omega

private theorem reflect {x : Nat} (small : ∀ t, B t → 2 * t < D)
    (h : Fold B D mid x) : x ≤ D ∧ Fold B D mid (D-x) := by
  rcases h with h | ⟨t, ht, _⟩ | ⟨hm, _⟩
  · have := small x h
    exact ⟨by omega, Or.inr (Or.inl ⟨x, h, by omega⟩)⟩
  · exact ⟨by omega, Or.inl (by rwa [show D-x=t by omega])⟩
  · exact ⟨by omega, Or.inr (Or.inr ⟨hm, by omega⟩)⟩

private theorem below (small : ∀ t, B t → 2 * t < D)
    (sid : Sidon B) (no3 : AvoidThree B D) (no2 : mid → AvoidMidpoint B D)
    {a b c d : Nat} (ha : Fold B D mid a) (hb : Fold B D mid b)
    (hc : Fold B D mid c) (hd : Fold B D mid d)
    (hab : a ≤ b) (hcd : c ≤ d) (hs : a + b = c + d) (hlt : a + b < D) :
    a = c ∧ b = d := by
  have ha' := low small ha (by omega)
  have hc' := low small hc (by omega)
  rcases hb with hb | ⟨u, hu, _⟩ | ⟨hm, _⟩ <;>
    rcases hd with hd | ⟨v, hv, _⟩ | ⟨hm', _⟩
  · have := sid a b c d ha' hb hc' hd hs
    omega
  · exact False.elim (no3 a b v c ha' hb hv hc' (by omega))
  · exact False.elim (no2 hm' a b c ha' hb hc' (by omega))
  · exact False.elim (no3 c d u a hc' hd hu ha' (by omega))
  · have := sid a v c u ha' hv hc' hu (by omega)
    omega
  · exact False.elim (no2 hm' c u a hc' hu ha' (by omega))
  · exact False.elim (no2 hm c d a hc' hd ha' (by omega))
  · exact False.elim (no2 hm a v c ha' hv hc' (by omega))
  · omega

theorem folding_criterion (B : Nat → Prop) (D : Nat) (mid : Prop)
    (small : ∀ t, B t → 2 * t < D) :
    UniqueOff (Fold B D mid) D ↔
      Sidon B ∧ AvoidThree B D ∧ (mid → AvoidMidpoint B D) := by
  refine ⟨necessary small, ?_⟩
  rintro ⟨sid, no3, no2⟩ a b c d ha hb hc hd hab hcd hs hne
  by_cases hlt : a + b < D
  · exact below small sid no3 no2 ha hb hc hd hab hcd hs hlt
  · obtain ⟨_, ha'⟩ := reflect small ha
    obtain ⟨_, hb'⟩ := reflect small hb
    obtain ⟨_, hc'⟩ := reflect small hc
    obtain ⟨_, hd'⟩ := reflect small hd
    have := below small sid no3 no2 hb' ha' hd' hc'
      (by omega) (by omega) (by omega) (by omega)
    omega

#print axioms folding_criterion

end Erdos864.Folding
