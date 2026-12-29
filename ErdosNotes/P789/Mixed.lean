import ErdosNotes.P789.SixFour

/-!
# Five-element subset sums separated by parity

A collision is a signed sum with coefficients zero, one and minus one.
It has at least one more term of one sign than of the other. Parity
substantially restricts the possible signed sums.
-/

set_option autoImplicit false

namespace Erdos789

private def SignedChoice (x u k : ℤ) : Prop :=
  (u = 0 ∧ k = 0) ∨ (u = x ∧ k = 1) ∨ (u = -x ∧ k = -1)

private theorem extract_choice {T S A : Finset ℤ} {x : ℤ}
    (hT : T ⊆ insert x A) (hS : S ⊆ insert x A) :
    ∃ U ⊆ A, ∃ V ⊆ A, ∃ v k : ℤ, SignedChoice x v k ∧
      (∑ i ∈ T, i) - (∑ i ∈ S, i) = (∑ i ∈ U, i) - (∑ i ∈ V, i) + v ∧
      (T.card : ℤ) - S.card = (U.card : ℤ) - V.card + k := by
  obtain ⟨U, hu, V, hv, h⟩ := remove_one hT hS
  refine ⟨U, hu, V, hv, ?_⟩
  rcases h with h | h | h
  · exact ⟨0, 0, .inl ⟨rfl, rfl⟩, by omega, by omega⟩
  · exact ⟨x, 1, .inr (.inl ⟨rfl, rfl⟩), by omega, by omega⟩
  · exact ⟨-x, -1, .inr (.inr ⟨rfl, rfl⟩), by omega, by omega⟩

private theorem five_signed {a b c d e : ℤ} (hbad : ¬Strong {a,b,c,d,e}) :
    ∃ t u v w z i j k l m : ℤ, SignedChoice a t i ∧ SignedChoice b u j ∧
      SignedChoice c v k ∧ SignedChoice d w l ∧ SignedChoice e z m ∧
      t + u + v + w + z = 0 ∧ i + j + k + l + m ≠ 0 := by
  unfold Strong at hbad
  push Not at hbad
  obtain ⟨T, ht, S, hs, hsum, hcard⟩ := hbad
  obtain ⟨T₁, ht₁, S₁, hs₁, t, i, ht', h₁, h₁'⟩ := extract_choice ht hs
  obtain ⟨T₂, ht₂, S₂, hs₂, u, j, hu', h₂, h₂'⟩ := extract_choice ht₁ hs₁
  obtain ⟨T₃, ht₃, S₃, hs₃, v, k, hv', h₃, h₃'⟩ := extract_choice ht₂ hs₂
  obtain ⟨T₄, ht₄, S₄, hs₄, w, l, hw', h₄, h₄'⟩ := extract_choice ht₃ hs₃
  obtain ⟨T₅, ht₅, S₅, hs₅, z, m, hz', h₅, h₅'⟩ :=
    extract_choice (A := ∅) (x := e) ht₄ hs₄
  rw [Finset.subset_empty] at ht₅ hs₅
  subst T₅ S₅
  simp only [Finset.sum_empty, Finset.card_empty] at h₅ h₅'
  exact ⟨t, u, v, w, z, i, j, k, l, m, ht', hu', hv', hw', hz', by omega, by omega⟩

private theorem signed_odd {x v k : ℤ} (h : SignedChoice x v k) (hx : x % 2 = 1) :
    (v = 0 ∧ k = 0) ∨ v % 2 = 1 := by
  unfold SignedChoice at h
  omega

private theorem signed_even {x v k : ℤ} (h : SignedChoice x v k) (hx : x % 2 = 0) :
    v % 2 = 0 := by
  unfold SignedChoice at h
  omega

/-- Among four positive odd integers, any signed collision with unequal
counts must compare the largest element with the sum of the others. -/
private theorem four_odd_collision {a b c d t u v w i j k l : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hoa : a % 2 = 1) (hob : b % 2 = 1) (hoc : c % 2 = 1) (hod : d % 2 = 1)
    (h₁ : SignedChoice a t i) (h₂ : SignedChoice b u j) (h₃ : SignedChoice c v k)
    (h₄ : SignedChoice d w l) (hs : t+u+v+w = 0) (hn : i+j+k+l ≠ 0) :
    a + b + c = d := by
  unfold SignedChoice at h₁ h₂ h₃ h₄
  omega

/-- On five positive odd numbers, unequal counts can coincide in sum
only when three distinct terms add up to another. -/
theorem five_positive_odd {a b c d e : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (hoa : a % 2 = 1) (hob : b % 2 = 1)
    (hoc : c % 2 = 1) (hod : d % 2 = 1) (hoe : e % 2 = 1) (hbad : ¬Strong {a,b,c,d,e}) :
    a+b+c=d ∨ a+b+c=e ∨ a+b+d=e ∨ a+c+d=e ∨ b+c+d=e := by
  obtain ⟨t, u, v, w, z, i, j, k, l, m, h₁, h₂, h₃, h₄, h₅, hsum, hcard⟩ :=
    five_signed hbad
  have zero : (z = 0 ∧ m = 0) ∨ (w = 0 ∧ l = 0) ∨ (v = 0 ∧ k = 0) ∨
      (u = 0 ∧ j = 0) ∨ (t = 0 ∧ i = 0) := by
    rcases signed_odd h₅ hoe with h | hz
    · exact .inl h
    right
    rcases signed_odd h₄ hod with h | hw
    · exact .inl h
    right
    rcases signed_odd h₃ hoc with h | hv
    · exact .inl h
    right
    rcases signed_odd h₂ hob with h | hu
    · exact .inl h
    right
    rcases signed_odd h₁ hoa with h | ht
    · exact h
    omega
  rcases zero with h | h | h | h | h
  · exact .inl (four_odd_collision ha hab hbc hcd hoa hob hoc hod h₁ h₂ h₃ h₄
      (by omega) (by omega))
  · exact .inr (.inl (four_odd_collision ha hab hbc (hcd.trans hde) hoa hob hoc hoe
      h₁ h₂ h₃ h₅ (by omega) (by omega)))
  · exact .inr (.inr (.inl (four_odd_collision ha hab (hbc.trans hcd) hde hoa hob hod hoe
      h₁ h₂ h₄ h₅ (by omega) (by omega))))
  · exact .inr (.inr (.inr (.inl (four_odd_collision ha (hab.trans hbc) hcd hde
      hoa hoc hod hoe h₁ h₃ h₄ h₅ (by omega) (by omega)))))
  · exact .inr (.inr (.inr (.inr (four_odd_collision (ha.trans hab) hbc hcd hde
      hob hoc hod hoe h₂ h₃ h₄ h₅ (by omega) (by omega)))))

private def BadPair (a b p q : ℤ) : Prop :=
  q-p = a ∨ q-p = b ∨ q-p = a+b ∨ p+q = a ∨ p+q = b ∨ p+q = b-a

private theorem even_pair {a b p q t u i j : ℤ}
    (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hpq : p < q)
    (h₁ : SignedChoice a t i) (h₂ : SignedChoice b u j)
    (hs : ((t+u = q-p ∨ t+u = p-q) ∧ i+j ≠ 0) ∨
      (t+u = p+q ∧ i+j ≠ 2) ∨ (t+u = -(p+q) ∧ i+j ≠ -2)) : BadPair a b p q := by
  unfold BadPair
  unfold SignedChoice at h₁ h₂
  rcases hs with h | h | h
  · have : q-p = a ∨ q-p = b ∨ q-p = a+b := by omega
    exact this.imp_right fun h => h.imp_right Or.inl
  · exact .inr (.inr (.inr (by omega)))
  · exact .inr (.inr (.inr (by omega)))

private theorem mixed_pair {a b p q t u v w i j k l : ℤ}
    (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hpq : p < q)
    (hea : a % 2 = 0) (heb : b % 2 = 0) (hop : p % 2 = 1) (hoq : q % 2 = 1)
    (h₁ : SignedChoice a t i) (h₂ : SignedChoice b u j) (h₃ : SignedChoice p v k)
    (h₄ : SignedChoice q w l) (hs : t+u+v+w = 0) (hn : i+j+k+l ≠ 0) :
    BadPair a b p q := by
  have htu : (v+w) % 2 = 0 := by
    have := signed_even h₁ hea
    have := signed_even h₂ heb
    omega
  have split : ((t+u = q-p ∨ t+u = p-q) ∧ i+j ≠ 0) ∨
      (t+u = p+q ∧ i+j ≠ 2) ∨ (t+u = -(p+q) ∧ i+j ≠ -2) := by
    have hpos : v = 0 → w = 0 → False := by
      intro hv hw
      have hk : k = 0 := by unfold SignedChoice at h₃; omega
      have hl : l = 0 := by unfold SignedChoice at h₄; omega
      unfold SignedChoice at h₁ h₂
      omega
    have hne : v ≠ 0 ∨ w ≠ 0 := by
      by_cases hv : v = 0
      · exact .inr (hpos hv)
      · exact .inl hv
    unfold SignedChoice at h₃ h₄
    omega
  exact even_pair ha hab hp hpq h₁ h₂ split

/-- For two even and three odd elements exactly two odd numbers must
participate in any collision of unequal sizes. -/
theorem mixed_two {a b p q r : ℤ} (ha : 0 < a) (hab : a < b) (hp : 0 < p)
    (hpq : p < q) (hqr : q < r) (hea : a % 2 = 0) (heb : b % 2 = 0)
    (hop : p % 2 = 1) (hoq : q % 2 = 1) (hor : r % 2 = 1)
    (hbad : ¬Strong {a,b,p,q,r}) :
    q-p = a ∨ q-p = b ∨ q-p = a+b ∨ p+q = a ∨ p+q = b ∨ p+q = b-a ∨
    r-p = a ∨ r-p = b ∨ r-p = a+b ∨ p+r = a ∨ p+r = b ∨ p+r = b-a ∨
    r-q = a ∨ r-q = b ∨ r-q = a+b ∨ q+r = a ∨ q+r = b ∨ q+r = b-a := by
  obtain ⟨t, u, v, w, z, i, j, k, l, m, h₁, h₂, h₃, h₄, h₅, hsum, hcard⟩ :=
    five_signed hbad
  have zero : (z = 0 ∧ m = 0) ∨ (w = 0 ∧ l = 0) ∨ (v = 0 ∧ k = 0) := by
    have := signed_even h₁ hea
    have := signed_even h₂ heb
    rcases signed_odd h₅ hor with h | hz
    · exact .inl h
    right
    rcases signed_odd h₄ hoq with h | hw
    · exact .inl h
    right
    rcases signed_odd h₃ hop with h | hv
    · exact h
    omega
  have cases : BadPair a b p q ∨ BadPair a b p r ∨ BadPair a b q r := by
    rcases zero with h | h | h
    · exact .inl (mixed_pair ha hab hp hpq hea heb hop hoq h₁ h₂ h₃ h₄
        (by omega) (by omega))
    · exact .inr (.inl (mixed_pair ha hab hp (hpq.trans hqr) hea heb hop hor h₁ h₂ h₃ h₅
        (by omega) (by omega)))
    · exact .inr (.inr (mixed_pair ha hab (hp.trans hpq) hqr hea heb hoq hor h₁ h₂ h₄ h₅
        (by omega) (by omega)))
  simpa only [BadPair, or_assoc] using cases

#print axioms five_positive_odd
#print axioms mixed_two

/-- If every five among six positive odd numbers failed, each deletion
would leave three summands adding up to one other term. Ordering the
six terms makes these alternatives inconsistent. -/
theorem six_positive_odd (A : Finset ℤ) (hpos : ∀ x ∈ A, 0 < x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hcard : 6 ≤ A.card) :
    ∃ B ⊆ A, B.card = 5 ∧ Strong B := by
  obtain ⟨f, hf, F, hF, hF5, hltF⟩ := top_element A 5 hcard
  obtain ⟨e, he, E, hE, hE4, hltE⟩ := top_element F 4 hF5
  obtain ⟨d, hd, D, hD, hD3, hltD⟩ := top_element E 3 hE4
  obtain ⟨c, hc, C, hC, hC2, hltC⟩ := top_element D 2 hD3
  obtain ⟨b, hb, B, hB, hB1, hltB⟩ := top_element C 1 hC2
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hB1
  have haA := hF (hE (hD (hC (hB ha))))
  have hbA := hF (hE (hD (hC hb)))
  have hcA := hF (hE (hD hc))
  have hdA := hF (hE hd)
  have heA := hF he
  have hab := hltB a ha
  have hbc := hltC b hb
  have hcd := hltD c hc
  have hde := hltE d hd
  have hef := hltF e he
  have ha0 := hpos a haA
  by_contra hbad
  have bad (w x y z : ℤ) (hw : w ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
      (hwx : w < x) (hxy : x < y) (hyz : y < z) (hzf : z < f) :
      w+x+y=z ∨ w+x+y=f ∨ w+x+z=f ∨ w+y+z=f ∨ x+y+z=f := by
    refine five_positive_odd (hpos _ hw) hwx hxy hyz hzf (hodd _ hw) (hodd _ hx)
      (hodd _ hy) (hodd _ hz) (hodd _ hf) (fun h => hbad ⟨_, ?_, ?_, h⟩)
    · simp [Finset.insert_subset_iff, hw, hx, hy, hz, hf]
    · have hnotw : w ∉ ({x,y,z,f} : Finset ℤ) := by simp; omega
      have hnotx : x ∉ ({y,z,f} : Finset ℤ) := by simp; omega
      rw [Finset.card_insert_of_notMem hnotw, Finset.card_insert_of_notMem hnotx,
        Finset.card_triple_eq_three_iff.mpr ⟨hyz.ne, (hyz.trans hzf).ne, hzf.ne⟩]
  have h₁ := bad a b c d haA hbA hcA hdA hab hbc hcd (hde.trans hef)
  have h₂ := bad a b c e haA hbA hcA heA hab hbc (hcd.trans hde) hef
  have h₃ := bad a b d e haA hbA hdA heA hab (hbc.trans hcd) hde hef
  have h₄ := bad a c d e haA hcA hdA heA (hab.trans hbc) hcd hde hef
  have h₅ := bad b c d e hbA hcA hdA heA hbc hcd hde hef
  omega

#print axioms six_positive_odd

end Erdos789
