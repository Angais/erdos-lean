import ErdosNotes.P789.Middle.Core
import ErdosNotes.P789.Clear
import ErdosNotes.P789.LowBit
import ErdosNotes.P789.Threshold

/-!
Verification of the eight-subset obstruction. The stride 345 is greater
than 8 times the maximum absolute value 43, so two neighboring blocks
cannot be confused when testing a candidate. Only nonempty subsets are
compared, and comparing an empty sum against the whole set is skipped.
-/

set_option autoImplicit false

namespace Erdos789.Middle

/-- All indices currently set have a signed-sum explanation. We need
one direction only. Dropping a valid bit cannot exclude a solution. -/
def Valid (P : Finset ℤ) (d : ℕ) : Prop :=
  ∀ j : ℕ, d.testBit j = true →
    ∃ U ⊆ P, ∃ V ⊆ P,
      let δ := (∑ a ∈ U, a) - (∑ a ∈ V, a)
      (j : ℤ) = 345 * (8 + (U.card : ℤ) - V.card) + 43 + δ ∧
        -43 * (P.card : ℤ) ≤ δ ∧ δ ≤ 43 * (P.card : ℤ)

set_option exponentiation.threshold 4000 in
theorem initial_valid : Valid ∅ root.diff := by
  intro j hj
  change (1 <<< (8*345 + 43) : ℕ).testBit j = true at hj
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hj
  subst j
  refine ⟨∅, Finset.Subset.refl _, ∅, Finset.Subset.refl _, ?_⟩
  simp

/-- Inserting a new entry supplies three cases according to its sign. -/
theorem valid_grow {P : Finset ℤ} {d i c : ℕ} {x : ℤ} (hx : x ∉ P)
    (bound : -43 ≤ x ∧ x ≤ 43) (hi : x = (i:ℤ) - 43)
    (hfactor : c - (c &&& (c - 1)) = 2^i) (h : Valid P d) :
    Valid (insert x P) (grow (factor 345 43 c) d) := by
  have hf : factor 345 43 c = 2 ^ (i + (345 - 43)) := by
    change (c - (c &&& (c - 1))) <<< (345 - 43) = _
    rw [hfactor, Nat.shiftLeft_eq, Nat.pow_add]
  intro j hj
  rw [hf] at hj
  change (d ||| ((d * (2 ^ (i + (345-43)))) ||| (d / (2 ^ (i + (345-43)))))).testBit j = true at hj
  rw [← Nat.shiftLeft_eq, ← Nat.shiftRight_eq_div_pow, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_shiftRight] at hj
  rcases hj with hj | ⟨hge, hj⟩ | hj
  · obtain ⟨U, hU, V, hV, hrep⟩ := h _ hj
    refine ⟨U, hU.trans (Finset.subset_insert _ _), V, hV.trans (Finset.subset_insert _ _), ?_⟩
    dsimp only at hrep ⊢
    rw [Finset.card_insert_of_notMem hx]
    omega
  · obtain ⟨U, hU, V, hV, hrep⟩ := h _ hj
    have hu : x ∉ U := fun hm => hx (hU hm)
    refine ⟨insert x U, Finset.insert_subset_insert x hU, V, hV.trans (Finset.subset_insert _ _), ?_⟩
    dsimp only at hrep ⊢
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hu, Finset.sum_insert hu]
    omega
  · obtain ⟨U, hU, V, hV, hrep⟩ := h _ hj
    have hv : x ∉ V := fun hm => hx (hV hm)
    refine ⟨U, hU.trans (Finset.subset_insert _ _), insert x V, Finset.insert_subset_insert x hV, ?_⟩
    dsimp only at hrep ⊢
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hv, Finset.sum_insert hv]
    omega

/-- The selected offsets are exactly 2 to 8 and 10 to 16.
Offset 9 would correspond to equal cardinalities. Offset 1 would
compare the empty set to all eight elements. -/
theorem forbidden_offsets {d i : ℕ} (h : (forbidden 345 d).testBit i = true) :
    ∃ j : ℕ, d.testBit j = true ∧
      (j : ℤ) % 345 = (i : ℤ) % 345 ∧ j ≠ 345*9+i ∧ j ≠ 345+i := by
  let e := (d >>> (2*345)) ||| (d >>> (10*345))
  let a := e ||| (e >>> 345)
  let b := a ||| (a >>> (2*345))
  change (b ||| (b >>> (3*345))).testBit i = true at h
  simp only [b, a, e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
  repeat' first | rcases h with h | h
  all_goals exact ⟨_, h, by omega⟩

/-- In a separating set, a nonempty proper subset cannot have sum zero.
Add the same unused element on both sides to obtain two nonempty sets. -/
private theorem no_proper_zero {B S : Finset ℤ} (hb : Separating B)
    (h : S ⊆ B) (hn : S.Nonempty) (lt : S.card < B.card) (hz : ∑ x ∈ S, x = 0) : False := by
  obtain ⟨x, hx, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have he := hb (insert x S) (Finset.insert_subset_iff.mpr ⟨hx, h⟩) {x}
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    (Finset.insert_nonempty _ _) (by simp [Finset.sum_insert hout, hz])
  rw [Finset.card_insert_of_notMem hout, Finset.card_singleton] at he
  have := Finset.card_pos.mpr hn
  omega

/-- A forbidden entry would contradict separation. The stride makes
congruence of the two integer sums imply actual equality. -/
theorem permitted {B P : Finset ℤ} {d i : ℕ} {x : ℤ}
    (hsep : Separating B) (hsize : B.card = 8)
    (hp : P ⊆ B) (hd : Valid P d)
    (hx : x ∈ B) (hnew : x ∉ P) (bound : -43 ≤ x ∧ x ≤ 43) (hi : x = (i:ℤ) - 43) :
    (forbidden 345 d).testBit i = false := by
  by_contra hnbit
  have hbit : (forbidden 345 d).testBit i = true := by simpa using hnbit
  obtain ⟨j, hj, hjmod, hj9, hj1⟩ := forbidden_offsets hbit
  obtain ⟨U, hU, V, hV, hrep⟩ := hd _ hj
  dsimp only at hrep
  have hcard := Finset.card_le_card (show insert x P ⊆ B from Finset.insert_subset_iff.mpr ⟨hx, hp⟩)
  rw [Finset.card_insert_of_notMem hnew] at hcard
  have hs : (∑ a ∈ U, a) = x + ∑ a ∈ V, a := by omega
  have hv : x ∉ V := fun hv => hnew (hV hv)
  have he : (∑ a ∈ U, a) = ∑ a ∈ insert x V, a := by rwa [Finset.sum_insert hv]
  have hsub : insert x V ⊆ B := Finset.insert_subset_iff.mpr ⟨hx, hV.trans hp⟩
  have hcnt := Finset.card_insert_of_notMem hv
  by_cases hn : U.Nonempty
  · have := hsep U (hU.trans hp) (insert x V) hsub (Finset.insert_nonempty _ _) hn he
    omega
  · have hu : U = ∅ := by simpa using hn
    have hu0 : U.card = 0 := by simp [hu]
    have hvle := Finset.card_le_card hsub
    apply no_proper_zero hsep hsub (Finset.insert_nonempty _ _) (by omega)
    rw [← he, hu]
    simp

/-- All entries of R occur in the candidate bitset. -/
def Covers (c : ℕ) (R : Finset ℤ) : Prop :=
  ∀ x ∈ R, ∃ i : ℕ, c.testBit i = true ∧ x = (i:ℤ) - 43

/-- All elements of B still to be selected survive the filter. -/
theorem trim_preserves {B P : Finset ℤ} {c d : ℕ}
    (hsep : Separating B) (hsize : B.card = 8) (hb : ∀ x ∈ B, -43 ≤ x ∧ x ≤ 43)
    (hp : P ⊆ B) (hd : Valid P d) (hc : Covers c (B \ P)) :
    Covers (trim 345 c d) (B \ P) := by
  intro x hx
  obtain ⟨i, hbit, hi⟩ := hc x hx
  obtain ⟨hxB, hxP⟩ := Finset.mem_sdiff.mp hx
  have hclear := permitted hsep hsize hp hd hxB hxP (hb _ hxB) hi
  refine ⟨i, ?_, hi⟩
  change (c ^^^ (c &&& forbidden 345 d)).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_and, hbit, hclear]
  rfl

private theorem clear_step (n c : ℕ) : clear (n+1) c = clear n (dropLow c) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg dropLow ih

private theorem enough {R : Finset ℤ} {c : ℕ} (h : Covers c R) {n : ℕ}
    (hn : n < R.card) : clear n c ≠ 0 := by
  induction n generalizing R c with
  | zero =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hn
    obtain ⟨i, hi, _⟩ := h x hx
    change c ≠ 0
    intro he
    simp [he] at hi
  | succ n ih =>
    obtain ⟨T, ht, ht'⟩ := clear_card (v := 43) h (by omega)
    rw [clear_step]
    exact ih (R := T) ht' (by omega)

/-- If enough candidates remain, a success needs both children.
When exactly one entry is still needed, any surviving candidate
already prevents the scan from returning true. -/
private theorem branches {f l c d : ℕ} (ok : scan 345 43 (f+1) l c d = true)
    (guard : clear (l-1) c ≠ 0) :
    l ≠ 1 ∧
    scan 345 43 f (l-1) (trim 345 (dropLow c) (grow (factor 345 43 c) d))
      (grow (factor 345 43 c) d) = true ∧
    scan 345 43 f l (dropLow c) d = true := by
  have hn : l ≠ 1 := by
    intro he
    subst l
    change c ≠ 0 at guard
    change (c == 0) = true at ok
    exact guard (by simpa using ok)
  refine ⟨hn, ?_⟩
  let r := dropLow c
  let g := grow (factor 345 43 c) d
  change Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (scan 345 43 f l r d)
        (scan 345 43 f (l-1) (trim 345 r g) g))
      true (Nat.beq (clear (l-1) c) 0))
    (Nat.beq c 0) (Nat.beq l 1) = true at ok
  have h1 : Nat.beq l 1 = false := by change (l == 1) = false; simp [hn]
  have h2 : Nat.beq (clear (l-1) c) 0 = false := by
    change (clear (l-1) c == 0) = false
    simp [guard]
  rw [h1, h2] at ok
  change Bool.rec (motive := fun _ => Bool) false (scan 345 43 f l r d)
    (scan 345 43 f (l-1) (trim 345 r g) g) = true at ok
  cases h : scan 345 43 f (l-1) (trim 345 r g) g with
  | false => rw [h] at ok; contradiction
  | true => rw [h] at ok; exact ⟨rfl, ok⟩

theorem scan_sound {B : Finset ℤ} (hsep : Separating B) (hsize : B.card = 8)
    (hb : ∀ x ∈ B, -43 ≤ x ∧ x ≤ 43) {f l c d : ℕ}
    (ok : scan 345 43 f l c d = true)
    {P : Finset ℤ} (hs : P ⊆ B) (hp : P.card + l = 8) (hl : 0 < l)
    (hd : Valid P d) (hc : Covers c (B \ P)) : False := by
  induction f generalizing l c d P with
  | zero => contradiction
  | succ f ih =>
    have hcard : (B \ P).card = l := by rw [Finset.card_sdiff_of_subset hs]; omega
    obtain ⟨hl1, left, right⟩ := branches ok (enough hc (by omega))
    have hc0 : c ≠ 0 := enough (n := 0) hc (by omega)
    obtain ⟨i, hi, hrest⟩ := low_bit hc0
    let x := (i:ℤ) - 43
    have hdrop : ∀ y ∈ B \ P, y ≠ x → ∃ j : ℕ,
        (dropLow c).testBit j = true ∧ y = (j:ℤ) - 43 := by
      intro y hy hn
      obtain ⟨j, hj, hjy⟩ := hc y hy
      exact ⟨j, hrest j hj (by intro h; exact hn (hjy.trans (by rw [h]))), hjy⟩
    by_cases hx : x ∈ B \ P
    · obtain ⟨hxB, hxP⟩ := Finset.mem_sdiff.mp hx
      have hs' := Finset.insert_subset_iff.mpr ⟨hxB, hs⟩
      have hd' := valid_grow hxP (hb _ hxB) (show x = (i:ℤ) - 43 from rfl) hi hd
      have hc' : Covers (dropLow c) (B \ insert x P) := by
        intro y hy
        obtain ⟨hyB, hyP⟩ := Finset.mem_sdiff.mp hy
        simp only [Finset.mem_insert, not_or] at hyP
        exact hdrop y (Finset.mem_sdiff.mpr ⟨hyB, hyP.2⟩) hyP.1
      refine ih left hs' ?_ (by omega) hd' (trim_preserves hsep hsize hb hs' hd' hc')
      rw [Finset.card_insert_of_notMem hxP]
      omega
    · exact ih right hs hp hl hd (fun y hy => hdrop y hy (by rintro rfl; contradiction))

theorem host_nodup : host.Nodup := by decide +kernel

theorem host_card : host.toFinset.card = 59 :=
  (List.toFinset_card_of_nodup host_nodup).trans rfl

theorem host_check : ∀ x ∈ host, (-43 ≤ x ∧ x ≤ 43) ∧
    (x = 0 ∨ root.cand.testBit (x + 43).toNat = true) := by
  decide +kernel

/-- Zero is omitted from the root candidate mask. A separating eight-set
cannot contain it, since the singleton {0} would be a proper zero sum. -/
theorem root_obstruction (h : finishJob root 345 43 = true) :
    ∀ B ⊆ host.toFinset, B.card = 8 → Separating B → False := by
  intro B hB hn hsep
  have hh (x : ℤ) (hx : x ∈ B) := host_check x (List.mem_toFinset.mp (hB hx))
  apply scan_sound hsep hn (fun x hx => (hh x hx).1) h (P := ∅)
    (Finset.empty_subset _) rfl (by decide) initial_valid
  intro x hx
  have hb := (Finset.mem_sdiff.mp hx).1
  obtain ⟨hl, hbit⟩ := hh _ hb
  rcases hbit with he | hbit
  · subst x
    exact False.elim (no_proper_zero hsep (Finset.singleton_subset_iff.mpr hb)
      (Finset.singleton_nonempty _) (by simp [hn]) (by simp))
  · exact ⟨_, hbit, by omega⟩

end Erdos789.Middle
