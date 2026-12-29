import ErdosNotes.P792

namespace Erdos792

/-!
## An infinite family of saturated hosts

We may build a larger saturated host by placing a copy of a small saturated
host at the units level and scaling a second saturated host by 241. This applies
to all five examples of P792, so one may iterate with any sequence of them.
The proof uses an extra property of the small host. For any one prescribed
digit, a maximum sum-free subset can be chosen to avoid both signs of it.
Each of the five examples has two maximizers with disjoint absolute values.
-/

/-- A host with maximum sum-free cardinality k. Adjoining any new nonzero
integer raises this maximum by one. -/
structure Saturated (A : Finset ℤ) (k : ℕ) : Prop where
  nz : 0 ∉ A
  upper : ∀ S ⊆ A, SumFree S → S.card ≤ k
  attain : ∃ S ⊆ A, SumFree S ∧ S.card = k
  extend : ∀ x : ℤ, x ≠ 0 → x ∉ A → ∃ S ⊆ insert x A, SumFree S ∧ S.card = k + 1

/-- Adding one point can increase the optimum by at most one. -/
theorem Saturated.extension_upper {A : Finset ℤ} {k : ℕ} (h : Saturated A k) (x : ℤ) :
    ∀ S ⊆ insert x A, SumFree S → S.card ≤ k + 1 := by
  intro S hS hsf
  have sub : S.erase x ⊆ A := by
    intro a ha
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
    exact (Finset.mem_insert.mp (hS ha)).resolve_left hne
  have free : SumFree (S.erase x) := by
    intro a ha b hb hc
    exact hsf _ (Finset.mem_erase.mp ha).2 _ (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hc).2
  have hcard := (Finset.pred_card_le_card_erase : S.card - 1 ≤ (S.erase x).card).trans
    (h.upper _ sub free)
  omega

/-- A small saturated host admitting a maximizer avoiding any prescribed
pair of opposite integers. -/
structure DigitHost (A : Finset ℤ) (k : ℕ) : Prop extends Saturated A k where
  small : ∀ z ∈ A, -60 ≤ z ∧ z ≤ 60
  avoid : ∀ x : ℤ, ∃ S ⊆ A, S.card = k ∧ SumFree S ∧ x ∉ S ∧ -x ∉ S

/-- Place A at the units level, and the scaled copy of B above it. -/
def combine (A B : Finset ℤ) : Finset ℤ :=
  A ∪ B.image (fun z => 241 * z)

#print axioms Saturated.extension_upper

private theorem combine_mem {A B : Finset ℤ} {x : ℤ} :
    x ∈ combine A B ↔ x ∈ A ∨ ∃ b ∈ B, 241 * b = x := by
  rw [combine, Finset.mem_union, Finset.mem_image]

private theorem combine_mono {I J A B : Finset ℤ} (hI : I ⊆ A) (hJ : J ⊆ B) :
    combine I J ⊆ combine A B := Finset.union_subset_union hI (Finset.image_mono (fun z => 241 * z) hJ)

private theorem combine_card {I J : Finset ℤ} (hI : ∀ z ∈ I, -120 ≤ z ∧ z ≤ 120)
    (hJ : 0 ∉ J) :
    (combine I J).card = I.card + J.card := by
  have dis : Disjoint I (J.image (fun z => 241 * z)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    have := hI _ hz
    exact hJ (by rwa [show (0 : ℤ) = b by omega])
  have inj : Function.Injective (fun z : ℤ => 241 * z) := by
    intro x y he
    exact Int.eq_of_mul_eq_mul_left (by decide : (241 : ℤ) ≠ 0) he
  rw [combine, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective J inj]

private theorem not_zero {I : Finset ℤ} (sf : SumFree I) {a : ℤ} (ha : a ∈ I) : a ≠ 0 := by
  rintro rfl
  exact sf _ ha _ ha (by simpa using ha)

private theorem combine_free {I J : Finset ℤ} (hI : ∀ z ∈ I, -120 ≤ z ∧ z ≤ 120)
    (sf : SumFree I) (sg : SumFree J) : SumFree (combine I J) := by
  intro a ha b hb hc
  rw [combine_mem] at ha hb hc
  rcases ha with ha | ⟨u, hu, rfl⟩ <;>
    rcases hb with hb | ⟨v, hv, rfl⟩ <;>
    rcases hc with hc | ⟨w, hw, he⟩
  · exact sf _ ha _ hb hc
  · have := hI _ ha
    have := hI _ hb
    have := not_zero sg hw
    omega
  · have := hI _ ha
    have := hI _ hc
    have := not_zero sg hv
    omega
  · have := hI _ ha
    have := not_zero sf ha
    omega
  · have := hI _ hb
    have := hI _ hc
    have := not_zero sg hu
    omega
  · have := hI _ hb
    have := not_zero sf hb
    omega
  · have := hI _ hc
    have := not_zero sf hc
    omega
  · exact sg _ hu _ hv (by rwa [show u + v = w by omega])

private theorem combine_upper {A B : Finset ℤ} {n k : ℕ} (ha : Saturated A n)
    (h : Saturated B k) :
    ∀ S ⊆ combine A B, SumFree S → S.card ≤ n + k := by
  intro S hs sf
  let T := B.filter (fun y => 241 * y ∈ S)
  have hT : T.card ≤ k := by
    apply h.upper T (Finset.filter_subset _ _)
    intro x hx y hy hz
    have e := (Finset.mem_filter.mp hz).2
    rw [Int.mul_add] at e
    exact sf _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 e
  have hU : (S ∩ A).card ≤ n := by
    apply ha.upper _ Finset.inter_subset_right
    intro x hx y hy hz
    exact sf _ (Finset.mem_inter.mp hx).1 _ (Finset.mem_inter.mp hy).1
      (Finset.mem_inter.mp hz).1
  have cover : S ⊆ combine (S ∩ A) T := by
    intro x hx
    rw [combine_mem]
    rcases combine_mem.mp (hs hx) with ha | ⟨y, hy, rfl⟩
    · exact Or.inl (Finset.mem_inter.mpr ⟨hx, ha⟩)
    · exact Or.inr ⟨y, Finset.mem_filter.mpr ⟨hy, hx⟩, rfl⟩
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hU (Finset.card_image_le.trans hT)))

private theorem large_choice {A : Finset ℤ} {n : ℕ} (h : DigitHost A n) (x : ℤ) :
    ∃ I ⊆ A, I.card = n ∧ SumFree I ∧
      ∀ a ∈ I, ∀ b : ℤ, x ≠ a + 241 * b ∧ x ≠ 241 * b - a := by
  let z := if x % 241 ≤ 120 then x % 241 else x % 241 - 241
  obtain ⟨I, hi, hc, sf, h₁, h₂⟩ := h.avoid z
  refine ⟨I, hi, hc, sf, ?_⟩
  intro a ha b
  have := h.small a (hi ha)
  have hne : a ≠ z := fun e => h₁ (e ▸ ha)
  have hneg : a ≠ -z := fun e => h₂ (e ▸ ha)
  by_cases hz : x % 241 ≤ 120
  · simp only [z, ite_eq_left hz] at hne hneg
    omega
  · simp only [z, ite_eq_right hz] at hne hneg
    omega

private theorem free_insert {B : Finset ℤ} {x : ℤ} (hx : x ≠ 0) (sf : SumFree B)
    (hd : x + x ∉ B) (h : ∀ b ∈ B, x - b ∉ B ∧ x + b ∉ B) : SumFree (insert x B) := by
  intro a ha b hb hc
  rw [Finset.mem_insert] at ha hb hc
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with he | hc
  · omega
  · exact hd hc
  · exact not_zero sf hb (by omega)
  · exact (h _ hb).2 hc
  · exact not_zero sf ha (by omega)
  · exact (h _ ha).2 (by rwa [Int.add_comm])
  · exact (h _ ha).1 (by rwa [show x - a = b by omega])
  · exact sf _ ha _ hb hc

private theorem extend_large {I J : Finset ℤ} {x : ℤ}
    (hI : ∀ z ∈ I, -60 ≤ z ∧ z ≤ 60) (sf : SumFree I) (sg : SumFree J)
    (hx : ¬(-120 ≤ x ∧ x ≤ 120)) (hm : x % 241 ≠ 0)
    (h : ∀ a ∈ I, ∀ b : ℤ, x ≠ a + 241 * b ∧ x ≠ 241 * b - a) :
    SumFree (insert x (combine I J)) := by
  have sm : ∀ a ∈ I, -120 ≤ a ∧ a ≤ 120 := by
    intro a ha
    have := hI _ ha
    omega
  apply free_insert (by omega) (combine_free sm sf sg)
  · intro hn
    rcases combine_mem.mp hn with hi | ⟨b, _, he⟩
    · have := hI _ hi
      omega
    · omega
  intro a ha
  rcases combine_mem.mp ha with hi | ⟨b, _, rfl⟩
  · constructor
    · intro hc
      rcases combine_mem.mp hc with hi' | ⟨b, _, he⟩
      · have := hI _ hi
        have := hI _ hi'
        omega
      · exact (h _ hi b).1 (by omega)
    · intro hc
      rcases combine_mem.mp hc with hi' | ⟨b, _, he⟩
      · have := hI _ hi
        have := hI _ hi'
        omega
      · exact (h _ hi b).2 (by omega)
  · constructor
    · intro hc
      rcases combine_mem.mp hc with hi | ⟨c, _, he⟩
      · exact (h _ hi b).1 (by omega)
      · omega
    · intro hc
      rcases combine_mem.mp hc with hi | ⟨c, _, he⟩
      · exact (h _ hi (-b)).1 (by omega)
      · omega

/-- Adding a point outside the combined host is handled in three cases. A
multiple of 241 is dealt with at the higher level. A small input can be added
at the units level. Other inputs have only mixed obstructions, all removed by
avoiding the two signs of the same units digit. -/
private theorem combine_extend {A B : Finset ℤ} {n k : ℕ}
    (ha : DigitHost A n) (hb : Saturated B k) (x : ℤ) (hx : x ≠ 0) (hout : x ∉ combine A B) :
    ∃ S ⊆ insert x (combine A B), SumFree S ∧ S.card = n + k + 1 := by
  by_cases hm : x % 241 = 0
  · let y := x / 241
    have he : 241 * y = x := by
      unfold y
      omega
    have hy : y ∉ B := fun hy => hout (combine_mem.mpr (Or.inr ⟨y, hy, he⟩))
    obtain ⟨I, hi, sf, ci⟩ := ha.attain
    obtain ⟨J, hj, sg, cj⟩ := hb.extend y (by omega) hy
    have sm : ∀ a ∈ I, -120 ≤ a ∧ a ≤ 120 := by
      intro a h
      have := ha.small _ (hi h)
      omega
    refine ⟨combine I J, ?_, combine_free sm sf sg, ?_⟩
    · intro a h
      rw [Finset.mem_insert, combine_mem]
      rcases combine_mem.mp h with h | ⟨b, hbj, rfl⟩
      · exact Or.inr (Or.inl (hi h))
      rcases Finset.mem_insert.mp (hj hbj) with hby | hbb
      · exact Or.inl (by rw [hby, he])
      exact Or.inr (Or.inr ⟨b, hbb, rfl⟩)
    · rw [combine_card sm (fun h => not_zero sg h rfl), ci, cj, Nat.add_assoc]
  obtain ⟨J, hj, sg, cj⟩ := hb.attain
  have nz : 0 ∉ J := fun h => hb.nz (hj h)
  by_cases hs : -120 ≤ x ∧ x ≤ 120
  · have ne : x ∉ A := fun h => hout (combine_mem.mpr (Or.inl h))
    obtain ⟨I, hi, sf, ci⟩ := ha.extend x hx ne
    have sm : ∀ a ∈ I, -120 ≤ a ∧ a ≤ 120 := by
      intro a h
      rcases Finset.mem_insert.mp (hi h) with rfl | h
      · exact hs
      have := ha.small _ h
      omega
    refine ⟨combine I J, ?_, combine_free sm sf sg, ?_⟩
    · intro a h
      rw [Finset.mem_insert, combine_mem]
      rcases combine_mem.mp h with h | ⟨b, hbj, rfl⟩
      · rcases Finset.mem_insert.mp (hi h) with e | h
        · exact Or.inl e
        exact Or.inr (Or.inl h)
      exact Or.inr (Or.inr ⟨b, hj hbj, rfl⟩)
    · rw [combine_card sm nz, ci, cj]
      omega
  obtain ⟨I, hi, ci, sf, avoid⟩ := large_choice ha x
  have sm : ∀ a ∈ I, -60 ≤ a ∧ a ≤ 60 := fun z hz => ha.small z (hi hz)
  have sm' : ∀ a ∈ I, -120 ≤ a ∧ a ≤ 120 := by
    intro a h
    have := sm _ h
    omega
  have sub := combine_mono hi hj
  refine ⟨insert x (combine I J), Finset.insert_subset_insert x sub,
    extend_large sm sf sg hs hm avoid, ?_⟩
  rw [Finset.card_insert_of_notMem (fun h => hout (sub h)), combine_card sm' nz, ci, cj]

theorem DigitHost.combine_saturated {A B : Finset ℤ} {n k : ℕ}
    (ha : DigitHost A n) (hb : Saturated B k) : Saturated (combine A B) (n + k) := by
  refine ⟨?_, combine_upper ha.toSaturated hb, ?_, combine_extend ha hb⟩
  · intro h
    rcases combine_mem.mp h with h | ⟨b, h, e⟩
    · exact ha.nz h
    exact hb.nz (by rwa [show (0 : ℤ) = b by omega])
  obtain ⟨I, hi, sf, ci⟩ := ha.attain
  obtain ⟨J, hj, sg, cj⟩ := hb.attain
  have sm : ∀ a ∈ I, -120 ≤ a ∧ a ≤ 120 := by
    intro a h
    have := ha.small _ (hi h)
    omega
  refine ⟨combine I J, combine_mono hi hj, combine_free sm sf sg, ?_⟩
  rw [combine_card sm (fun h => hb.nz (hj h)), ci, cj]

theorem DigitHost.combine_cardinality {A B : Finset ℤ} {n k : ℕ}
    (ha : DigitHost A n) (hb : Saturated B k) : (combine A B).card = A.card + B.card := by
  apply combine_card _ hb.nz
  intro a h
  have := ha.small _ h
  omega

/-- Repeated union of copies at successive powers of 241. -/
def copies (A : Finset ℤ) : ℕ → Finset ℤ
  | 0 => ∅
  | m + 1 => combine A (copies A m)

/-- Repetition preserves saturation and scales both cardinalities exactly. -/
theorem DigitHost.powers {A : Finset ℤ} {k : ℕ} (ha : DigitHost A k) (m : ℕ) :
    (copies A m).card = A.card * m ∧ Saturated (copies A m) (k * m) := by
  induction m with
  | zero =>
    simp only [copies, Nat.mul_zero]
    refine ⟨rfl, Finset.notMem_empty 0, ?_, ?_, ?_⟩
    · intro S h _
      exact (Finset.card_le_card h).trans (by simp)
    · exact ⟨∅, Finset.Subset.refl _, by simp [SumFree], rfl⟩
    · intro x hx _
      refine ⟨{x}, by simp, ?_, by simp⟩
      intro a ha b hb hc
      simp only [Finset.mem_singleton] at ha hb hc
      omega
  | succ m ih =>
    rw [copies, Nat.mul_succ, Nat.mul_succ, Nat.add_comm (k * m)]
    refine ⟨?_, ha.combine_saturated ih.2⟩
    rw [ha.combine_cardinality ih.2, ih.1, Nat.add_comm]

private theorem avoid_pair {I J A : Finset ℤ} {k : ℕ}
    (hi : I ⊆ A) (ci : I.card = k) (si : SumFree I)
    (hj : J ⊆ A) (cj : J.card = k) (sj : SumFree J)
    (dis : ∀ a ∈ I, a ∉ J ∧ -a ∉ J) (x : ℤ) :
    ∃ S ⊆ A, S.card = k ∧ SumFree S ∧ x ∉ S ∧ -x ∉ S := by
  by_cases hx : x ∈ I
  · exact ⟨J, hj, cj, sj, dis _ hx⟩
  by_cases hy : -x ∈ I
  · have h := dis _ hy
    rw [Int.neg_neg] at h
    exact ⟨J, hj, cj, sj, h.2, h.1⟩
  exact ⟨I, hi, ci, si, hx, hy⟩

set_option maxHeartbeats 0 in
theorem digit31 : DigitHost A31 12 := by
  refine ⟨⟨by decide +kernel, upper31, attain31, saturation31⟩, by decide +kernel, ?_⟩
  apply avoid_pair
    (I := ([-20, -14, -11, -8, -5, -2, 1, 8, 14, 17, 20, 30] : List ℤ).toFinset)
    (J := ([-22, -16, -10, -4, -3, 4, 9, 10, 15, 16, 28, 34] : List ℤ).toFinset)
  all_goals first | decide +kernel | unfold SumFree; decide +kernel

theorem powers31 (m : ℕ) :
    (copies A31 m).card = 31 * m ∧ Saturated (copies A31 m) (12 * m) := by
  simpa only [show A31.card = 31 by decide +kernel] using digit31.powers m

#print axioms powers31

set_option maxHeartbeats 0 in
theorem digit34 : DigitHost A34 13 := by
  refine ⟨⟨by decide +kernel, upper34, attain34, saturation34⟩, by decide +kernel, ?_⟩
  apply avoid_pair
    (I := ([-12, -10, -8, 1, 3, 8, 10, 12, 14, 19, 21, 30, 34] : List ℤ).toFinset)
    (J := ([-20, -16, -6, -2, 2, 5, 6, 9, 13, 17, 20, 24, 28] : List ℤ).toFinset)
  all_goals first | decide +kernel | unfold SumFree; decide +kernel

theorem powers34 (m : ℕ) :
    (copies A34 m).card = 34 * m ∧ Saturated (copies A34 m) (13 * m) := by
  simpa only [show A34.card = 34 by decide +kernel] using digit34.powers m

#print axioms powers34

set_option maxHeartbeats 0 in
theorem digit39 : DigitHost A39 15 := by
  refine ⟨⟨by decide +kernel, upper39, attain39, saturation39⟩, by decide +kernel, ?_⟩
  apply avoid_pair
    (I := ([-20, -18, -16, -5, -3, 1, 3, 5, 7, 16, 18, 20, 22, 24, 30] : List ℤ).toFinset)
    (J := ([-25, -14, -10, -9, -6, 2, 6, 9, 10, 13, 17, 21, 32, 36, 40] : List ℤ).toFinset)
  all_goals first | decide +kernel | unfold SumFree; decide +kernel

theorem powers39 (m : ℕ) :
    (copies A39 m).card = 39 * m ∧ Saturated (copies A39 m) (15 * m) := by
  simpa only [show A39.card = 39 by decide +kernel] using digit39.powers m

#print axioms powers39

set_option maxHeartbeats 0 in
theorem digit42 : DigitHost A42 16 := by
  refine ⟨⟨by decide +kernel, upper42, attain42, saturation42⟩, by decide +kernel, ?_⟩
  apply avoid_pair
    (I := ([-20, -18, -16, -5, -3, 1, 3, 5, 7, 16, 18, 20, 22, 24, 26, 30] : List ℤ).toFinset)
    (J := ([-25, -21, -14, -10, -9, -6, 2, 6, 9, 10, 13, 17, 21, 32, 36, 40] : List ℤ).toFinset)
  all_goals first | decide +kernel | unfold SumFree; decide +kernel

theorem powers42 (m : ℕ) :
    (copies A42 m).card = 42 * m ∧ Saturated (copies A42 m) (16 * m) := by
  simpa only [show A42.card = 42 by decide +kernel] using digit42.powers m

#print axioms powers42

set_option maxHeartbeats 0 in
theorem digit45 : DigitHost A45 17 := by
  refine ⟨⟨by decide +kernel, upper45, attain45, saturation45⟩, by decide +kernel, ?_⟩
  apply avoid_pair
    (I := ([-30, -26, -24, -22, -20, -5, -3, -1, 20, 22, 24, 28, 30, 32, 34, 36, 38] : List ℤ).toFinset)
    (J := ([-16, -15, -14, -13, -12, -11, -10, 10, 11, 12, 14, 16, 17, 18, 19, 40, 48] : List ℤ).toFinset)
  all_goals first | decide +kernel | unfold SumFree; decide +kernel

theorem powers45 (m : ℕ) :
    (copies A45 m).card = 45 * m ∧ Saturated (copies A45 m) (17 * m) := by
  simpa only [show A45.card = 45 by decide +kernel] using digit45.powers m

#print axioms powers45

end Erdos792
