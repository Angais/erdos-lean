import ErdosNotes.P1087.SamplingDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From independent samples to unordered four-element subsets

We count the distinct lengths between different labels of a subset.
An ordered sample with six different pair distances cannot repeat a label.
Every four-element subset then contributes exactly 24 orderings or none.
-/

set_option autoImplicit false

namespace D9

noncomputable section

open scoped Classical
open Finset

variable {V E : Type} [PseudoMetricSpace E]

/-- The different distances between distinct labels in a finite subset. -/
def lengths (X : V → E) (s : Finset V) : Finset ℝ :=
  ((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => dist (X p.1) (X p.2)

private def support4 (x : Fin 4 → V) : Finset V := univ.image x

private def sides (X : V → E) (x : Fin 4 → V) : List ℝ :=
  [dist (X (x 0)) (X (x 1)), dist (X (x 0)) (X (x 2)), dist (X (x 0)) (X (x 3)),
   dist (X (x 1)) (X (x 2)), dist (X (x 1)) (X (x 3)), dist (X (x 2)) (X (x 3))]

private theorem lengths_support (X : V → E) (x : Fin 4 → V) (hx : Function.Injective x) :
    lengths X (support4 x) = (sides X x).toFinset := by
  ext r
  rw [List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hne⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have hij : i ≠ j := fun e => hne (congrArg x e)
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | simp [sides]
    all_goals rw [dist_comm (X (x _)) (X (x _))]; simp
  · have in_range (i : Fin 4) : x i ∈ support4 x := mem_image_of_mem x (mem_univ i)
    have edge (i j : Fin 4) (hij : i ≠ j) : dist (X (x i)) (X (x j)) ∈ lengths X (support4 x) :=
      mem_image.mpr ⟨(x i, x j), mem_filter.mpr
        ⟨mem_product.mpr ⟨in_range i,in_range j⟩,hx.ne hij⟩,rfl⟩
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> exact edge _ _ (by decide)

private theorem card_support (x : Fin 4 → V) :
    (support4 x).card = 4 ↔ Function.Injective x := by
  unfold support4
  simpa only [card_univ, Fintype.card_fin, Finset.coe_univ, Set.injOn_univ] using
    (Finset.card_image_iff (s := univ) (f := x))

private theorem inj_of_rainbow (X : V → E) (x : Fin 4 → V)
    (h : rainbow (X (x 0)) (X (x 1)) (X (x 2)) (X (x 3))) : Function.Injective x := by
  have h4 : distinct4 (x 0) (x 1) (x 2) (x 3) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> rw [he] at h <;> simp [rainbow, dist_comm] at h
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h4
  intro i j he
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact False.elim ((by assumption : _ ≠ _) he) |
    exact False.elim ((by assumption : _ ≠ _) he.symm)

private theorem six_iff (X : V → E) (x : Fin 4 → V) (hx : Function.Injective x) :
    rainbow (X (x 0)) (X (x 1)) (X (x 2)) (X (x 3)) ↔
      ¬ (lengths X (support4 x)).card < 6 := by
  rw [lengths_support X x hx]
  let l := sides X x
  have hcard : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  have hiff : l.toFinset.card = l.length ↔ l.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset ℝ))
  change l.Nodup ↔ ¬ l.toFinset.card < l.length
  rw [← hiff]
  omega

variable [Fintype V]

/-- The number of unordered four-element subsets with a repeated distance. -/
def degenerateCount (X : V → E) : ℕ :=
  ((univ.powersetCard 4).filter fun s => (lengths X s).card < 6).card

/-- Proportion among all four-element subsets, zero when there are none. -/
def degenerateProportion (X : V → E) : ℝ :=
  (degenerateCount X : ℝ) / (Nat.choose (Fintype.card V) 4 : ℝ)

private theorem orderings (s : Finset V) (hs : s.card = 4) :
    (univ.filter fun x : Fin 4 → V => support4 x = s).card = 24 := by
  have hc : Fintype.card (Fin 4) = Fintype.card s := by rw [Fintype.card_fin,Fintype.card_coe,hs]
  have h24 : (univ : Finset (Fin 4 ≃ ↥s)).card = 24 := by
    rw [card_univ, Fintype.card_equiv (Fintype.equivOfCardEq hc), Fintype.card_fin]
    rfl
  rw [← h24]
  symm
  apply Finset.card_bij (fun p _ i => (p i).val)
  · intro p _
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    ext a
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (p i).property
    · intro h
      obtain ⟨i,hi⟩ := p.surjective ⟨a,h⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  · intro p _ q _ h
    exact Equiv.ext fun i => Subtype.ext (congrFun h i)
  · intro x hx
    have hxs := (mem_filter.mp hx).2
    have hm (i : Fin 4) : x i ∈ s := hxs ▸ (mem_image_of_mem x (mem_univ i))
    have hi := (card_support x).mp ((congrArg Finset.card hxs).trans hs)
    let f : Fin 4 → ↥s := fun i => ⟨x i,hm i⟩
    have hf : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
    let p : Fin 4 ≃ ↥s := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩)
    exact ⟨p,mem_univ _,rfl⟩

private def rainbowSets (X : V → E) : Finset (Finset V) :=
  (univ.powersetCard 4).filter fun s => ¬ (lengths X s).card < 6

private theorem rainbow_mem (X : V → E) (x : Fin 4 → V) :
    rainbow (X (x 0)) (X (x 1)) (X (x 2)) (X (x 3)) ↔ support4 x ∈ rainbowSets X := by
  simp only [rainbowSets, mem_filter, mem_powersetCard, subset_univ, true_and, card_support]
  constructor
  · intro h
    have hinj := inj_of_rainbow X x h
    exact ⟨hinj, (six_iff X x hinj).mp h⟩
  · exact fun ⟨hi,h⟩ => (six_iff X x hi).mpr h

private theorem rainbow_orderings (X : V → E) :
    (univ.filter fun x : Fin 4 → V =>
      rainbow (X (x 0)) (X (x 1)) (X (x 2)) (X (x 3))).card = 24 * (rainbowSets X).card := by
  let R := univ.filter fun x : Fin 4 → V =>
    rainbow (X (x 0)) (X (x 1)) (X (x 2)) (X (x 3))
  have hm : Set.MapsTo (support4 (V := V)) (R : Set (Fin 4 → V))
      (rainbowSets X : Set (Finset V)) := by
    intro x hx
    change x ∈ R at hx
    have hr := mem_filter.mp hx
    exact (rainbow_mem X x).mp hr.2
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _s ∈ rainbowSets X, 24 := by
      refine sum_congr rfl fun s hs => ?_
      have hs4 := (mem_powersetCard.mp (mem_filter.mp hs).1).2
      rw [← orderings s hs4]
      congr 1
      ext x
      simp only [R, mem_filter, mem_univ, true_and, rainbow_mem]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hs, h⟩⟩
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private def fourEquiv (V : Type) : (V × V × V × V) ≃ (Fin 4 → V) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private theorem ordered_mass (X : V → E) :
    (∑ a, ∑ b, ∑ c, ∑ d, if rainbow (X a) (X b) (X c) (X d) then (1:ℝ) else 0)
    = 24 * ((rainbowSets X).card : ℝ) := by
  let f (x : Fin 4 → V) : ℝ :=
    if rainbow (X (x 0)) (X (x 1)) (X (x 2)) (X (x 3)) then 1 else 0
  calc
    _ = ∑ x, f x := by
      rw [← Equiv.sum_comp (fourEquiv V), Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      rfl
    _ = _ := by
      unfold f
      rw [Finset.sum_boole, rainbow_orderings, Nat.cast_mul, Nat.cast_ofNat]

private theorem degenerate_add (X : V → E) :
    degenerateCount X + (rainbowSets X).card = Nat.choose (Fintype.card V) 4 := by
  unfold degenerateCount rainbowSets
  rw [Finset.card_filter_add_card_filter_not, card_powersetCard, card_univ]

/-- Every four-element set of labels contributes either all 24 orderings or none. -/
theorem degenerate_eq (X : V → E) :
    rho X * (Fintype.card V : ℝ)^4 =
    24 * ((Nat.choose (Fintype.card V) 4 : ℝ) - (degenerateCount X : ℝ)) := by
  unfold rho quad
  rw [ordered_mass, ← degenerate_add X, Nat.cast_add, add_sub_cancel_left]
  by_cases hn : Fintype.card V = 0
  · have hZ := degenerate_add X
    rw [hn] at hZ
    change degenerateCount X + (rainbowSets X).card = 0 at hZ
    have hR : (rainbowSets X).card = 0 := by omega
    simp [hn,hR]
  · exact div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn))

theorem degenerate_le (X : V → E) :
    degenerateCount X ≤ Nat.choose (Fintype.card V) 4 := by
  rw [← degenerate_add X]
  exact Nat.le_add_right _ _

private theorem fallingFour (n : ℕ) (hn : 4 ≤ n) :
    24 * (Nat.choose n 4 : ℝ) = (n:ℝ)^4 - 6*(n:ℝ)^3 + 11*(n:ℝ)^2 - 6*n := by
  have hn' : 24 * n.choose 4 = (n-3) * ((n-2) * ((n-1) * n)) := by
    rw [show 24 = Nat.factorial 4 from rfl, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]
  have hr := congrArg (Nat.cast : ℕ → ℝ) hn'
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 3 ≤ n by omega),
    Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hr
  rw [hr]
  ring

private theorem correction (n : ℕ) (hn : 4 ≤ n) :
    let z := (n:ℝ)^4 - 24 * (Nat.choose n 4 : ℝ)
    0 ≤ z ∧ z ≤ 6*(n:ℝ)^3 := by
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  dsimp only
  rw [fallingFour n hn]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hn4) (sq_nonneg (n:ℝ)),
      sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hn4) (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]

private theorem normalization_bound (n c d r : ℝ) (hn : 0 < n) (hc : 0 < c)
    (hd : 0 ≤ d) (hdc : d ≤ c) (he : r*n^4 = 24*(c-d))
    (hcor : 0 ≤ n^4 - 24*c ∧ n^4 - 24*c ≤ 6*n^3) :
    |d/c - (1-r)| ≤ 6/n := by
  have hnon : 0 ≤ 1 - d/c := sub_nonneg.mpr ((div_le_one hc).mpr hdc)
  have hone : 1 - d/c ≤ 1 := sub_le_self _ (div_nonneg hd hc.le)
  have hmul : (1-r-d/c)*n^4 = (1-d/c)*(n^4 - 24*c) := by
    field_simp
    linear_combination -c * he
  have hlo : 0 ≤ 1-r-d/c := by
    apply nonneg_of_mul_nonneg_left _ (pow_pos hn 4)
    rw [hmul]
    exact mul_nonneg hnon hcor.1
  rw [abs_of_nonpos (by linarith only [hlo]), neg_sub]
  apply (mul_le_mul_iff_left₀ (pow_pos hn 4)).mp
  rw [hmul, show (6/n)*n^4 = 6*n^3 by field_simp]
  exact (mul_le_of_le_one_left hcor.1 hone).trans hcor.2

/-- Uniform error in replacing the unordered proportion of degenerate sets
by one minus the with-replacement probability of six different distances. -/
theorem degenerate_close (X : V → E) (hn : 4 ≤ Fintype.card V) :
    |degenerateProportion X - (1 - rho X)| ≤ 6 / (Fintype.card V : ℝ) := by
  have hn' : 0 < Fintype.card V := by omega
  exact normalization_bound _ _ _ _ (Nat.cast_pos.mpr hn') (Nat.cast_pos.mpr (Nat.choose_pos hn))
    (Nat.cast_nonneg _) (Nat.cast_le.mpr (degenerate_le X)) (degenerate_eq X)
    (correction (Fintype.card V) hn)

end
end D9
