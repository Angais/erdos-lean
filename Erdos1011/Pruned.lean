import Erdos1011.Rainbow

/-!
# Generating a smaller table before testing the rows

At core order h it suffices to balance one leading row. At core order
d we will use a local comparison at the query order. Each cap is
applied when generating the two families, before the validity test.
-/

namespace Erdos1011
open Finset SimpleGraph

variable {r n m : ℕ} {D E : Entry}

def lowerPool (r : ℕ) :=
  let h := height (r-2)
  budgetAt h r + rainbowLoss h (r-2)

def familyCap (r m : ℕ) :=
  min (2^m) (if m = d r then budgetAt m r + allowance r else 2 * lowerPool r)

def pruned (r : ℕ) : Finset Entry :=
  ({height (r-2),d r} : Finset ℕ).biUnion fun i =>
    letI := Code.test (m := i) r
    ((limitedSeeds i (familyCap r i)).filter fun X => (Code.row (Seed.code X)).valid r).image
      (fun X => Code.toEntry (Seed.code X))

theorem mem_pruned : E ∈ pruned r ↔ E ∈ plain r ∧ max E.a E.b ≤ familyCap r E.m := by
  simp only [pruned,mem_biUnion,mem_image,mem_filter,limitedSeeds,mem_product,mem_univ,
    true_and,mem_families]
  constructor
  · rintro ⟨i,hi,x,⟨⟨h1,h2⟩,hx⟩,rfl⟩
    refine ⟨mem_plain.mpr ⟨i,hi,x,hx,rfl⟩,?_⟩
    simpa [Code.toEntry,Seed.code,Code.indicator,max_le_iff] using And.intro h2 h1
  · rintro ⟨he,h⟩
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_plain.mp he
    refine ⟨i,hi,x,⟨?_,hx⟩,rfl⟩
    simpa [Code.toEntry,Seed.code,Code.indicator,max_le_iff,and_comm] using h

theorem lower_record (hr : 3 ≤ r) (hd : Leads (plain r) D) (hm : D.m = height (r-2)) :
    -(rainbowLoss (height (r-2)) (r-2) : ℤ) ≤ D.correction ∧
    max D.a D.b ≤ lowerPool r := by
  have hh : ∃ c, Profile r (height (r-2)) c ∧
      -(rainbowLoss (height (r-2)) (r-2) : ℤ) ≤ c := by
    obtain ⟨i,_,x,hx,he⟩ := mem_plain.mp hd.mem
    have hi : i = height (r-2) := (congrArg Entry.m he).trans hm
    have hv := ((Code.row (Seed.code x)).rainbow hr hx).profile hx.1
    rwa [hi, Nat.sub_add_cancel (by omega : 2 ≤ r)] at hv
  obtain ⟨c,hc,hl⟩ := hh
  have ho := ((hd.plain_full hr).optimal hr hc).2 ((plain_shift hd.mem).trans hm).symm
  have hs := hd.side_cost hr
  rw [hm] at hs
  unfold lowerPool
  dsimp only
  omega

theorem pruned_lower (hr : 3 ≤ r) (hn : phase r ≤ n)
    (he : E ∈ plain r) (hm : E.m = height (r-2)) (ha : E.active r n) :
    E.eval r n ≤ query (pruned r) r n := by
  have hne : E.m ≠ d r := by unfold d; omega
  by_cases hb : max E.a E.b ≤ 2 * lowerPool r
  · have hh : E ∈ pruned r := mem_pruned.mpr ⟨he,by
      rw [familyCap,ite_eq_right hne]
      exact le_min (plain_side he) hb⟩
    exact Finset.le_sup (f := fun X => X.eval r n) hh
  have hd := canonical_leads hr
  let D := chooseBest (plain r)
  have hD : Leads (plain r) D := hd
  have h1 := (hD.plain_full hr).interval hr
  have h2 := hD.small E he
  rw [plain_shift he,plain_shift hD.mem] at h2
  rw [plain_shift hD.mem] at h1
  have hdm : D.m = height (r-2) := by omega
  have hde : D.m ≠ d r := by unfold d; omega
  have hM := (lower_record hr hD hdm).2
  have hD' : D ∈ pruned r := mem_pruned.mpr ⟨hD.mem,by
    rw [familyCap,ite_eq_right hde]
    exact le_min (plain_side hD.mem) (by omega)⟩
  have hw := plain_width he
  have hz : D.bend ≤ n := by
    rw [plain_bend hD.mem]
    have := ha.2
    omega
  have hact := (plain_active hr hn hD.mem).mpr (show D.width ≤ n from
    (Nat.le_add_right D.width _).trans hz)
  have hval := Entry.curve hact (catalog_bounds (plain_sub r hD.mem)).1
  rw [Nat.sub_eq_zero_of_le hz,show T 0=0 by decide] at hval
  have hu := Entry.eval_le_final ha (catalog_bounds (plain_sub r he)).1
  have hh : E.shift = D.shift := by rw [plain_shift he,plain_shift hD.mem,hm,hdm]
  have hc := hD.best E he hh
  rw [Entry.finalValue,hh] at hu
  exact le_trans (by omega : E.eval r n ≤ D.eval r n)
    (Finset.le_sup (f := fun X => X.eval r n) hD')

end Erdos1011
