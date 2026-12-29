import Erdos1011.UpperPool

/-!
# Screen each core before generating labels

The single-core rainbow test is the criterion of Davis and OpenAI Codex.
We apply it at both orders before listing families. At order h it
decides the eventual shift without enumerating any pairs of families.
-/

namespace Erdos1011
open Finset SimpleGraph

variable {r n m : ℕ} {D E : Entry}

def rainbowTest (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] (k : ℕ) :
    Decidable (Rainbow F k) := by
  unfold Rainbow Stable
  infer_instance

def eligible (r m : ℕ) (x : Bits m) :=
  (Code.graph x).CliqueFree 3 ∧ (Code.graph x).chromaticNumber = ↑(r-2 : ℕ) ∧
    Rainbow (Code.graph x) (r-2)

instance (r m : ℕ) (x : Bits m) : Decidable (eligible r m x) := by
  unfold eligible
  letI := Code.triangleTest (Code.graph x)
  letI := Code.exactTest (Code.graph x) (r-2)
  letI := rainbowTest (Code.graph x) (r-2)
  infer_instance

def cores (r m : ℕ) : Finset (Bits m) := univ.filter (eligible r m)

theorem mem_cores {x : Bits m} : x ∈ cores r m ↔ eligible r m x := by simp [cores]

theorem rainbow_shift (hr : 3 ≤ r) (hd : Leads (plain r) D) :
    D.shift = height (r-2) ↔ (cores r (height (r-2))).Nonempty := by
  constructor
  · intro hm
    rw [plain_shift hd.mem] at hm
    obtain ⟨i,_,x,hx,he⟩ := mem_plain.mp hd.mem
    have hi : i = height (r-2) := (congrArg Entry.m he).trans hm
    rw [← hi]
    exact ⟨x.1,mem_cores.mpr ⟨hx.1,hx.2.1,(Code.row (Seed.code x)).rainbow hr hx⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨ht,_,hh⟩ := mem_cores.mp hx
    obtain ⟨c,hc,_⟩ := hh.profile ht
    rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at hc
    exact le_antisymm (((hd.plain_full hr).optimal hr hc).1) ((hd.plain_full hr).interval hr).1

def screened (r : ℕ) : Finset Entry :=
  ({height (r-2),d r} : Finset ℕ).biUnion fun i =>
    (cores r i).biUnion fun x =>
      letI := Code.test (m := i) r
      let F := families i (familyCap r i)
      ((F ×ˢ F).filter fun Y => (Code.row (Seed.code (x,Y))).valid r).image
        (fun Y => Code.toEntry (Seed.code (x,Y)))

theorem screened_eq (hr : 3 ≤ r) : screened r = pruned r := by
  ext E
  simp only [screened,pruned,mem_biUnion,mem_cores,mem_image,mem_filter,limitedSeeds,
    mem_product,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,x,_,y,hy⟩
    exact ⟨i,hi,(x,y),hy⟩
  · rintro ⟨i,hi,x,⟨hf,hx⟩,he⟩
    exact ⟨i,hi,x.1,⟨hx.1,hx.2.1,(Code.row (Seed.code x)).rainbow hr hx⟩,x.2,⟨hf,hx⟩,he⟩

theorem upper_floor (hr : 3 ≤ r) (hd : Leads (plain r) D) (hm : D.m = d r) :
    -(allowance r : ℤ) ≤ D.correction := by
  let j := phase r + tailBound (catalog r (cutoff r)) D r
  have ht := answer_after hr (hd.plain_full hr)
    (show tailBound (catalog r (cutoff r)) D r ≤ j by unfold j;omega)
  have hl := excess_lower hr (by unfold j;omega : phase r ≤ j)
  rw [Entry.finalValue,plain_shift hd.mem,hm] at ht
  unfold excess at hl
  omega

theorem Leads.survives (hr : 3 ≤ r) (hd : Leads (plain r) D) : D ∈ pruned r := by
  refine mem_pruned.mpr ⟨hd.mem,le_min (plain_side hd.mem) ?_⟩
  split
  next h =>
    have := upper_floor hr hd h
    have := hd.side_cost hr
    omega
  next h =>
    have hm := (short_orders hr (plain_sub r hd.mem)).1.resolve_right h
    have := (lower_record hr hd hm).2
    omega

theorem screened_leads (hr : 3 ≤ r) : Leads (plain r) (chooseBest (screened r)) := by
  rw [screened_eq hr]
  let D := chooseBest (plain r)
  have hd : Leads (plain r) D := canonical_leads hr
  have hD := hd.survives hr
  have ht := (chooseBest_spec (show (pruned r).Nonempty from ⟨_,hD⟩)).1
  have hm := (mem_pruned.mp ht.mem).1
  have he := le_antisymm (ht.small D hD) (hd.small _ hm)
  exact ⟨hm,fun X hx => he.trans_le (hd.small X hx),
    fun X hx h => (hd.best X hx (h.trans he)).trans (ht.best D hD he.symm)⟩

end Erdos1011
