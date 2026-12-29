import Erdos1011.Storage
import Mathlib.Data.Nat.Pairing

/-!
# A single, executable integer description for every color parameter

Only the compilation depends on finite sets of codes. The returned data
are two arrays and a fixed number of integers. In particular no graph,
coloring, family of sets or height computation occurs in a query.
-/

namespace Erdos1011
open Finset

instance (L : Finset Entry) (D : Entry) : Decidable (Leads L D) := by
  apply decidable_of_iff (D ∈ L ∧ (∀ E ∈ L, D.shift ≤ E.shift) ∧
    ∀ E ∈ L, E.shift = D.shift → E.correction ≤ D.correction)
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.mem,h.small,h.best⟩⟩

def Entry.key (E : Entry) :=
  Nat.pair E.m (Nat.pair E.width (Nat.pair E.base (Nat.pair E.a E.b)))

def decode (u : ℕ) : Entry :=
  let v := (Nat.unpair u).2
  let w := (Nat.unpair v).2
  let x := (Nat.unpair w).2
  ⟨(Nat.unpair u).1,(Nat.unpair v).1,(Nat.unpair w).1,(Nat.unpair x).1,(Nat.unpair x).2⟩

theorem decode_key (E : Entry) : decode E.key = E := by
  simp [decode,Entry.key,Nat.unpair_pair]

/-- Minimize the larger side among leading rows. The last tie is immaterial. -/
def finalists (L : Finset Entry) : Finset Entry :=
  let W := L.filter (Leads L)
  W.filter fun D => ∀ E ∈ W, max D.a D.b ≤ max E.a E.b

def chooseBest (L : Finset Entry) : Entry :=
  let keys := (finalists L).image Entry.key
  if h : keys.Nonempty then decode (keys.min' h) else decode 0

theorem chooseBest_spec {L : Finset Entry} (h : L.Nonempty) :
    Leads L (chooseBest L) ∧ ∀ E, Leads L E →
      max (chooseBest L).a (chooseBest L).b ≤ max E.a E.b := by
  let W := L.filter (Leads L)
  obtain ⟨E,he⟩ := leader_exists h
  have hw : W.Nonempty := ⟨E,mem_filter.mpr ⟨he.mem,he⟩⟩
  obtain ⟨D,hd,hmin⟩ := exists_min_image W (fun T => max T.a T.b) hw
  have hm : D ∈ finalists L := mem_filter.mpr ⟨hd,hmin⟩
  let keys := (finalists L).image Entry.key
  have hk : keys.Nonempty := ⟨D.key,mem_image.mpr ⟨D,hm,rfl⟩⟩
  obtain ⟨B,hb,heq⟩ := mem_image.mp (Finset.min'_mem keys hk)
  have he' : chooseBest L = B := by
    change (if ha : keys.Nonempty then decode (keys.min' ha) else decode 0) = B
    rw [dite_eq_left hk,← heq,decode_key]
  rw [he']
  obtain ⟨hB,hmin'⟩ := mem_filter.mp hb
  exact ⟨(mem_filter.mp hB).2,fun _ ha => hmin' _ (mem_filter.mpr ⟨ha.mem,ha⟩)⟩

theorem canonical_leads {r : ℕ} (hr : 3 ≤ r) : Leads (plain r) (chooseBest (plain r)) := by
  obtain ⟨E,he⟩ := plain_leader hr
  exact (chooseBest_spec ⟨E,he.mem⟩).1

/-- Generate only families small enough for a prefix query. -/
def limitedSeeds (m n : ℕ) : Finset (Seed m) :=
  univ ×ˢ (families m n ×ˢ families m n)

def limitedLinear (r n : ℕ) : Finset Entry :=
  ((range (8*d r/3+1)).filter (useSize r n)).biUnion fun i =>
    letI := Code.test (m := i) r
    ((limitedSeeds i n).filter fun X => (Code.row (Seed.code X)).width ≤ n ∧
      (Code.row (Seed.code X)).valid r).image (fun X => Code.toEntry (Seed.code X))

theorem limitedLinear_eq (r n : ℕ) :
    limitedLinear r n = (linearTable r n).filter (fun E => E.width ≤ n) := by
  ext E
  simp only [limitedLinear,linearTable,limitedSeeds,mem_biUnion,mem_filter,mem_image,mem_product,
    mem_univ,mem_families,true_and]
  constructor
  · rintro ⟨i,hi,x,⟨_,hw,hx⟩,rfl⟩
    exact ⟨⟨i,hi,x,hx,rfl⟩,hw⟩
  · rintro ⟨⟨i,hi,x,hx,rfl⟩,hw⟩
    change i + x.2.1.card + x.2.2.card ≤ n at hw
    exact ⟨i,hi,x,⟨⟨by omega,by omega⟩,hw,hx⟩,rfl⟩

def prefixAt (r n : ℕ) : ℕ :=
  if n < 11*d r then localized r n
  else query (limitedLinear r n) r n

theorem prefixAt_eq {r n : ℕ} (hr : 3 ≤ r) : prefixAt r n = erdos_1011.answer r n := by
  rw [prefixAt]
  split
  · exact localized_eq hr n
  · rw [limitedLinear_eq,answer_linear hr (by omega)]
    apply le_antisymm (Finset.sup_mono (filter_subset _ _))
    apply Finset.sup_le_iff.mpr
    intro E hE
    by_cases hw : E.width ≤ n
    · have hx : E ∈ (linearTable r n).filter (fun E => E.width ≤ n) := mem_filter.mpr ⟨hE,hw⟩
      exact Finset.le_sup (f := fun E => E.eval r n) hx
    · rw [Entry.eval,ite_eq_right (by omega : ¬ (r*E.m ≤ (r-2)*n ∧ E.width ≤ n))]
      exact Nat.zero_le _

structure Description where
  colors : ℕ
  offset : ℕ
  loss : ℕ
  row : Entry
  prefixValues : Array ℕ
  times : Array ℕ

def describe (r : ℕ) : Description :=
  if r ≤ 3 then ⟨r,0,0,decode 0,#[],#[]⟩
  else
    let D := chooseBest (plain r)
    let pre := ((List.range (phase r)).map (prefixAt r)).toArray
    ⟨r,d r,allowance r,D,pre,levelsTo r (capLevel r D)⟩

def Description.read (P : Description) (n : ℕ) : ℕ :=
  if n < P.colors then 0
  else if P.colors ≤ 2 then T n + 1
  else if P.colors = 3 then (if n < 5 then 0 else T (n-1) + 2)
  else if h : n < P.prefixValues.size then P.prefixValues[n]
  else max (P.row.eval P.colors n)
    (T (n-P.offset) + 1 + readPositions P.times n - P.loss)

theorem describe_eq (r n : ℕ) : (describe r).read n = erdos_1011.answer r n := by
  by_cases hr : r ≤ 3
  · simp only [describe,ite_eq_left hr,Description.read,erdos_1011.answer,T]
    split_ifs <;> first | rfl | omega
  have hr' : 3 ≤ r := by omega
  have hc : (describe r).colors = r := by simp [describe,hr]
  rw [Description.read,hc]
  by_cases hn : n < r
  · rw [ite_eq_left hn,erdos_1011.answer,ite_eq_left hn]
  rw [ite_eq_right hn,ite_eq_right (show ¬r ≤ 2 by omega),
    ite_eq_right (show ¬r = 3 by omega)]
  have he : (describe r).prefixValues.size = phase r := by simp [describe,hr]
  split
  next h => simp [describe,hr,prefixAt_eq hr']
  next h =>
    have h' := one_row_formula hr' (by omega : phase r ≤ n) (canonical_leads hr')
    simpa only [describe,ite_eq_right hr] using h'.symm

/-- All natural r,n, with no external oracle or choice of a witness. -/
theorem description_threshold (r n : ℕ) :
    IsLeast (thresholds r n) ((describe r).read n) := by
  rw [describe_eq]
  exact erdos_1011 r n

end Erdos1011
