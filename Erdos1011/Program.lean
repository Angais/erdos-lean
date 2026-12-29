import Erdos1011.TwoSizes
import Erdos1011.Schedule

/-!
# A single precomputation for the whole sequence

Large cores require only polynomially many labels in each candidate
family. Unrestricted families occur at just two core orders. Precompute
the short prefix and retain only numerical entries for the later queries.
-/

namespace Erdos1011
open Finset

/-- Subsets of the power set with at most b members. -/
def families (m b : ℕ) : Finset (Family m) :=
  (range (b+1)).biUnion fun i => powersetCard i univ

theorem mem_families {m b : ℕ} {X : Family m} :
    X ∈ families m b ↔ X.card ≤ b := by
  simp [families,mem_powersetCard]

def boundedCodes (m b : ℕ) : Finset (Code m) :=
  univ ×ˢ (families m b ×ˢ (families m b ×ˢ (univ ×ˢ univ)))

theorem mem_boundedCodes {m b : ℕ} {x : Code m} :
    x ∈ boundedCodes m b ↔ x.2.1.card ≤ b ∧ x.2.2.1.card ≤ b := by
  simp [boundedCodes,mem_families]

/-- At small orders only generate rows of width at most the query cap b. -/
def boundedCatalog (r limit b : ℕ) : Finset Entry :=
  (range (limit+1)).biUnion fun m =>
    letI := Code.test (m := m) r
    ((boundedCodes m b).filter fun x =>
      (Code.row x).width ≤ b ∧ (Code.row x).valid r).image Code.toEntry

theorem mem_boundedCatalog {r limit b : ℕ} {E : Entry} :
    E ∈ boundedCatalog r limit b ↔ E ∈ catalog r limit ∧ E.width ≤ b := by
  simp only [boundedCatalog,mem_biUnion,mem_range,mem_image,mem_filter,mem_boundedCodes]
  constructor
  · rintro ⟨m,hm,x,⟨_,hw,hx⟩,rfl⟩
    exact ⟨catalog_mem.mpr ⟨m,by omega,x,hx,rfl⟩,hw⟩
  · rintro ⟨h,hw⟩
    obtain ⟨m,hm,x,hx,rfl⟩ := catalog_mem.mp h
    change m + x.2.1.card + x.2.2.1.card ≤ b at hw
    exact ⟨m,by omega,x,⟨⟨by omega,by omega⟩,hw,hx⟩,rfl⟩

theorem bounded_query {r n limit b : ℕ} (hn : n ≤ b) :
    query (boundedCatalog r limit b) r n = query (catalog r limit) r n := by
  apply le_antisymm
  · exact Finset.sup_mono fun _ h => (mem_boundedCatalog.mp h).1
  · apply Finset.sup_le_iff.mpr
    intro E hE
    by_cases hw : E.width ≤ b
    · exact Finset.le_sup (f := fun E => E.eval r n) (mem_boundedCatalog.mpr ⟨hE,hw⟩)
    · rw [Entry.eval,ite_eq_right (by omega : ¬ (r*E.m ≤ (r-2)*n ∧ E.width ≤ n))]
      exact Nat.zero_le _

/-- A single-order alternative with the relative size restriction built
directly into the enumeration. -/
def localized (r n : ℕ) :=
  query (boundedCatalog r (min (cutoff r) ((r-2)*n/r)) n) r n

theorem localized_eq {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    localized r n = erdos_1011.answer r n := by
  unfold localized
  rw [bounded_query le_rfl,answer_eq_query hr,query_eq (by omega),query_eq (by omega)]
  have he : scores r n (min (cutoff r) ((r-2)*n/r)) = scores r n (cutoff r) := by
    ext z
    constructor
    · rintro ⟨m,hm,hsize,u⟩
      exact ⟨m,(le_min_iff.mp hm).1,hsize,u⟩
    · rintro ⟨m,hm,hsize,u⟩
      exact ⟨m,le_min hm ((Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr
        (by rwa [mul_comm])),hsize,u⟩
  exact congrArg sSup he

/-- The order-independent data consist solely of integers. -/
structure Program where
  colors : ℕ
  prefixValues : Array ℕ
  later : Finset Entry

def compileTable (r : ℕ) : Program :=
  let L := boundedCatalog r (cutoff r) (phase r - 1)
  let pre := (List.range (phase r)).map fun n => query L r n
  ⟨r,pre.toArray,plain r⟩

def Program.run (P : Program) (n : ℕ) : ℕ :=
  if h : n < P.prefixValues.size then P.prefixValues[n]
  else query P.later P.colors n

theorem compile_correct {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    (compileTable r).run n = erdos_1011.answer r n := by
  by_cases hn : n < phase r
  · have hsz : n < (compileTable r).prefixValues.size := by simpa [compileTable] using hn
    rw [Program.run,dite_eq_left hsz]
    simp [compileTable]
    exact (bounded_query (by omega : n ≤ phase r-1)).trans (answer_eq_query hr n).symm
  · have hsz : ¬n < (compileTable r).prefixValues.size := by simpa [compileTable] using hn
    rw [Program.run,dite_eq_right hsz]
    exact (answer_two_sizes hr (by omega)).symm

/-- The explicit formula in compiled form, with no core search at query time. -/
theorem compiled_threshold {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    IsLeast (thresholds r n) ((compileTable r).run n) := by
  rw [compile_correct hr]
  exact erdos_1011 r n

end Erdos1011
