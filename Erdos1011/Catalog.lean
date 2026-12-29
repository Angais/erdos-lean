import Erdos1011.Code

/-!
# A finite table of numerical data

The table depends only on the number of colors. Each query uses only
natural numbers, comparisons and the one-variable maximum in `peak`.
The table here is specified for simplicity of verification, not speed.
-/

namespace Erdos1011
open Finset SimpleGraph

structure Entry where
  m : ℕ
  width : ℕ
  base : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

def Entry.eval (E : Entry) (r n : ℕ) : ℕ :=
  if r * E.m ≤ (r-2)*n ∧ E.width ≤ n then
    E.base + peak E.a E.b 1 (n-E.width) + 1
  else 0

namespace Code
variable {m : ℕ}

def toEntry (x : Code m) : Entry :=
  let X := x.2.1
  let Y := x.2.2.1
  let A := x.2.2.2.1
  let B := x.2.2.2.2
  ⟨m,m+X.card+Y.card,
    edges (graph x.1) + (∑ U ∈ X, U.card) + (∑ V ∈ Y, V.card) +
      (∑ U ∈ X, ∑ V ∈ Y, indicator U V),
    A.card + (∑ V ∈ Y, indicator A V),
    B.card + (∑ U ∈ X, indicator U B)⟩

theorem eval_eq (r n : ℕ) (x : Code m) :
    (toEntry x).eval r n =
      if r*m ≤ (r-2)*n ∧ (row x).width ≤ n then (row x).value n + 1 else 0 := by
  simp only [Entry.eval, toEntry, Row.value, Row.width, row, baseCount, gainL, gainR,
    edges_eq, indicator_eq]
  congr 1

end Code

/-- Each of the finite types enumerated here depends only on the color
parameter and the chosen cutoff. Repeated numerical tuples are merged. -/
def catalog (r limit : ℕ) : Finset Entry :=
  (range (limit+1)).biUnion fun m =>
    letI := Code.test (m := m) r
    ((univ : Finset (Code m)).filter fun x => (Code.row x).valid r).image Code.toEntry

theorem catalog_mem {r limit : ℕ} {E : Entry} :
    E ∈ catalog r limit ↔
      ∃ m ≤ limit, ∃ x : Code m, (Code.row x).valid r ∧ Code.toEntry x = E := by
  simp [catalog]

def query (L : Finset Entry) (r n : ℕ) : ℕ := L.sup (fun E => E.eval r n)

theorem query_eq {r n limit : ℕ} (hr : 0 < r) :
    query (catalog r limit) r n = envelope r n limit := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro E hE
    obtain ⟨m,hlim,x,hx,rfl⟩ := catalog_mem.mp hE
    rw [Code.eval_eq]
    split
    · rename_i h
      exact le_csSup (scores_bounded hr n limit)
        ⟨m,hlim,h.1,Code.row x,hx,h.2,rfl⟩
    · exact Nat.zero_le _
  · apply csSup_le'
    rintro z ⟨m,hlim,hm,D,hD,hn,rfl⟩
    obtain ⟨x,rfl⟩ := Code.onto D
    have mem : Code.toEntry x ∈ catalog r limit :=
      catalog_mem.mpr ⟨m,hlim,x,hD,rfl⟩
    have h := le_sup (f := fun E => E.eval r n) mem
    rw [Code.eval_eq,ite_eq_left ⟨hm,hn⟩] at h
    exact h

end Erdos1011
