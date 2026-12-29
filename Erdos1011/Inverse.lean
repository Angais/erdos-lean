import Erdos1011.Linear
import Mathlib.Data.Nat.Sqrt

/-!
# Inverting the excess without stepping through the orders

For either possible core size, the first order at which a row reaches a
given excess has an expression using integer square root. This gives
the entire level schedule directly when the larger shift wins.
-/

namespace Erdos1011
open Finset
variable {r n j : ℕ} {E D : Entry} {v c : ℤ}

def radius (a : ℤ) := Nat.sqrt (4*a.toNat+3)

theorem T_inverse {u : ℕ} (h : 0 ≤ c) :
    (T u : ℤ) ≤ c ↔ u ≤ radius c := by
  rw [radius,Nat.le_sqrt',T]
  omega

/-- Last order is not used as a search bound. For a smaller shift, the
excess is linear in the half-order after balancing. -/
def Entry.first (E : Entry) (r : ℕ) (v : ℤ) : ℕ :=
  max (phase r) (max E.width
    (if E.m = d r then E.bend - radius (E.correction-v)
    else if v ≤ E.correction + (max E.a E.b : ℕ) then
      E.bend + 1 - radius (E.correction + (max E.a E.b : ℕ) - v)
    else E.m + 2*(v-E.correction).toNat))

def Entry.reaches (E : Entry) (r : ℕ) (v : ℤ) : Prop :=
  E.m ≠ d r ∨ v ≤ E.correction

instance (E : Entry) (r : ℕ) (v : ℤ) : Decidable (E.reaches r v) := by
  unfold Entry.reaches
  infer_instance

private theorem tdiff (h : 1 ≤ n) : T n = T (n-1) + n/2 := by
  have hh := T_add_one (n-1)
  rwa [Nat.sub_add_cancel h] at hh

/-- The extra half-increment from shift h instead of h+1 translates
the imbalance penalty by one. -/
theorem inverse_small {m a b : ℕ} (hb : b = m + 2*a) (hm : m+1 ≤ n) :
    v ≤ ↑(T (n-m)) + c - ↑(T (b-n)) - ↑(T (n-(m+1))) ↔
      (if v ≤ c + (a : ℤ) then b+1-radius (c+a-v) else m+2*(v-c).toNat) ≤ n := by
  rw [tdiff (by omega : 1 ≤ n-m),show n-m-1=n-(m+1) by omega]
  by_cases hv : v ≤ c + (a : ℤ)
  · rw [ite_eq_left hv]
    have hi := T_inverse (u := b+1-n) (show 0 ≤ c+(a : ℤ)-v by omega)
    by_cases hn : b ≤ n
    · rw [show b-n=0 by omega,show T 0=0 by decide]
      have h1 : 1 ≤ radius (c+a-v) :=
        (T_inverse (u := 1) (by omega : 0 ≤ c+(a : ℤ)-v)).mp (by rw [show T 1=0 by decide]; omega)
      omega
    · rw [show b+1-n=b-n+1 by omega, T_add_one] at hi
      omega
  · rw [ite_eq_right hv]
    by_cases hn : b ≤ n
    · rw [show b-n=0 by omega,show T 0=0 by decide]
      omega
    · omega

theorem plain_active (hr : 3 ≤ r) (hn : phase r ≤ n) (he : E ∈ plain r) :
    E.active r n ↔ E.width ≤ n := by
  have hi := phase_large hr hn
  have hs := (catalog_bounds (plain_sub r he)).2.2.1
  have hb : (r-2)*E.m + 2*E.m = r*E.m := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have hw := Nat.mul_le_mul_left (r-2) (show E.m+2*E.m ≤ n by omega)
  rw [Nat.mul_add] at hw
  have hx := Nat.mul_le_mul_right (2*E.m) (show 1 ≤ r-2 by omega)
  rw [one_mul] at hx
  unfold Entry.active
  omega

theorem Entry.first_iff (hr : 3 ≤ r) (he : E ∈ plain r) :
    E.reaches r v ∧ E.first r v ≤ n ↔
    phase r ≤ n ∧ E.active r n ∧
      v ≤ (E.eval r n : ℤ) - ↑(T (n-d r)) - 1 := by
  rw [first,max_le_iff,max_le_iff]
  by_cases hn : phase r ≤ n
  case neg => simp [hn]
  by_cases hw : E.width ≤ n
  case neg => simp [hn,plain_active hr hn he,hw]
  have ha := (plain_active hr hn he).mpr hw
  have hs := (catalog_bounds (plain_sub r he)).1
  have hb := bend_eq hs
  rw [plain_shift he] at hb
  rw [curve ha hs,plain_shift he]
  simp only [hn,hw,ha,true_and]
  by_cases h : E.m = d r
  · rw [ite_eq_left h,h]
    simp only [reaches,h,ne_eq,not_true_eq_false,false_or]
    by_cases hcv : v ≤ E.correction
    · have hq := T_inverse (u := E.bend-n) (show 0 ≤ E.correction-v by omega)
      omega
    · omega
  · rw [ite_eq_right h]
    have hm := (short_orders hr (plain_sub r he)).1.resolve_right h
    have hh : d r = E.m+1 := by unfold d; omega
    have hp : E.m+1 ≤ n := by have := phase_large hr hn; omega
    have hx := inverse_small (c := E.correction) (v := v) hb hp
    have hu : E.reaches r v := .inl h
    simp only [hu,true_and]
    rw [hh,← hx]
    omega

def candidates (r : ℕ) (v : ℤ) : Finset ℕ :=
  ((plain r).filter (fun E => E.reaches r v)).image fun E => E.first r v

/-- Zero is reserved for an unreachable level. -/
def start (r : ℕ) (v : ℤ) : ℕ :=
  if h : (candidates r v).Nonempty then (candidates r v).min' h else 0

theorem candidate_iff (hr : 3 ≤ r) :
    (∃ i ∈ candidates r v, i ≤ n) ↔ phase r ≤ n ∧ v ≤ excess r n := by
  constructor
  · rintro ⟨i,hi,hle⟩
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hi
    obtain ⟨he,hv⟩ := mem_filter.mp hE
    obtain ⟨hn,ha,hk⟩ := (Entry.first_iff hr he).mp ⟨hv,hle⟩
    have hu : E.eval r n ≤ query (plain r) r n :=
      Finset.le_sup (f := fun E => E.eval r n) he
    rw [← answer_two_sizes hr hn] at hu
    unfold excess
    exact ⟨hn,by omega⟩
  · rintro ⟨hn,hv⟩
    obtain ⟨E,he,ha,hh⟩ := plain_winner hr hn
    rw [excess,hh] at hv
    obtain ⟨hm,hk⟩ := (Entry.first_iff hr he).mpr ⟨hn,ha,hv⟩
    exact ⟨E.first r v,mem_image.mpr ⟨E,mem_filter.mpr ⟨he,hm⟩,rfl⟩,hk⟩

/-- A direct arithmetic inverse for all levels, with either leading shift. -/
theorem start_iff (hr : 3 ≤ r) :
    0 < start r v ∧ start r v ≤ n ↔ phase r ≤ n ∧ v ≤ excess r n := by
  rw [← candidate_iff hr,start]
  split
  next h =>
    have hm := Finset.min'_mem (candidates r v) h
    have ht := ((candidate_iff hr).mp ⟨_,hm,le_rfl⟩).1
    have hd := two_le_d hr
    have hi := phase_large hr ht
    exact ⟨fun h => ⟨_,hm,h.2⟩,fun ⟨i,hh,hi⟩ =>
      ⟨by omega,(Finset.min'_le (candidates r v) i hh).trans hi⟩⟩
  next h =>
    exact iff_of_false (fun hx => (Nat.lt_irrefl _) hx.1) (fun ⟨i,hi,_⟩ => h ⟨i,hi⟩)

theorem start_isLeast (hr : 3 ≤ r) (ha : 0 < start r v) :
    IsLeast {i | phase r ≤ i ∧ v ≤ excess r i} (start r v) :=
  ⟨(start_iff hr).mp ⟨ha,le_rfl⟩,fun _ h => ((start_iff hr).mpr h).2⟩

/-- For the larger leading shift we need only a quadratic number of
integer positions. Neither the old catalog nor a scan of orders appears
in this construction. -/
def positions (r : ℕ) : Array ℕ :=
  ((List.range (budget r+1)).map fun i : ℕ => start r ((i : ℤ) - allowance r)).toArray

@[simp] theorem positions_size (r : ℕ) : (positions r).size = budget r + 1 := by
  simp [positions]

def readPositions (P : Array ℕ) (n : ℕ) : ℕ :=
  (range P.size).sup fun i => if 0 < P[i]! ∧ P[i]! ≤ n then i else 0

theorem position_eq (r i : ℕ) (hi : i ≤ budget r) :
    (positions r)[i]! = start r ((i : ℤ) - allowance r) := by
  have hx : i < (positions r).size := by simp; omega
  rw [getElem!_pos (positions r) i hx]
  simp only [positions,List.getElem_toArray,List.getElem_map,List.getElem_range]

theorem read_positions_eq (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hs : D.shift = d r) (hn : phase r ≤ n) :
    readPositions (positions r) n = level r n := by
  have hhi := hd.excess_upper hr hs hn
  have hlo := excess_lower hr hn
  rw [← Nat.cast_pow] at hhi
  have hb : level r n ≤ budget r := by unfold level budget; omega
  rw [readPositions,positions_size]
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro i hi
    have hi' := mem_range.mp hi
    rw [position_eq r i (by omega)]
    split
    next h =>
      have := (start_iff hr).mp h
      unfold level
      omega
    next => omega
  · have hm : level r n ∈ range (budget r+1) := mem_range.mpr (by omega)
    have hv := Finset.le_sup (f := fun i =>
      if 0 < (positions r)[i]! ∧ (positions r)[i]! ≤ n then i else 0) hm
    rw [position_eq r _ hb,ite_eq_left ((start_iff hr).mpr ⟨hn,by unfold level; omega⟩)] at hv
    exact hv

theorem positions_formula (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hs : D.shift = d r) (hn : phase r ≤ n) :
    erdos_1011.answer r n =
      T (n - d r) + 1 + readPositions (positions r) n - allowance r := by
  rw [read_positions_eq hr hd hs hn]
  have h := excess_lower hr hn
  unfold level excess at *
  omega

end Erdos1011
