import Erdos1011.Inverse

/-!
# A finite description by first orders and one optional linear continuation

An extremal graph at or beyond the two-order cutoff has a split of deficit
h or d. The latter case has excess at most d². For the other case use a
leading row of smaller shift, when present. Its larger side and correction
control how many levels must be stored.
-/

namespace Erdos1011
open Finset SimpleGraph
variable {r n j : ℕ} {D E : Entry}

theorem plain_side (he : E ∈ plain r) : max E.a E.b ≤ 2^E.m := by
  obtain ⟨i,_,x,_,rfl⟩ := mem_plain.mp he
  have ha : x.2.1.card ≤ 2^i := by simpa using card_le_univ x.2.1
  have hb : x.2.2.card ≤ 2^i := by simpa using card_le_univ x.2.2
  simp [Code.toEntry,Seed.code,Code.indicator,ha,hb]

theorem plain_bend (he : E ∈ plain r) : E.bend = E.m + 2 * max E.a E.b := by
  rw [Entry.bend_eq (catalog_bounds (plain_sub r he)).1,plain_shift he]

theorem upper_start_bound (_hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hs : D.shift = d r) (v : ℤ) :
    start r v ≤ max (phase r) (d r + 2*2^d r) := by
  rw [start]
  split
  next h =>
    obtain ⟨j,hj⟩ := h
    obtain ⟨E,he,rfl⟩ := mem_image.mp hj
    have he' := (mem_filter.mp he).1
    have hm : E.m = d r := by
      have := hd.small E (plain_sub_full r he')
      rw [hs,plain_shift he'] at this
      exact le_antisymm (catalog_bounds (plain_sub r he')).2.2.1 this
    apply (Finset.min'_le (candidates r v) _ (mem_image.mpr ⟨E,he,rfl⟩)).trans
    have hb := plain_bend he'
    have hside := plain_side he'
    have hw : E.width ≤ E.bend := Nat.le_add_right _ _
    rw [Entry.first,ite_eq_left hm]
    rw [hm] at hb hside
    omega
  next => omega

theorem upper_position_bits (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D)
    (hs : D.shift = d r) (i : ℕ) (hi : i < (positions r).size) :
    (positions r)[i]! < 2^(2*d r + 4) := by
  rw [positions_size] at hi
  rw [position_eq r i (by omega)]
  apply (upper_start_bound hr hd hs _).trans_lt
  have h : d r < 2 ^ d r := Nat.lt_two_pow_self
  have hd' := two_le_d hr
  have he : 2^(2*d r + 4) = 16*(2^d r)^2 := by rw [pow_add,pow_mul' 2]; ring
  rw [he,max_lt_iff,phase]
  constructor
  · apply (Nat.sub_le _ _).trans_lt
    nlinarith
  · nlinarith

/-- At every order beyond the two-order cutoff the actual excess either
lies below d² or is bounded by the best correction at shift h plus the
extra Turán increment. No minimality of the displayed rows is assumed. -/
theorem excess_cases (hr : 3 ≤ r) (hn : phase r ≤ n)
    (hd : Leads (catalog r (cutoff r)) D) :
    excess r n ≤ (d r : ℤ)^2 ∨
    (D.shift = height (r-2) ∧ excess r n ≤ D.correction + ↑((n-D.shift)/2)) := by
  classical
  have hp := answer_pos_phase hr hn
  obtain ⟨G,ht,hc⟩ := (answer_pos_iff r n).mp hp
  obtain ⟨K,htK,hchi,hbest⟩ := extremal_exact_color hr G ht hc
  obtain ⟨H,P,Q,z,_,hmax⟩ := CoreBound.largest_split hr K htK hchi.ge
  have he (U : SimpleGraph (Fin n)) (htU : U.CliqueFree 3) (hcU : r ≤ U.chromaticNumber) :
      U.edgeSet.ncard ≤ H.edgeSet.ncard := (hbest U htU hcU).trans z.edges
  let S := (univ : Finset (Fin n)) \ (P ∪ Q)
  have hsp : Disjoint S P := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_left _ h')
  have hsq : Disjoint S Q := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_right _ h')
  have hcov : S ∪ P ∪ Q = univ := by rw [union_assoc]; exact sdiff_union_of_subset (subset_univ _)
  have hfix (L R : Finset (Fin n)) (hl : Stable H L) (hr : Stable H R) (hd : Disjoint L R)
      (hnl : L.Nonempty) (hnr : R.Nonempty) : L.card + R.card ≤ P.card + Q.card :=
    hmax H L R ⟨z.free,z.chi,le_rfl,hl,hr,hd,hnl,hnr⟩
  obtain ⟨_,hs,hw,hu⟩ := CoreBound.minimum_phase hr hn H z.free z.chi he
    S P Q hsp hsq z.disj hcov z.left z.right z.lpos z.rpos hfix
  have hbound : erdos_1011.answer r n ≤ H.edgeSet.ncard+1 := by
    apply (erdos_1011 r n).2
    exact fun U hm hc ht => (Nat.not_succ_le_self _) (hm.trans (he U ht hc))
  have prof : Profile r S.card ((H.edgeSet.ncard : ℤ) - ↑(P.card*Q.card)) :=
    ⟨Fin n,inferInstance,H,P,Q,z.free,z.chi,z.left,z.right,z.disj,by simpa using hw,rfl⟩
  have hprod : P.card*Q.card ≤ T (n-S.card) := by
    rw [T,show n-S.card = P.card+Q.card by omega]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    nlinarith [sq_nonneg ((P.card : ℤ)-Q.card)]
  by_cases h : S.card = d r
  · left
    rw [h] at hu hprod
    unfold excess
    rw [← Nat.cast_pow]
    omega
  · right
    obtain ⟨hsm,hco⟩ := hd.optimal hr prof
    have hlow := (hd.interval hr).1
    unfold d at hs h
    have hh : S.card = D.shift := by omega
    have h' := hco hh
    have hsize := phase_large hr hn
    have hdd : n-S.card = n-d r+1 := by unfold d at *; omega
    rw [hdd,T_add_one] at hprod
    unfold excess
    exact ⟨by omega,by omega⟩

/-- Only one row will be evaluated after the positions have been read.
The possible excess below its balancing point is bounded in both cases. -/
def capLevel (r : ℕ) (D : Entry) : ℕ :=
  if D.m = d r then (d r)^2
  else max ((d r)^2) (D.correction + (max D.a D.b : ℕ) - 1).toNat

theorem cap_ge (r : ℕ) (D : Entry) : (d r)^2 ≤ capLevel r D := by
  unfold capLevel
  split <;> omega

theorem above_cap (hr : 3 ≤ r) (hn : phase r ≤ n) (hd : Leads (plain r) D)
    (hv : (capLevel r D : ℤ) < excess r n) :
    erdos_1011.answer r n = D.eval r n := by
  have hc := cap_ge r D
  have hfull := hd.plain_full hr
  have hm := plain_shift hd.mem
  have hhi : ↑((d r)^2) < excess r n := by omega
  rw [Nat.cast_pow] at hhi
  obtain ⟨hg,hu⟩ := (excess_cases hr hn hfull).resolve_left (not_le.mpr hhi)
  have he : D.m ≠ d r := by unfold d; omega
  have hsmall := phase_large hr hn
  have hmin : D.shift ≤ n := by unfold d at hsmall; omega
  have hz : D.bend ≤ n := by
    rw [plain_bend hd.mem]
    rw [capLevel,ite_eq_right he] at hv
    omega
  have hw : D.width ≤ n := (Nat.le_add_right _ _).trans hz
  have ha := (plain_active hr hn hd.mem).mpr hw
  have h := Entry.curve ha (catalog_bounds (plain_sub r hd.mem)).1
  have hs : n-D.shift = n-d r+1 := by unfold d at *; omega
  rw [Nat.sub_eq_zero_of_le hz,show T 0=0 by decide,hs,T_add_one] at h
  have ht : D.eval r n ≤ query (plain r) r n := Finset.le_sup (f := fun E => E.eval r n) hd.mem
  rw [← answer_two_sizes hr hn] at ht
  unfold excess at hu
  omega

def levelsTo (r b : ℕ) : Array ℕ :=
  ((List.range (b+allowance r+1)).map fun i : ℕ => start r ((i : ℤ) - allowance r)).toArray

@[simp] theorem levelsTo_size (r b : ℕ) : (levelsTo r b).size = b + allowance r + 1 := by
  simp [levelsTo]

theorem levelsTo_eq {b i : ℕ} (hi : i ≤ b+allowance r) :
    (levelsTo r b)[i]! = start r ((i : ℤ) - allowance r) := by
  have hx : i < (levelsTo r b).size := by simp; omega
  rw [getElem!_pos (levelsTo r b) i hx]
  simp only [levelsTo,List.getElem_toArray,List.getElem_map,List.getElem_range]

theorem read_levelsTo (hr : 3 ≤ r) (hn : phase r ≤ n) (b : ℕ) :
    readPositions (levelsTo r b) n = min (b+allowance r) (level r n) := by
  have hlo := excess_lower hr hn
  rw [readPositions,levelsTo_size]
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro i hi
    have hi' := mem_range.mp hi
    rw [levelsTo_eq (by omega)]
    split
    next h =>
      have := (start_iff hr).mp h
      unfold level
      omega
    next => omega
  · let i := min (b+allowance r) (level r n)
    have hb : i ≤ b+allowance r := min_le_left _ _
    have hm : i ∈ range (b+allowance r+1) := mem_range.mpr (by omega)
    have hv := Finset.le_sup (f := fun j =>
      if 0 < (levelsTo r b)[j]! ∧ (levelsTo r b)[j]! ≤ n then j else 0) hm
    have hx : (i : ℤ) - allowance r ≤ excess r n := by unfold i level; omega
    rw [levelsTo_eq hb,ite_eq_left ((start_iff hr).mpr ⟨hn,hx⟩)] at hv
    exact hv

/-- All orders beyond the cutoff from one row and a list of positions.
This includes the smaller leading shift with an arbitrarily negative
correction. The size of the list depends on the chosen leading row. -/
theorem one_row_formula (hr : 3 ≤ r) (hn : phase r ≤ n) (hd : Leads (plain r) D) :
    erdos_1011.answer r n = max (D.eval r n)
      (T (n-d r) + 1 + readPositions (levelsTo r (capLevel r D)) n - allowance r) := by
  have hlo := excess_lower hr hn
  have hle : D.eval r n ≤ query (plain r) r n := Finset.le_sup (f := fun E => E.eval r n) hd.mem
  rw [← answer_two_sizes hr hn] at hle
  rw [read_levelsTo hr hn]
  by_cases hv : (capLevel r D : ℤ) < excess r n
  · have := above_cap hr hn hd hv
    unfold level excess at *
    omega
  · unfold level excess at *
    omega

theorem plain_leader (hr : 3 ≤ r) : ∃ D, Leads (plain r) D := by
  obtain ⟨D,hD⟩ := leader_exists (catalog_nonempty hr)
  obtain ⟨E,hE,_⟩ := hD.represented hr
  exact leader_exists ⟨E,hE⟩

end Erdos1011
