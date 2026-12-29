import Erdos1011.Packed

/-!
# Size bounds and an exact stabilization test

Each stored position fits in 2d+4 bits, regardless of which shift
wins. The bound on the number of positions is quadratic for the larger
shift. For the smaller shift the upper bound also depends on the
balancing point and correction of a best row.
-/

namespace Erdos1011
open Finset
variable {r n j i : ℕ} {D E : Entry}

theorem capLevel_upper (hr : 3 ≤ r) (hd : Leads (plain r) D) :
    capLevel r D ≤ (d r)^2 + (if D.m = d r then 0 else 2^height (r-2)) := by
  unfold capLevel
  split
  · exact Nat.le_refl _
  rename_i h
  have hm := (short_orders hr (plain_sub r hd.mem)).1.resolve_right h
  have hc := (hd.plain_full hr).correction_upper hr
  rw [← Nat.cast_pow,plain_shift hd.mem] at hc
  have hw := plain_side hd.mem
  have hu : D.m^2 ≤ (d r)^2 := Nat.pow_le_pow_left (by unfold d;omega) _
  rw [hm] at hw
  omega

theorem plain_cost (h : D ∈ plain r) : -(↑((2^D.m : ℕ)^2) : ℤ) ≤ D.correction := by
  have hs := plain_side h
  have h1 := (max_le_iff.mp hs).1
  have h2 := (max_le_iff.mp hs).2
  have hh := Nat.mul_le_mul h1 h2
  rw [← pow_two] at hh
  unfold Entry.correction
  omega

def storeLimit (r : ℕ) := max (phase r) (d r + 2*((d r)^2 + (2^d r)^2))

theorem store_bits (hr : 3 ≤ r) : storeLimit r < 2^(2*d r + 4) := by
  have h : d r < 2 ^ d r := Nat.lt_two_pow_self
  have hd' := two_le_d hr
  have he : 2^(2*d r + 4) = 16*(2^d r)^2 := by rw [pow_add,pow_mul' 2]; ring
  rw [he,storeLimit,max_lt_iff,phase]
  constructor
  · apply (Nat.sub_le _ _).trans_lt
    nlinarith
  · nlinarith

theorem start_bound (hr : 3 ≤ r) (hd : Leads (plain r) D) (v : ℤ)
    (hv : v ≤ (capLevel r D : ℤ)) : start r v ≤ storeLimit r := by
  have hh := plain_side hd.mem
  have hb := plain_bend hd.mem
  have hw : D.width ≤ D.bend := Nat.le_add_right _ _
  have hm := (catalog_bounds (plain_sub r hd.mem)).2.2.1
  have hsm := Nat.pow_le_pow_right (show (0:ℕ) < 2 by decide) hm
  have hpow : 2^d r ≤ (2^d r)^2 := Nat.le_self_pow (by decide) _
  by_cases hx : D.m = d r
  · have hs : D.shift = d r := (plain_shift hd.mem).trans hx
    apply (upper_start_bound hr (hd.plain_full hr) hs v).trans
    unfold storeLimit
    omega
  have ha : D.reaches r v := .inl hx
  have hc : D.first r v ∈ candidates r v :=
    mem_image.mpr ⟨D,mem_filter.mpr ⟨hd.mem,ha⟩,rfl⟩
  have hp := plain_cost hd.mem
  have hu : (2^D.m)^2 ≤ (2^d r)^2 := Nat.pow_le_pow_left hsm _
  rw [capLevel,ite_eq_right hx] at hv
  rw [start,dite_eq_left (show (candidates r v).Nonempty from ⟨_,hc⟩)]
  apply (Finset.min'_le _ _ hc).trans
  rw [Entry.first,ite_eq_right hx,storeLimit]
  split <;> omega

theorem level_bits (hr : 3 ≤ r) (hd : Leads (plain r) D)
    (hi : i < (levelsTo r (capLevel r D)).size) :
    (levelsTo r (capLevel r D))[i]! < 2^(2*d r + 4) := by
  rw [levelsTo_size] at hi
  rw [levelsTo_eq (by omega)]
  exact (start_bound hr hd _ (by omega)).trans_lt (store_bits hr)

/-- In the upper-shift case the first order at which the final level
is reached after the cutoff is exactly the permanent onset there. -/
theorem onset_upper (hr : 3 ≤ r) (hd : Leads (plain r) D) (hs : D.shift = d r)
    (hn : phase r ≤ n) :
    start r D.correction ≤ n ↔
      ∀ j ≥ n, (erdos_1011.answer r j : ℤ) = D.finalValue j := by
  have hf := hd.plain_full hr
  have hle (i : ℕ) (hi : phase r ≤ i) : excess r i ≤ D.correction := by
    let j := i + tailBound (catalog r (cutoff r)) D r
    have hu := excess_mono hr hi (Nat.le_add_right i (tailBound (catalog r (cutoff r)) D r))
    have ht := answer_after hr hf (show tailBound (catalog r (cutoff r)) D r ≤ j by
      unfold j;omega)
    rw [Entry.finalValue,hs] at ht
    change excess r i ≤ excess r j at hu
    unfold excess at *
    omega
  have hpos : 0 < start r D.correction := by
    let j := phase r + tailBound (catalog r (cutoff r)) D r
    have ht := answer_after hr hf (show tailBound (catalog r (cutoff r)) D r ≤ j by
      unfold j;omega)
    rw [Entry.finalValue,hs] at ht
    exact ((start_iff hr (n := j) (v := D.correction)).mpr
      ⟨Nat.le_add_right _ _,by unfold excess; omega⟩).1
  constructor
  · intro hn' j hj
    have hhi := ((start_iff hr).mp ⟨hpos,hn'.trans hj⟩).2
    have hlo := hle j (hn.trans hj)
    rw [Entry.finalValue,hs]
    unfold excess at *
    omega
  · intro h
    have hh := h n le_rfl
    rw [Entry.finalValue,hs] at hh
    exact ((start_iff hr (n := n) (v := D.correction)).mpr ⟨hn,by unfold excess;omega⟩).2

end Erdos1011
