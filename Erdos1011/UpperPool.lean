import Erdos1011.Pruned

/-!
# Discarding large families at the upper core order

If a side can be enlarged at no cost in the base split, we pad the
improved pair and reduce a second time at the smaller core order.
Otherwise the private-neighbor bound applies to each of the two sides.
The double Mycielski bound then limits the size of any winning row.
-/

namespace Erdos1011
open Finset SimpleGraph
variable {r n m : ℕ} {E : Entry}

theorem peak_increasing {a b u v : ℕ} (ha : a ≤ u) (hb : b ≤ v) (t : ℕ) :
    peak a b 1 t ≤ peak u v 1 t := by
  obtain ⟨x,y,hxy,hv⟩ := peak_attained a b 1 t le_rfl
  rw [← hv,← hxy]
  exact (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_right x ha) (Nat.mul_le_mul_right y hb)) _).trans
    (peak_le _ _ _ _ _ le_rfl)

theorem Row.pruned_small (hr : 3 ≤ r) (hn : phase r ≤ n)
    (F : Row m) (hm : m = height (r-2)) (h : F.valid r) (hw : F.width ≤ n) :
    F.value n + 1 ≤ query (pruned r) r n := by
  have hf := F.balanced_smallest hr h hm
  have hd := two_le_d hr
  have hp : 0 < m := by unfold d at hd; omega
  rw [← F.clear_value h hf hp]
  obtain ⟨x,hx⟩ := Code.onto F
  let X : Seed m := (x.1,x.2.1,x.2.2.1)
  have he : Code.row (Seed.code X) = F.clear := by rw [← hx]; rfl
  have hh : Code.toEntry (Seed.code X) ∈ plain r := mem_plain.mpr
    ⟨m,by simp [hm],X,he.symm ▸ F.clear_valid h,rfl⟩
  have hact := (plain_active hr hn hh).mpr (by
    change (Code.row (Seed.code X)).width ≤ n
    rw [he]
    exact hw)
  have hu := pruned_lower hr hn hh hm hact
  have hsize : r*m ≤ (r-2)*n := hact.1
  rw [Code.eval_eq,he,ite_eq_left ⟨hsize,show F.clear.width ≤ n from hw⟩] at hu
  exact hu

theorem pruned_upper (hr : 3 ≤ r) (hn : phase r ≤ n)
    (he : E ∈ plain r) (hm : E.m = d r) (ha : E.active r n)
    (hwin : erdos_1011.answer r n = E.eval r n) :
    E.eval r n ≤ query (pruned r) r n := by
  classical
  have hc' : -(allowance r : ℤ) ≤ E.correction := by
    have hu := Entry.eval_le_final ha (catalog_bounds (plain_sub r he)).1
    have hl := excess_lower hr hn
    rw [Entry.finalValue,plain_shift he,hm] at hu
    unfold excess at hl
    omega
  have hsmall (hu : E.correction + (max E.a E.b : ℕ) ≤ (budgetAt E.m r : ℤ)) :
      E.eval r n ≤ query (pruned r) r n := by
    have h : E ∈ pruned r := mem_pruned.mpr ⟨he,by
      rw [familyCap,ite_eq_left hm]
      exact le_min (plain_side he) (by omega)⟩
    exact Finset.le_sup (f := fun X => X.eval r n) h
  have hw := plain_width he
  obtain ⟨i,_,x,hx,rfl⟩ := mem_plain.mp he
  let R := Code.row (Seed.code x)
  let A := Code.toEntry (Seed.code x)
  have hp : A.a = R.P.card := by
    rw [Row.first_size]
    simp only [A,Code.toEntry,R,Code.row,gainL,Code.indicator_eq]
  have hq : A.b = R.Q.card := by
    rw [Row.second_size]
    simp only [A,Code.toEntry,R,Code.row,gainR,Code.indicator_eq]
  have hb : A.base = R.base.edgeSet.ncard := by
    rw [Row.base_edges]
    simp only [A,Code.toEntry,R,Code.row,baseCount,Code.indicator_eq,Code.edges_eq]
  have hv : Fintype.card R.Domain = A.width := by
    change Fintype.card (Fin i ⊕ ↥R.left ⊕ ↥R.right) = i + R.left.card + R.right.card
    simp [add_assoc]
  obtain ⟨hP,hQ,hdj⟩ := R.split hx
  obtain ⟨eq,ep⟩ := R.essential_families hr hx rfl rfl
  have ht : R.base.CliqueFree 3 := by
    obtain ⟨ht,_,_,_,_,_,_,hl,hq,_⟩ := hx
    exact completed_free ht (fun u => hl _ u.property) (fun v => hq _ v.property)
  have hc := R.base_color (by omega : 0 < r) hx
  change A.width = A.m + A.a + A.b at hw
  rw [hp,hq] at hw
  by_cases hmax : ∀ L M : Finset R.Domain, Stable R.base L → Stable R.base M →
      Disjoint L M → R.P.card ≤ L.card → R.Q.card ≤ M.card →
      L.card+M.card ≤ R.P.card+R.Q.card
  · have hub := side_cost R.base R.P R.Q ht hc hP hQ hdj hr ep eq hmax (hw.symm.trans hv.symm)
    apply hsmall
    change A.correction + (max A.a A.b : ℕ) ≤ (budgetAt A.m r : ℤ)
    rw [Entry.correction,hb,hp,hq]
    omega
  · push Not at hmax
    obtain ⟨L,M,hl,hM,hlm,hu,hw',hs⟩ := hmax
    have hu' : L.card + M.card ≤ Fintype.card R.Domain := by
      rw [← card_union_of_disjoint hlm]
      exact card_le_univ _
    have hprof : Profile r (Fintype.card R.Domain - (L.card+M.card))
        ((R.base.edgeSet.ncard : ℤ) - ↑(L.card * M.card)) :=
      ⟨R.Domain,inferInstance,R.base,L,M,ht,hc,hl,hM,hlm,by omega,rfl⟩
    have hmin := hprof.height_le
    change A.m = d r at hm
    have hsize : height (r-2) + L.card + M.card = Fintype.card R.Domain := by
      unfold d at hm
      omega
    obtain ⟨l,hmin',F,hF,hwidth,hle⟩ :=
      recenter_split hr R.base ht hc L M hl hM hlm hsize (hv.le.trans ha.2)
    have hstep := peak_increasing hu hw' (n-Fintype.card R.Domain)
    have hval := F.pruned_small hr hn hmin' hF hwidth
    change A.eval r n ≤ _
    rw [Entry.eval,ite_eq_left (show r*A.m ≤ (r-2)*n ∧ A.width ≤ n from ha),hb,hp,hq,← hv]
    omega

theorem pruned_eq (hr : 3 ≤ r) (hn : phase r ≤ n) :
    query (pruned r) r n = erdos_1011.answer r n := by
  apply le_antisymm
  · rw [answer_two_sizes hr hn]
    exact Finset.sup_mono fun _ h => (mem_pruned.mp h).1
  obtain ⟨E,he,ha,hw⟩ := plain_winner hr hn
  rw [hw]
  rcases (short_orders hr (plain_sub r he)).1 with hm | hm
  · exact pruned_lower hr hn he hm ha
  · exact pruned_upper hr hn he hm ha hw

end Erdos1011
