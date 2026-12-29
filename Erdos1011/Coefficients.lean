import Erdos1011.Program

/-!
# Reading off the constants without the exceptional orders

In the two-order table choose the smaller core size that occurs and the
largest correction at that size. The resulting pair optimizes the profile
over every triangle-free graph at every order, and it gives the final
quadratic. The table for the initial orders is unnecessary for this step.
-/

namespace Erdos1011
open Finset

variable {r n : ℕ} {D E : Entry}

theorem plain_sub_full (r : ℕ) : plain r ⊆ catalog r (cutoff r) := by
  intro E h
  obtain ⟨m,hm,x,hx,rfl⟩ := catalog_mem.mp (plain_sub r h)
  exact catalog_mem.mpr ⟨m,by unfold d at hm; unfold cutoff; omega,x,hx,rfl⟩

theorem plain_winner (hr : 3 ≤ r) (hn : phase r ≤ n) :
    ∃ E ∈ plain r, E.active r n ∧ erdos_1011.answer r n = E.eval r n := by
  have hp := answer_pos_phase hr hn
  rw [answer_two_sizes hr hn] at hp ⊢
  have h : (plain r).Nonempty := by
    by_contra ht
    rw [query,not_nonempty_iff_eq_empty.mp ht] at hp
    simp at hp
  obtain ⟨E,hE,he⟩ := exists_mem_eq_sup _ h (fun E => E.eval r n)
  refine ⟨E,hE,?_,he⟩
  by_contra ha
  change ¬(r*E.m ≤ (r-2)*n ∧ E.width ≤ n) at ha
  have hq : query (plain r) r n = E.eval r n := he
  rw [hq,Entry.eval,ite_eq_right ha] at hp
  omega

theorem Leads.represented (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D) :
    ∃ E ∈ plain r, E.m = D.shift ∧ E.correction = D.correction := by
  let L := catalog r (cutoff r)
  let n := phase r + tailBound L D r + 2
  obtain ⟨E,hE,ha,he⟩ := plain_winner hr (show phase r ≤ n by unfold n;omega)
  have he' := plain_sub_full r hE
  have hs := hd.small E he'
  have ht := answer_after hr hd
    (show tailBound L D r ≤ n by unfold n;omega)
  have hu := Entry.eval_le_final ha (catalog_bounds he').1
  rw [he,Entry.finalValue] at ht
  unfold Entry.finalValue at hu
  have heq : E.shift = D.shift := by
    by_contra hne
    have hs' : D.shift + 2 * (E.correction-D.correction).toNat + 2 ≤ n := by
      have h := Finset.le_sup (f := fun F => (F.correction - D.correction).toNat) he'
      unfold n tailBound L
      omega
    have hew := E.shift_le_width.trans ha.2
    have hm := T_mono (show n-E.shift ≤ n-D.shift-1 by omega)
    have hv := T_add_one (n-D.shift-1)
    rw [show n-D.shift-1+1 = n-D.shift by omega] at hv
    omega
  have hc := hd.best E he' heq
  rw [heq] at hu
  exact ⟨E,hE,(plain_shift hE).symm.trans heq,by omega⟩

theorem Leads.plain_full (hr : 3 ≤ r) (he : Leads (plain r) E) :
    Leads (catalog r (cutoff r)) E := by
  obtain ⟨D,hD⟩ := leader_exists (catalog_nonempty hr)
  obtain ⟨F,hF,hg,hc⟩ := hD.represented hr
  have hmem := plain_sub_full r he.mem
  have eq : E.shift = D.shift := le_antisymm
    ((he.small F hF).trans_eq ((plain_shift hF).trans hg)) (hD.small E hmem)
  have hbest := he.best F hF ((plain_shift hF).trans (hg.trans eq.symm))
  refine ⟨hmem,?_,?_⟩
  · intro X hX
    rw [eq]
    exact hD.small X hX
  · intro X hX h
    exact (hD.best X hX (h.trans eq)).trans (hc ▸ hbest)

theorem upper_shift_iff (hr : 3 ≤ r) (hd : Leads (catalog r (cutoff r)) D) :
    D.shift = d r ↔ ¬∃ E ∈ plain r, E.m = height (r-2) := by
  constructor
  · rintro hs ⟨E,hE,he⟩
    have h := hd.small E (plain_sub_full r hE)
    rw [hs,plain_shift hE,he,d] at h
    omega
  · intro h
    obtain ⟨E,hE,he,_⟩ := hd.represented hr
    have hh := (short_orders hr (plain_sub r hE)).1
    exact he.symm.trans (hh.resolve_left (fun hm => h ⟨_,hE,hm⟩))

end Erdos1011
