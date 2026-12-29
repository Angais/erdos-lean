import ErdosNotes.P19.AllSizes

/-!
# Improvements when an orbit or a pair can share colors

One can deduct the full surplus of a separately colored invariant
subfamily. For a line of size k with nontrivial translation stabilizer
this saves k − 2 colors. For distinct exceptional orbits with plane sizes
p and q it saves min(p,q) − 2 colors.
-/

set_option autoImplicit false

namespace Erdos19
open Grouping

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Deduct the savings achieved on any invariant subfamily. -/
theorem subfamily_savings (F : Set (Set G)) (hl : Linear F) (ht : Stable F)
    (hs : ∀ l ∈ F, 2 ≤ Nat.card l) {A : Set (Set G)} (ha : A ⊆ F) (hta : Stable A)
    {k : ℕ} (hc : Colorable A k) :
    Colorable F (Nat.card (nbrs F) + 1 + k - Nat.card (nbrs A)) := by
  have hr : F \ A ⊆ F := Set.sdiff_subset
  have htr := stable_sdiff ht hta
  have hd := separate hl ha hr hta htr Set.disjoint_sdiff_right
  have hin : nbrs A ∪ nbrs (F \ A) ⊆ nbrs F := by
    rintro x (⟨l,h,hx⟩|⟨l,h,hx⟩)
    · exact ⟨l,ha h,hx⟩
    exact ⟨l,h.1,hx⟩
  have hle := Set.ncard_le_ncard hin
  rw [Set.ncard_union_eq hd] at hle
  have h := hc.combine (abelian_efl_full _ (sub_linear hl hr) htr (fun l h => hs l h.1))
  rw [Set.union_sdiff_cancel ha] at h
  apply h.enlarge
  change k + (Nat.card (nbrs (F \ A)) + 1) ≤ Nat.card (nbrs F) + 1 + k - Nat.card (nbrs A)
  simp only [Nat.card_coe_set_eq]
  omega

private theorem line_cost (l : Set G) (hs : 2 ≤ Nat.card l) :
    Nat.card l ≤ Nat.card (nbrs (orb l)) + 1 := by
  have hn : l.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.card_coe_set_eq, Set.ncard_empty] at hs
    omega
  obtain ⟨a,ha⟩ := hn
  let f : G → G := fun x => x - a
  have inj : Function.Injective f := fun _ _ e => sub_left_inj.mp e
  have hin : f '' l ⊆ insert 0 (nbrs (orb l)) := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases h : x = a
    · exact Or.inl (h ▸ sub_self a)
    exact Or.inr ⟨l,self_mem_orb l,sub_ne_zero.mpr h,x,hx,a,ha,rfl⟩
  have le := (Set.ncard_le_ncard hin).trans (Set.ncard_insert_le 0 _)
  rw [Set.ncard_image_of_injective l inj] at le
  exact le

/-- A line of size k with a nontrivial stabilizer reduces the bound by k − 2. -/
theorem nonfree_savings (F : Set (Set G)) (hl : Linear F) (ht : Stable F)
    (hs : ∀ l ∈ F, 2 ≤ Nat.card l) (l : Set G) (h : l ∈ F)
    (hn : ¬ Function.Injective (fun g : G => tr g l)) :
    Colorable F (Nat.card (nbrs F) + 3 - Nat.card l) := by
  have ha := orb_subset ht h
  have hc := nonfree_one l (sub_linear hl ha) hn
  have hle := line_cost l (hs l h)
  apply (subfamily_savings F hl ht hs ha (orb_stable l) hc).enlarge
  omega

/-- If two distinct exceptional orbits have plane sizes p and q, the
combined palette uses at most D + 3 − min(p,q) colors. -/
theorem pair_savings (F : Set (Set G)) (hl : Linear F) (ht : Stable F)
    (hs : ∀ l ∈ F, 2 ≤ Nat.card l)
    (l m : Set G) (hlf : l ∈ F) (hmf : m ∈ F) (hm : m ∉ orb l)
    (hls : 3 ≤ Nat.card l) (hms : 3 ≤ Nat.card m)
    (he : Exceptional l) (hf : Exceptional m) :
    Colorable F (Nat.card (nbrs F) + 3 -
      min (Nat.card (diff l)+1) (Nat.card (diff m)+1)) := by
  have hla := orb_subset ht hlf
  have hma := orb_subset ht hmf
  have hsub := Set.union_subset hla hma
  have hd : Disjoint (diff l) (diff m) :=
    (separate hl hla Set.sdiff_subset (orb_stable l) (stable_sdiff ht (orb_stable l))
      Set.disjoint_sdiff_right).mono (diff_subset_nbrs (self_mem_orb l))
      (diff_subset_nbrs (show m ∈ F \ orb l from ⟨hmf,hm⟩))
  have hc := exceptional_two_sharp l m hls hms (sub_linear hl hsub) he hf hd
  have hst : Stable (orb l ∪ orb m) := by
    rintro a (h|h) g
    · exact Or.inl (orb_stable l _ h g)
    exact Or.inr (orb_stable m _ h g)
  have hin : diff l ∪ diff m ⊆ nbrs (orb l ∪ orb m) := Set.union_subset
    (diff_subset_nbrs (Or.inl (self_mem_orb l)))
    (diff_subset_nbrs (Or.inr (self_mem_orb m)))
  have hle := Set.ncard_le_ncard hin
  rw [Set.ncard_union_eq hd] at hle
  apply (subfamily_savings F hl ht hs hsub hst hc).enlarge
  simp only [Nat.card_coe_set_eq]
  omega

#print axioms Erdos19.nonfree_savings
#print axioms Erdos19.pair_savings

end Erdos19
