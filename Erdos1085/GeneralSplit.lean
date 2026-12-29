import Erdos1085.Orthogonal

/-!
# Removing a class of nonorthogonality degree at most one

Choose a subset I minimizing the number of ordered edges inside I plus
three times the number of vertices left outside. Removing a vertex from I
shows that its internal degree is at most one. Adding an outside vertex
shows that it has at least two neighbors in I.
-/

set_option autoImplicit false
open Classical
open scoped Finset

namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every vertex outside the selected class loses at least two neighbors
when the class is removed. -/
theorem general_split (V : Finset E) :
    ∃ I ⊆ V, (∀ v ∈ I, #(nbr I v) ≤ 1) ∧
      (∀ v ∈ V \ I, #(nbr (V \ I) v) + 2 ≤ #(nbr V v)) := by
  obtain ⟨I, hi, hmin⟩ := V.powerset.exists_min_image
    (fun J => dn J + 3 * #(V \ J)) ⟨V, Finset.mem_powerset.mpr (Finset.Subset.refl V)⟩
  have hI := Finset.mem_powerset.mp hi
  have optimal : ∀ J ⊆ V, dn I + 3 * #J ≤ dn J + 3 * #I := by
    intro J hJ
    have := hmin J (Finset.mem_powerset.mpr hJ)
    have h₁ := Finset.card_sdiff_add_card_eq_card hI
    have h₂ := Finset.card_sdiff_add_card_eq_card hJ
    omega
  have step : ∀ J : Finset E, ∀ v ∈ J, dn J = dn (J.erase v) + 2 * #(nbr J v) := by
    intro J v hv
    have hn : v ∉ nbr J v := fun h => (mem_nbr.mp h).2.1 rfl
    have hd := dn_delete (Finset.singleton_subset_iff.mpr hv)
    rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sdiff_singleton_eq_erase,
      Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hn] at hd
    omega
  refine ⟨I, hI, ?_, ?_⟩
  · intro v hv
    have hm := optimal (I.erase v) ((Finset.erase_subset _ _).trans hI)
    have hc := Finset.card_erase_add_one hv
    have hd := step I v hv
    omega
  · intro v hv
    obtain ⟨hvV, hvI⟩ := Finset.mem_sdiff.mp hv
    have hm := optimal (insert v I) (Finset.insert_subset hvV hI)
    have hc := Finset.card_insert_of_notMem hvI
    have hd := step (insert v I) v (Finset.mem_insert_self _ _)
    have hn : nbr (insert v I) v = nbr I v := by
      ext w
      simp only [mem_nbr, Finset.mem_insert]
      tauto
    rw [Finset.erase_insert hvI, hn] at hd
    have hs : nbr I v ⊆ nbr V v := by
      intro w hw
      obtain ⟨hwI, hwv, hne⟩ := mem_nbr.mp hw
      exact mem_nbr.mpr ⟨hI hwI, hwv, hne⟩
    have hdif : nbr V v \ nbr I v = nbr (V \ I) v := by
      ext w
      simp only [mem_nbr, Finset.mem_sdiff]
      tauto
    have he := Finset.card_sdiff_add_card_eq_card hs
    rw [hdif] at he
    omega

#print axioms general_split

end Erdos1085
