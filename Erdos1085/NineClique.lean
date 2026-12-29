import Erdos1085.NineSingles
import Erdos1085.GeneralParity

/-!
# Four pairwise nonorthogonal singletons are impossible

After removing the orthogonal class and the four singletons, every
remaining line has degree two. These lines are perpendicular to two
distinct singleton lines, so the residual configuration attains the
two-lines-per-dimension bound in odd dimension.
-/

set_option autoImplicit false
open Classical
open scoped Finset
open Module (finrank)
namespace Erdos1085.Nine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {V I : Finset E}

theorem clique_false (hV : Config V) (hI : MaxInd V I)
    (hs : #I + 1 = finrank ℝ E) (hc : #(singles V I) = 4)
    (hr : ∀ x ∈ V \ I, x ∉ singles V I → #(hit I x) = 2)
    (hcl : ∀ x ∈ singles V I, ∀ y ∈ singles V I, x ≠ y → inner ℝ x y ≠ 0) : False := by
  let W := (V \ I) \ singles V I
  have hW : W ⊆ V := fun _ h => Finset.sdiff_subset (Finset.sdiff_subset h)
  have hS : singles V I ⊆ V \ I := Finset.filter_subset _ _
  have hSV := hS.trans (show V \ I ⊆ V from Finset.sdiff_subset)
  have hwo : ∀ y ∈ W, ∀ x ∈ singles V I, inner ℝ x y = 0 := clique_orth hV hI hc hcl
  have hdeg : ∀ y ∈ W, #(nbr W y) = 2 := by
    intro y hy
    obtain ⟨hy', hyS⟩ := Finset.mem_sdiff.mp hy
    have hyI := (Finset.mem_sdiff.mp hy').2
    have hsplit : nbr V y = nbr W y ∪ hit I y := by
      ext z
      rw [mem_nbr, Finset.mem_union, mem_nbr, mem_hit]
      constructor
      · rintro ⟨hz, hne, hn⟩
        by_cases hi : z ∈ I
        · exact Or.inr ⟨hi, hn⟩
        have hzS : z ∉ singles V I := by
          intro h
          exact hn ((real_inner_comm _ _).trans (hwo y hy z h))
        exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, hi⟩, hzS⟩, hne, hn⟩
      · rintro (⟨hz, hne, hn⟩ | ⟨hz, hn⟩)
        · exact ⟨hW hz, hne, hn⟩
        · exact ⟨hI.sub hz, fun h => hyI (h ▸ hz), hn⟩
    have hdis : Disjoint (nbr W y) (hit I y) := by
      refine Finset.disjoint_left.mpr ?_
      intro z hz hzi
      have hz' := Finset.sdiff_subset (mem_nbr.mp hz).1
      exact (Finset.mem_sdiff.mp hz').2 (mem_hit.mp hzi).1
    have hreg := hV.reg y (hW hy)
    rw [hsplit, Finset.card_union_of_disjoint hdis, hr y hy' hyS] at hreg
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < #(singles V I) by omega)
  have hpair : ({x, y} : Finset E) ⊆ singles V I :=
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have hdrop := finrank_drop hW (hpair.trans hSV) (fun w hw z hz => hwo w hw z (hpair hz))
  rw [Finset.coe_pair, finrank_pair (hV.unit x (hSV hx)) (hV.unit y (hSV hy))
    hxy.symm (fun h => hV.neg x (hSV hx) (h ▸ hSV hy))] at hdrop
  have hdim := Submodule.finrank_le (Submodule.span ℝ (V : Set E))
  have hsize : #W = 2 * (finrank ℝ E - 2) := by
    have h₁ := Finset.card_sdiff_add_card_eq_card hI.sub
    have h₂ : #W + #(singles V I) = #(V \ I) := Finset.card_sdiff_add_card_eq_card hS
    have h₃ := hV.card
    omega
  have he := general_parity_two W (fun w hw => hV.unit w (hW hw))
    (fun w hw hn => hV.neg w (hW hw) (hW hn)) (finrank ℝ E - 2) (by omega) hsize (by
      rw [dn, Finset.sum_const_nat hdeg]
      omega)
  have h₁ := Nat.even_iff.mp he
  have h₂ := Nat.odd_iff.mp hV.odd
  omega

end Erdos1085.Nine
