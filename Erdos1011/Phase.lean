import Erdos1011.Interval

/-!
# Only two core orders beyond a polynomial cutoff

A minimum bipartizing deletion of an extremal graph has order either
h or h+1 once n is at least 6(h+1)^2−7(h+1)+12. Here h is the first
feasible order two colors lower. We keep the imbalance penalty of a row,
so we do not have to wait for all the best corrections to fit.
-/

namespace Erdos1011

open Finset SimpleGraph

/-- The order-independent upper end of the pair of shifts. -/
def d (r : ℕ) := height (r-2)+1

def phase (r : ℕ) := 6*(d r)^2 + 12 - 7*d r

variable {r n : ℕ}

theorem two_le_d (hr : 3 ≤ r) : 2 ≤ d r := by
  obtain ⟨W,_,hc⟩ := height_spec (r-2)
  have := le_chromaticNumber_iff_colorable.mp hc _ (colorable_of_fintype W)
  rw [Fintype.card_fin] at this
  unfold d
  omega

theorem phase_large (hr : 3 ≤ r) (hn : phase r ≤ n) : 11*d r ≤ n := by
  have ha := two_le_d hr
  unfold phase at hn
  have : 18*d r ≤ 6*(d r)^2+12 := by nlinarith
  omega

namespace CoreBound
open scoped Classical

private theorem cover_bound {V : Type} [Fintype V] (F : SimpleGraph V) (A : Finset V)
    (ha : Stable F A) : F.edgeSet.ncard + Fintype.card V*A.card ≤ (Fintype.card V)^2 := by
  let B := univ \ A
  have hdis : Disjoint A B := disjoint_sdiff_self_right
  have hu : A ∪ B = univ := union_sdiff_of_subset (subset_univ _)
  have hcard : A.card + B.card = Fintype.card V := by
    rw [← card_union_of_disjoint hdis,hu,card_univ]
  have hmax : links F B univ ≤ B.card * Fintype.card V := by
    unfold links
    calc
      _ ≤ ∑ _ ∈ B, ∑ _ : V, (1 : ℕ) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> decide
      _ = _ := by simp
  have ht := links_univ F
  rw [← hu,links_union_left F hdis,links_union_right F _ hdis,links_zero ha,
    links_comm F A B,links_union_right F _ hdis] at ht
  rw [← hu,links_union_right F _ hdis] at hmax
  have hw : Fintype.card V*A.card+B.card*Fintype.card V=(Fintype.card V)^2 := by
    rw [mul_comm _ A.card,← add_mul,hcard,pow_two]
  omega

theorem split_upper {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (ht : H.CliqueFree 3)
    (S P Q : Finset V) (hsp : Disjoint S P) (hsq : Disjoint S Q)
    (hpq : Disjoint P Q) (hcov : S ∪ P ∪ Q = univ) (hl : Stable H P) (hr' : Stable H Q)
    (hx : Expands H S P) (hy : Expands H S Q) :
    H.edgeSet.ncard ≤ P.card*Q.card + S.card^2 := by
  obtain ⟨A,hA,hE⟩ := bound_edges H ht S P Q hsp hsq hpq hcov hl hr' hx hy
  have h := cover_bound _ A hA
  rw [show Fintype.card ↥(↑S : Set V) = S.card from Fintype.card_coe S] at h
  omega

private theorem numerical_phase {e p q s u n : ℕ}
    (hu : 2 ≤ u) (hn : 6*u^2+12 ≤ n+7*u) (hs : 3*s ≤ 8*u) (hw : s+p+q=n)
    (hlo : n^2+24*u ≤ 17+4*e+2*u*n+7*u^2) (hhi : e ≤ p*q+s^2) : s ≤ u := by
  by_contra! h
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h.le
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ 2*u := by omega
  have hm : 4*e+2*n*s ≤ n^2+5*s^2 := by
    rw [← hw]
    nlinarith [sq_nonneg ((p : ℤ) - q)]
  have he : 2*n*t + 24*u ≤ 17+7*u^2+5*(u+t)^2 := by
    rw [ht] at hm
    nlinarith
  have hl : 5*t+24*u ≤ 12*u^2+17 := by nlinarith
  have hc : (5*t+24*u)*t+(12*u^2+17) ≤ (12*u^2+17)*t+(5*t+24*u) := by
    have cross {a b c d : ℕ} (h : a ≤ b) (h' : c ≤ d) :
        a*d+b*c ≤ a*c+b*d := by nlinarith only [h,h']
    linarith only [cross hl ht1]
  nlinarith [Nat.mul_le_mul_right t hn]

theorem minimum_phase (hr : 3 ≤ r) (hn : phase r ≤ n)
    (H : SimpleGraph (Fin n)) (ht : H.CliqueFree 3) (hc : r ≤ H.chromaticNumber)
    (he : ∀ U : SimpleGraph (Fin n), U.CliqueFree 3 → r ≤ U.chromaticNumber →
      U.edgeSet.ncard ≤ H.edgeSet.ncard)
    (S P Q : Finset (Fin n))
    (hsp : Disjoint S P) (hsq : Disjoint S Q) (hpq : Disjoint P Q)
    (hcov : S ∪ P ∪ Q = univ) (hl : Stable H P) (hr' : Stable H Q)
    (hnl : P.Nonempty) (hnr : Q.Nonempty)
    (hmax : ∀ L R : Finset (Fin n), Stable H L → Stable H R → Disjoint L R →
      L.Nonempty → R.Nonempty → L.card + R.card ≤ P.card + Q.card) :
    (H.induce (↑S : Set (Fin n))).chromaticNumber = ↑(r-2 : ℕ) ∧ S.card ≤ d r ∧
    S.card + P.card + Q.card = n ∧ H.edgeSet.ncard ≤ P.card * Q.card + S.card^2 := by
  obtain ⟨W,htW,hcW⟩ := height_spec (r-2)
  have hn' := phase_large hr hn
  obtain ⟨heq,_,hs⟩ := minimum_core_eleven hr W htW hcW hn' H ht hc he S P Q
    hsp hsq hpq hcov hl hr' hnl hnr hmax
  obtain ⟨hx,hy,hcard,_⟩ := split_estimates hr H ht hc S P Q hsp hsq hpq hcov hl hr'
    hnl hnr hmax
  have hh := split_upper H ht S P Q hsp hsq hpq hcov hl hr' hx hy
  refine ⟨heq,?_,hcard,hh⟩
  obtain ⟨U,htU,hcU,hu⟩ := exact_double_comparison hr W htW hcW
    (show 5*height (r-2)+3 ≤ n by unfold d at hn'; omega)
  have hu' := he U htU hcU
  unfold phase at hn
  apply numerical_phase (two_le_d hr) (by omega : 6*d r^2+12 ≤ n+7*d r) hs hcard _ hh
  unfold d
  omega

end CoreBound
end Erdos1011
