import Erdos1011.Threshold

/-!
The three-colour threshold as a closed evaluation. For the upper bound,
either all degree sums on edges are at most `n - 2` or the two neighbourhoods
of some edge leave at most one vertex. For attainment, take the padded
Mycielski construction on a single edge.
-/

namespace Erdos1011
open SimpleGraph Finset CoreBound

variable {n : ℕ}

private lemma failed_cut (G : SimpleGraph (Fin n)) (hc : ↑(3 : ℕ) ≤ G.chromaticNumber)
    (P : Fin n → Prop) : ∃ x y, G.Adj x y ∧ (P x ↔ P y) := by
  classical
  by_contra h
  let c : Fin n → Bool := fun x ↦ decide (P x)
  have legal : ∀ {x y}, G.Adj x y → c x ≠ c y := by
    intro x y he hh
    exact h ⟨x, y, he, by simpa [c] using hh⟩
  have := le_chromaticNumber_iff_colorable.mp hc _ (Coloring.mk c legal).colorable
  simp at this

/-- A non-bipartite triangle-free graph has at least five vertices. -/
theorem five_le_of_three (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (hc : ↑(3 : ℕ) ≤ G.chromaticNumber) : 5 ≤ n := by
  have chain : ∃ a b c, G.Adj b a ∧ G.Adj b c ∧ a < b ∧ b < c := by
    obtain ⟨x,y,hxy,he⟩ := failed_cut G hc (fun i ↦ ∃ j, G.Adj i j ∧ i < j)
    rcases lt_or_gt_of_ne hxy.ne with h|h
    · obtain ⟨z,hz,h'⟩ := he.mp ⟨y,hxy,h⟩
      exact ⟨x,y,z,hxy.symm,hz,h,h'⟩
    · obtain ⟨z,hz,h'⟩ := he.mpr ⟨x,hxy.symm,h⟩
      exact ⟨y,x,z,hxy,hz,h,h'⟩
  obtain ⟨a,b,c,hba,hbc,hab,hbc'⟩ := chain
  obtain ⟨x,y,hxy,he⟩ := failed_cut G hc (G.Adj b)
  have hx : ¬ G.Adj b x := fun h ↦ no_triangle ht h (he.mp h) hxy
  have hy : ¬ G.Adj b y := mt he.mpr hx
  have outside : ∀ z, ¬ G.Adj b z → z ≠ b → z ∉ ({a,b,c} : Finset (Fin n)) := by
    intro z hz hne h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact hz hba
    · exact hne rfl
    · exact hz hbc
  have dis : Disjoint ({x,y} : Finset (Fin n)) {a,b,c} := by
    refine disjoint_left.mpr ?_
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact outside _ hx (fun h ↦ hy (h ▸ hxy))
    · obtain rfl := mem_singleton.mp hz
      exact outside _ hy (fun h ↦ hx (h ▸ hxy.symm))
  have hthree : #({a,b,c} : Finset (Fin n)) = 3 :=
    card_eq_three.mpr ⟨a,b,c,hab.ne,(hab.trans hbc').ne,hbc'.ne,rfl⟩
  have hcard := card_le_univ (({x,y} : Finset (Fin n)) ∪ {a,b,c})
  rw [card_union_of_disjoint dis, card_pair hxy.ne, hthree, Fintype.card_fin] at hcard
  exact hcard

private lemma three_upper (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (hc : ↑(3 : ℕ) ≤ G.chromaticNumber) :
    G.edgeSet.ncard ≤ (n-1)^2/4 + 1 := by
  classical
  have hn := five_le_of_three G ht hc
  by_cases hd : ∀ i j, G.Adj i j → G.degree i + G.degree j + 2 ≤ n
  · by_cases hpos : 0 < G.edgeSet.ncard
    · have h := degree_bound G 2 hpos hd
      have eq : n^2 + 1 = (n-1)^2 + n*2 := by
        have h1 : n = (n-1) + 1 := by omega
        nlinarith
      omega
    · omega
  push Not at hd
  obtain ⟨i,j,hij,hd⟩ := hd
  obtain ⟨S,L,R,hsl,hsr,hlr,hcov,_,_,hl,hr,hx,hy,hcard,hd'⟩ :=
    minimum_split G ht hij
  have hs : S.card ≤ 1 := by omega
  have hc' := (core_chi_lower G hc S L R hcov hl hr).trans
    (G.induce (↑S : Set (Fin n))).chromaticNumber_le_card
  have hSC : Fintype.card ↥(↑S : Set (Fin n)) = S.card := Fintype.card_coe S
  have hS : S.card = 1 := by
    have := Nat.cast_le.mp hc'
    rw [hSC] at this
    omega
  obtain ⟨A,_,he⟩ := bound_edges G ht S L R hsl hsr hlr hcov hl hr hx hy
  have ha := card_le_univ A
  rw [hSC] at ha
  have st : CoreBound.Stable G S := fun _ h _ h' e ↦ e.ne (card_le_one.mp hs _ h _ h')
  have hz := links_zero st
  rw [links_self] at hz
  have prod : L.card * R.card ≤ (n-1)^2/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [show n - 1 = L.card + R.card by omega]
    rcases le_total L.card R.card with h|h <;>
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h <;> rw [hd] <;> nlinarith
  rw [hS, one_mul] at he
  omega

private lemma three_lower (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ ↑(3 : ℕ) ≤ G.chromaticNumber ∧
      (n-1)^2 / 4 + 1 ≤ G.edgeSet.ncard := by
  let F : SimpleGraph (Fin 2) := ⊤
  have ht : F.CliqueFree 3 := cliqueFree_of_card_lt (by simp)
  have hc : ↑(2 : ℕ) ≤ F.chromaticNumber := by simp [F, chromaticNumber_top]
  have he : F.edgeSet.ncard = 1 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    decide
  let a := (n-1)/2
  let t := a - 2
  let b := n - 4 - t
  have hi : ∀ x ∈ ({0} : Finset (Fin 2)), ∀ y ∈ ({0} : Finset (Fin 2)), ¬ F.Adj x y := by
    simp
  have hn' : Fintype.card (Fin 2) + (Fintype.card (Fin 2) + t) + b = n := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨G,hG,hk,hE⟩ := padded_mycielski F ht hc {0} hi (by omega : 1 ≤ b) hn'
  refine ⟨G,hG,hk,?_⟩
  rw [he, Fintype.card_fin, card_singleton] at hE
  have eq : (n-1)^2/4 = (2 + t) * (b + 1) := by
    rcases (show b + 1 = 2 + t ∨ b + 1 = 2 + t + 1 by omega) with hb|hb
    · have hh : (n-1)^2 = 4 * ((2+t)*(b+1)) := by
        rw [show n-1 = 2 * (2+t) by omega, hb]
        ring
      omega
    · have hh : (n-1)^2 = 4 * ((2+t)*(b+1)) + 1 := by
        rw [show n-1 = 2 * (2+t) + 1 by omega, hb]
        ring
      omega
  rw [eq]
  exact le_trans (le_of_eq (by ring)) hE

/-- The Erdős–Gallai–Andrásfai formula, including the empty feasible range. -/
theorem threshold_three (n : ℕ) :
    IsLeast (thresholds 3 n) (if n < 5 then 0 else (n-1)^2/4 + 2) := by
  split
  next hn =>
    exact ⟨fun G _ hc ht ↦ hn.not_ge (five_le_of_three G ht hc), fun _ _ ↦ Nat.zero_le _⟩
  next hn =>
    constructor
    · intro G hm hc ht
      have := three_upper G ht hc
      omega
    · intro m hm
      obtain ⟨G,ht,hc,he⟩ := three_lower (by omega : 5 ≤ n)
      have : ¬ m ≤ G.edgeSet.ncard := fun h ↦ hm G h hc ht
      omega

end Erdos1011
