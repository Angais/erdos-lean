import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.Group.Basic

/-!
# Brooks coloring for a finite abelian Cayley graph

If two neighbors of the origin are nonadjacent and the degree is at least
five, we can color the graph with as many colors as its degree. A short
detour around two precolored vertices replaces a connectivity argument.
Two inductions on subsets allow the graph to be disconnected.
-/

set_option autoImplicit false

namespace Erdos19

namespace Cayley
open scoped Classical

variable {G : Type*} [AddCommGroup G] {S : Set G}

private def Proper (S : Set G) (U : Finset G) (c : G → Fin (Nat.card S)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x - y ∈ S → c x ≠ c y

private lemma reverse_edge (hs : ∀ s ∈ S, -s ∈ S) {x y : G} (h : x - y ∈ S) :
    y - x ∈ S := by simpa only [neg_sub] using hs _ h

/-- Assign a prescribed unused color while keeping all previously assigned colors. -/
private lemma assign (h0 : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S)
    {U : Finset G} {c : G → Fin (Nat.card S)} (hc : Proper S U c)
    {z : G} (hz : z ∉ U) (d : Fin (Nat.card S))
    (hf : ∀ y ∈ U, y - z ∈ S → c y ≠ d) :
    ∃ c', Proper S (insert z U) c' ∧ c' z = d ∧ ∀ y ∈ U, c' y = c y := by
  let c' := fun x => if x = z then d else c x
  have updated : c' z = d := ite_eq_left rfl
  have agree : ∀ y ∈ U, c' y = c y := fun y hy =>
    ite_eq_right (show y ≠ z from fun e => hz (e ▸ hy))
  refine ⟨c', ?_, updated, agree⟩
  intro x hx' y hy' he
  rcases Finset.mem_insert.mp hx' with rfl | hx
  · rcases Finset.mem_insert.mp hy' with rfl | hy
    · exact (h0 (by simpa only [sub_self] using he)).elim
    · rw [updated, agree y hy]
      exact (hf y hy (reverse_edge hs he)).symm
  · rcases Finset.mem_insert.mp hy' with rfl | hy
    · rw [agree x hx, updated]
      exact hf x hx he
    · rw [agree x hx, agree y hy]
      exact hc x hx y hy he

variable [Fintype G]

/-- A missing neighbor or a pair of like-colored neighbors leaves a color free. -/
private lemma greedy (h0 : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S)
    {U : Finset G} {c : G → Fin (Nat.card S)} (hc : Proper S U c)
    {z : G} (hz : z ∉ U) {y : G} (hy : y - z ∈ S)
    (hdup : y ∈ U → ∃ w, w - z ∈ S ∧ w ≠ y ∧ c w = c y) :
    ∃ c', Proper S (insert z U) c' ∧ ∀ v ∈ U, c' v = c v := by
  let T := S.toFinset.erase (y - z)
  let f := fun t => c (z + t)
  have hlt : (T.image f).card < (Finset.univ : Finset (Fin (Nat.card S))).card := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_fin, Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact Finset.card_erase_lt_of_mem (Set.mem_toFinset.mpr hy)
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have unused : ∀ v, v - z ∈ S → v ≠ y → c v ≠ d := by
    intro v hv hne e
    apply hd
    refine Finset.mem_image.mpr ⟨v - z, Finset.mem_erase.mpr
      ⟨fun h => hne (sub_left_inj.mp h), Set.mem_toFinset.mpr hv⟩, ?_⟩
    simpa only [f, add_sub_cancel] using e
  have fresh : ∀ v ∈ U, v - z ∈ S → c v ≠ d := by
    intro v hv he
    by_cases h : v = y
    · subst v
      obtain ⟨w, hw, hne, heq⟩ := hdup hv
      rw [← heq]
      exact unused w hw hne
    exact unused v he h
  obtain ⟨c', hc', _, hkeep⟩ := assign h0 hs hc hz d fresh
  exact ⟨c', hc', hkeep⟩

omit [AddCommGroup G] in
private lemma avoid_four (hd : 5 ≤ Nat.card S) (a b c d : G) :
    ∃ t ∈ S, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ d := by
  have hlt : ({a,b,c,d} : Finset G).card < S.toFinset.card := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    have h₁ := Finset.card_insert_le a {b,c,d}
    have h₂ := Finset.card_insert_le b {c,d}
    have h₃ := Finset.card_insert_le c {d}
    rw [Finset.card_singleton] at h₃
    omega
  obtain ⟨t, ht, ht'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨t, Set.mem_toFinset.mp ht, by simpa using ht'⟩

/-- Suppose W excludes x and is closed under adjacency except for exits at
the nonadjacent vertices A and B. An edge z–A from W would give the detour
z, z+t, A+t, x+t, x inside W for a suitable t. -/
private lemma detour (h0 : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S) (hd : 5 ≤ Nat.card S)
    {W : Finset G} {x A B : G} (hx : x ∉ W) (ha : A - x ∈ S) (hn : A - B ∉ S)
    (closed : ∀ u ∈ W, ∀ v, v - u ∈ S → v ≠ A → v ≠ B → v ∈ W)
    (z : G) (hz : z ∈ W) : z - A ∉ S := by
  intro he
  obtain ⟨t, ht, h₁, h₂, h₃, h₄⟩ := avoid_four hd (A - z) (B - z) (A - x) (B - x)
  have hzt : z + t ∈ W := closed z hz _ (by rwa [add_sub_cancel_left])
    (fun e => h₁ (eq_sub_iff_add_eq'.mpr e)) (fun e => h₂ (eq_sub_iff_add_eq'.mpr e))
  have hat : A + t ∈ W := by
    refine closed _ hzt _ ?_ ?_ ?_
    · rw [add_sub_add_right_eq_sub]
      exact reverse_edge hs he
    · intro e
      exact h0 ((show t = 0 by simpa using e) ▸ ht)
    · intro e
      exact hn (reverse_edge hs ((eq_sub_iff_add_eq'.mpr e) ▸ ht))
  have hxt : x + t ∈ W := by
    refine closed _ hat _ ?_ (fun e => h₃ (eq_sub_iff_add_eq'.mpr e))
      (fun e => h₄ (eq_sub_iff_add_eq'.mpr e))
    rw [add_sub_add_right_eq_sub]
    exact reverse_edge hs ha
  apply hx
  refine closed _ hxt _ (reverse_edge hs (by rwa [add_sub_cancel_left])) ?_ ?_
  · intro e
    exact h0 (by simpa [e] using ha)
  · intro e
    exact hn (by rwa [← e])

/-- Inductively extend a precoloring of two nonadjacent neighbors of x.
In the only case where greedy insertion stalls, all remaining vertices
are isolated from the precolored pair, so an arbitrary coloring of the
remaining set suffices. -/
private lemma pair_color (h0 : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S) (hd : 5 ≤ Nat.card S)
    {V : Finset G} {x A B : G} (hx : x ∈ V) (ha : A - x ∈ S) (hb : B - x ∈ S)
    (hne : A ≠ B) (hn : A - B ∉ S)
    (small : ∀ U, U ⊂ V → ∃ c, Proper S U c)
    (W : Finset G) (hw : ∀ u ∈ W, u ∈ V ∧ u ≠ x ∧ u ≠ A ∧ u ≠ B) :
    ∃ c, Proper S (insert A (insert B W)) c ∧ c A = c B := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases h : ∃ z ∈ W, ∃ y, y - z ∈ S ∧ y ≠ A ∧ y ≠ B ∧ y ∉ W
    · obtain ⟨z, hz, y, he, hya, hyb, hy⟩ := h
      obtain ⟨c, hc, heq⟩ := ih _ (Finset.erase_ssubset hz)
        (fun u hu => hw u (Finset.mem_erase.mp hu).2)
      obtain ⟨_, _, hza, hzb⟩ := hw z hz
      have hz' : z ∉ insert A (insert B (W.erase z)) := by simp [hza,hzb]
      obtain ⟨c', hc', hkeep⟩ := greedy h0 hs hc hz' he
        (fun hy' => False.elim (by simp [hya, hyb, hy] at hy'))
      refine ⟨c', ?_, ?_⟩
      · rw [Finset.insert_comm z A, Finset.insert_comm z B,
          Finset.insert_erase hz] at hc'
        exact hc'
      · rw [hkeep A (by simp), hkeep B (by simp)]
        exact heq
    have closed : ∀ u ∈ W, ∀ v, v - u ∈ S → v ≠ A → v ≠ B → v ∈ W := by
      intro u hu v he hva hvb
      by_contra hv
      exact h ⟨u, hu, v, he, hva, hvb, hv⟩
    have hx' : x ∉ W := fun hu => (hw _ hu).2.1 rfl
    have cleanA := detour h0 hs hd hx' ha hn closed
    have hnr : B - A ∉ S := fun he => hn (reverse_edge hs he)
    have cleanB := detour h0 hs hd hx' hb hnr
      (fun u hu v he hvb hva => closed u hu v he hva hvb)
    have hsub : W ⊆ V := fun u hu => (hw u hu).1
    obtain ⟨c, hc⟩ := small W ((Finset.ssubset_iff_of_subset hsub).mpr ⟨x, hx, hx'⟩)
    have hb' : B ∉ W := fun hu => (hw _ hu).2.2.2 rfl
    have ha' : A ∉ W := fun hu => (hw _ hu).2.2.1 rfl
    obtain ⟨d, hproper, _, _⟩ := assign h0 hs hc hb' (c A)
      (fun z hz he => (cleanB z hz he).elim)
    have fresh : ∀ v ∈ insert B W, v - A ∈ S → d v ≠ d B := by
      intro v hv he
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (hnr he).elim
      exact (cleanA v hv he).elim
    obtain ⟨f, hf, heq, hkeep⟩ := assign h0 hs hproper
      (show A ∉ insert B W by simp [hne,ha']) (d B) fresh
    exact ⟨f, hf, heq.trans (hkeep B (by simp)).symm⟩

private lemma color_subset (h0 : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S) (hd : 5 ≤ Nat.card S)
    (hn : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a - b ∉ S) (V : Finset G) :
    ∃ c, Proper S V c := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases h : V.Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨a, ha, b, hb, hab, han⟩ := hn
      let A := x + a
      let B := x + b
      have hA : A - x ∈ S := by simpa [A] using ha
      have hB : B - x ∈ S := by simpa [B] using hb
      have hne : A ≠ B := by simpa [A,B] using hab
      have hnon : A - B ∉ S := by rwa [show A - B = a - b from add_sub_add_left_eq_sub a b x]
      let W := V.filter (fun u => u ≠ x ∧ u ≠ A ∧ u ≠ B)
      obtain ⟨c, hc, heq⟩ := pair_color h0 hs hd hx hA hB hne hnon ih W
        (fun _ hu => Finset.mem_filter.mp hu)
      have hxA : x ≠ A := fun e => h0 (by simpa [← e] using hA)
      have hxB : x ≠ B := fun e => h0 (by simpa [← e] using hB)
      have hx' : x ∉ insert A (insert B W) := by simp [W,hxA,hxB]
      obtain ⟨c', hc', _⟩ := greedy h0 hs hc hx' hA
        (fun _ => ⟨B,hB,hne.symm,heq.symm⟩)
      have incl : V ⊆ insert x (insert A (insert B W)) := by
        intro z hz
        by_cases hxz : z = x
        · exact Finset.mem_insert.mpr (.inl hxz)
        by_cases haz : z = A
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr (.inl haz)))
        by_cases hbz : z = B <;> simp [W, hz, hxz, haz, hbz]
      exact ⟨c', fun u hu v hv => hc' u (incl hu) v (incl hv)⟩
    exact ⟨fun _ => ⟨0, by omega⟩, fun z hz => (h ⟨z,hz⟩).elim⟩

end Cayley

/-- A finite abelian Cayley graph of degree at least five with two nonadjacent
neighbors of zero admits a coloring using at most its degree many colors. -/
theorem cayley_color {G : Type*} [AddCommGroup G] [Fintype G] (S : Set G)
    (h0 : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S) (hd : 5 ≤ Nat.card S)
    (hn : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a - b ∉ S) :
    ∃ c : G → Fin (Nat.card S), ∀ x y, x - y ∈ S → c x ≠ c y := by
  obtain ⟨c, hc⟩ := Cayley.color_subset h0 hs hd hn Finset.univ
  exact ⟨c, fun x y => hc x (Finset.mem_univ _) y (Finset.mem_univ _)⟩

end Erdos19
