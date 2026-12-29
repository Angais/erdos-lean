import ErdosNotes.P19.Absorb
import ErdosNotes.P19.Bridge
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Independent symmetries for different line sizes

The group action preserving lines of size k may depend on k. Process
the sizes in decreasing order. When adding lines of size k, each old
line has size at least k+1, so at most a 1/k fraction of the old point
degree is used in colors at any point. Hence each incoming k-line can
find a free old color. One incoming matching reuses the old palette.
-/

set_option autoImplicit false

namespace Erdos19
variable {X : Type*}

/-- The family consisting of all lines of size k. -/
def bySize (F : Set (Set X)) (k : ℕ) : Set (Set X) :=
  {l | l ∈ F ∧ Nat.card l = k}

/-- The point graph is regular and the line chromatic index satisfies
the Berge–Füredi bound. -/
def RegularBound (F : Set (Set X)) : Prop :=
  ∃ r : ℕ, (∀ x, Nat.card (neighbors F x) = r) ∧ Colorable F (r+1)

namespace BySize

variable [Finite X]

private theorem reserve {H : Set (Set X)} {k r : ℕ} (hk : 0 < k)
    (hl : Linear H) (hs : ∀ l ∈ H, k+1 ≤ Nat.card l)
    (hr : ∀ x, Nat.card (neighbors H x) = r) (c : H → Fin (r+1))
    (e : Set X) (he : Nat.card e = k) :
    ∃ i : Fin (r+1), ∀ l : H, ∀ x ∈ e, x ∈ l.val → c l ≠ i := by
  classical
  let _ := Fintype.ofFinite e
  let used (x : e) := c '' star H x.val
  have bound (x : e) : (used x).ncard ≤ r/k := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    apply (Nat.le_div_iff_mul_le hk).mpr
    exact (Absorb.count H hl hs x.val).trans_eq (hr x.val)
  have size : (⋃ x, used x).ncard ≤ r := by
    calc
      _ ≤ ∑ x, (used x).ncard := Set.ncard_iUnion_le_of_fintype used
      _ ≤ ∑ _x : e, r/k := Finset.sum_le_sum (fun x _ => bound x)
      _ = k * (r/k) := by
        rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,he,smul_eq_mul]
      _ ≤ r := Nat.mul_div_le r k
  have ex : ∃ i, i ∉ ⋃ x, used x := by
    by_contra! h
    rw [Set.eq_univ_of_forall h,Set.ncard_univ,Nat.card_fin] at size
    omega
  obtain ⟨i,hi⟩ := ex
  exact ⟨i,fun l x hx hxl eq => hi (Set.mem_iUnion.mpr ⟨⟨x,hx⟩,l,hxl,eq⟩)⟩

private theorem combine (H E : Set (Set X)) (hl : Linear (H ∪ E))
    (k : ℕ) (hk : 0 < k) (hs : ∀ l ∈ H, k+1 ≤ Nat.card l)
    (he : ∀ e ∈ E, Nat.card e = k)
    (hH : RegularBound H) (hE : RegularBound E) :
    RegularBound (H ∪ E) := by
  obtain ⟨r,hr,c,hc⟩ := hH
  obtain ⟨d,hd,g,hg⟩ := hE
  refine ⟨r+d,?_,?_⟩
  · intro x
    have dis : Disjoint (neighbors H x) (neighbors E x) := by
      refine Set.disjoint_left.mpr ?_
      rintro y ⟨hxy,a,ha,hxa,hya⟩ ⟨_,b,hb,hxb,hyb⟩
      have eq := (hl a (Or.inl ha) b (Or.inr hb) y hya x hxa hyb hxb).resolve_left hxy
      have h := hs a ha
      rw [eq,he _ hb] at h
      omega
    have eq : neighbors (H ∪ E) x = neighbors H x ∪ neighbors E x := by
      ext y
      constructor
      · rintro ⟨hxy,a,ha|ha,hxa,hya⟩
        · exact Or.inl ⟨hxy,a,ha,hxa,hya⟩
        exact Or.inr ⟨hxy,a,ha,hxa,hya⟩
      rintro (⟨hxy,a,ha,hxa,hya⟩|⟨hxy,a,ha,hxa,hya⟩)
      · exact ⟨hxy,a,Or.inl ha,hxa,hya⟩
      exact ⟨hxy,a,Or.inr ha,hxa,hya⟩
    rw [eq,Nat.card_coe_set_eq,Set.ncard_union_eq dis,← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq,hr,hd]
  rw [show r+d+1 = r+1+d by omega]
  exact absorb_matching H E c hc g (fun x a ha b hb => hg a b x ha hb)
    (fun e => reserve hk (Grouping.sub_linear hl Set.subset_union_left) hs hr c _ (he _ e.2))

private def above (F : Set (Set X)) (k : ℕ) : Set (Set X) :=
  {l | l ∈ F ∧ k ≤ Nat.card l}

private theorem decreasing (F : Set (Set X)) (hl : Linear F)
    (hr : ∀ k, 3 ≤ k → RegularBound (bySize F k)) (m : ℕ) :
    ∀ k, 3 ≤ k → Nat.card X < k+m → RegularBound (above F k) := by
  induction m with
  | zero =>
    intro k _ h
    have he : above F k = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro l hl'
      have hle : Nat.card l ≤ Nat.card X := Set.ncard_le_card _
      have hge := hl'.2
      omega
    rw [he]
    exact ⟨0,fun _ => by simp [neighbors],fun _ => 0,
      fun a => (Set.notMem_empty _ a.property).elim⟩
  | succ m ih =>
    intro k hk h
    have hu : above F (k+1) ∪ bySize F k = above F k := by
      ext l
      change ((l ∈ F ∧ k+1 ≤ Nat.card l) ∨ (l ∈ F ∧ Nat.card l = k)) ↔
        (l ∈ F ∧ k ≤ Nat.card l)
      by_cases h : l ∈ F <;> simp only [h,true_and,false_and,or_self]
      omega
    rw [← hu]
    refine combine _ _ ?_ k (by omega) (fun _ h => h.2) (fun _ h => h.2)
      (ih (k+1) (by omega) (by omega)) (hr k hk)
    rw [hu]
    exact Grouping.sub_linear hl (fun _ h => h.1)

end BySize

/-- It suffices to establish regularity and the degree bound for each
uniform subfamily independently. The lines of size two are arbitrary. -/
theorem berge_furedi_by_size [Finite X] [Nonempty X] (F : Set (Set X))
    (hl : Linear F) (hs : ∀ l ∈ F, 2 ≤ Nat.card l)
    (hr : ∀ k, 3 ≤ k → RegularBound (bySize F k))
    (D : ℕ) (hd : ∀ x, Nat.card (neighbors F x) ≤ D) :
    Colorable F (D+1) := by
  obtain ⟨r,h,hc⟩ := BySize.decreasing F hl hr (Nat.card X) 3 le_rfl (by omega)
  exact berge_furedi_regular_large F hl hs r h hc D hd

/-- A different abelian group structure on X may be used for each line
size k. There is no compatibility condition between these structures. -/
theorem berge_furedi_abelian_by_size [Finite X] [Nonempty X] (F : Set (Set X))
    (hl : Linear F) (hs : ∀ l ∈ F, 2 ≤ Nat.card l)
    (ha : ∀ k, 3 ≤ k → ∃ A : AddCommGroup X, @Stable X A (bySize F k))
    (D : ℕ) (hd : ∀ x, Nat.card (neighbors F x) ≤ D) :
    Colorable F (D+1) := by
  let _ := Fintype.ofFinite X
  refine berge_furedi_by_size F hl hs ?_ D hd
  intro k hk
  obtain ⟨A,hA⟩ := ha k hk
  let _ : AddCommGroup X := A
  refine ⟨Nat.card (nbrs (bySize F k)),point_degree _ hA,?_⟩
  exact abelian_efl _ (Grouping.sub_linear hl (fun _ h => h.1)) hA
    (fun _ h => hk.trans_eq h.2.symm)

#print axioms Erdos19.berge_furedi_by_size
#print axioms Erdos19.berge_furedi_abelian_by_size

namespace EFLConfig
variable {V : Type*} {n : ℕ} (C : EFLConfig V n)

private theorem stable_under {G : Type*} (A : AddCommGroup G) (e : Fin n ≃ G) (k : ℕ)
    (hA : ∀ (g : G) (v : V), Nat.card {i : Fin n // v ∈ C.A i} = k →
        ∃ w, ∀ i, v ∈ C.A i ↔ w ∈ C.A (e.symm (A.add (e i) g))) :
    @Stable G A (bySize (C.lines e) k) := by
  let _ : AddCommGroup G := A
  rintro _ ⟨⟨v,hv,rfl⟩,hvc⟩ g
  rw [C.line_card] at hvc
  obtain ⟨w,hw⟩ := hA g v hvc
  obtain ⟨i,j,hij,hi,hj⟩ := hv
  let f := (e.trans (Equiv.addRight g)).trans e.symm
  have hsw : C.IsShared w := ⟨f i,f j,f.injective.ne hij,(hw i).mp hi,(hw j).mp hj⟩
  have eq : C.line e w = tr g (C.line e v) := by
    ext x
    change w ∈ C.A (e.symm x) ↔ v ∈ C.A (e.symm (x-g))
    have hadd : A.add (x-g) g = x := sub_add_cancel x g
    simpa only [e.apply_symm_apply,hadd] using (hw (e.symm (x-g))).symm
  refine ⟨⟨w,hsw,eq⟩,?_⟩
  rw [← eq,C.line_card]
  exact (Nat.card_congr (f.subtypeEquiv hw)).symm.trans hvc

variable [NeZero n]

/-- For each multiplicity k ≥ 3 the patterns of vertices appearing
in exactly k cliques can have their own abelian translation symmetry.
No symmetry is needed on vertices belonging to two cliques. -/
theorem erdos19_by_size
    (ha : ∀ k : ℕ, 3 ≤ k → ∃ A : AddCommGroup (Fin n),
      ∀ (g : Fin n) (v : V), Nat.card {i : Fin n // v ∈ C.A i} = k →
        ∃ w, ∀ i, v ∈ C.A i ↔ w ∈ C.A (A.add i g)) :
    C.graph.chromaticNumber = n := by
  let e := Equiv.refl (Fin n)
  apply C.chromatic_of_lines e
  have act : ∀ k, 3 ≤ k → ∃ A : AddCommGroup (Fin n), @Stable (Fin n) A
      (bySize (C.lines e) k) := by
    intro k hk
    obtain ⟨A,hA⟩ := ha k hk
    exact ⟨A,C.stable_under A e k hA⟩
  have deg : ∀ x, Nat.card (neighbors (C.lines e) x) ≤ n-1 := by
    intro x
    have h : neighbors (C.lines e) x ≠ Set.univ := by
      intro eq
      have hx : x ∈ neighbors (C.lines e) x := eq.symm ▸ Set.mem_univ _
      exact hx.1 rfl
    have hlt : Nat.card (neighbors (C.lines e) x) < n :=
      (Set.ncard_lt_card h).trans_eq (Nat.card_fin n)
    omega
  have hc := berge_furedi_abelian_by_size _ (C.lines_linear e) (C.lines_two e) act _ deg
  rwa [Nat.sub_add_cancel (NeZero.pos n)] at hc

end EFLConfig

#print axioms Erdos19.EFLConfig.erdos19_by_size

end Erdos19
