import Erdos1085.UpperBound

/-!
# Sharp upper bounds at small cardinalities

The two cases of Moreno Ruiz's `sphere_or_bound` reduce the range from
`d + 3` onwards to a simple linear estimate on the critical sphere.
At `d + 2` we use affine independence of a regular simplex.
-/

set_option autoImplicit false

open scoped Finset
open Module (finrank)

namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- At least `n - d` nonorthogonal pairs among nonzero vectors. Each deletion
of a nonisolated vector costs at least one pair, and an orthogonal family has
at most `d` members. -/
private theorem short_orthogonal_bound (V : Finset E) (hv : ∀ x ∈ V, x ≠ 0) :
    2 * #V ≤ dn V + 2 * finrank ℝ E := by
  classical
  induction V using Finset.strongInduction with
  | H V IH =>
    by_cases h : ∀ x ∈ V, ∀ y ∈ V, y ≠ x → inner ℝ x y = 0
    · have hli : LinearIndependent ℝ (fun x : V => (x : E)) :=
        linearIndependent_of_ne_zero_of_inner_eq_zero
          (fun x => hv x x.2)
          (fun x y hxy => h x x.2 y y.2 (fun e => hxy (Subtype.ext e.symm)))
      have hc : #V ≤ finrank ℝ E := hli.finset_card_le_finrank
      omega
    push Not at h
    obtain ⟨x, hx, y, hy, hyx, hxy⟩ := h
    have hsub : ({x} : Finset E) ⊆ V := Finset.singleton_subset_iff.mpr hx
    have hrest := IH _ (Finset.sdiff_ssubset hsub (Finset.singleton_nonempty x))
      (fun z hz => hv z (Finset.mem_sdiff.mp hz).1)
    have hcount := dn_delete hsub
    rw [Finset.sum_singleton, Finset.sum_singleton] at hcount
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_singleton] at hcard
    have hy' : y ∈ nbr V x := mem_nbr.mpr ⟨hy, hyx, hxy⟩
    have h1 : 0 < #(nbr V x) := Finset.card_pos.mpr ⟨y, hy'⟩
    have h2 : 0 < #(nbr V x \ {x}) := Finset.card_pos.mpr
      ⟨y, Finset.mem_sdiff.mpr ⟨hy', fun he => hyx (Finset.mem_singleton.mp he)⟩⟩
    omega

/-- Translating the sphere to the origin identifies nonunit pairs with
nonorthogonal pairs. -/
private theorem short_sphere_bound {P : Finset E} {c : E}
    (hc : ∀ p ∈ P, ‖p - c‖ ^ 2 = 1 / 2) :
    2 * #P ≤ nonUnit2 P + 2 * finrank ℝ E := by
  classical
  let g : E → E := fun p => p - c
  have hg : Function.Injective g := fun _ _ h => sub_left_inj.mp h
  have hz : ∀ v ∈ P.image g, v ≠ 0 := by
    intro v hv h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have h1 := hc p hp
    change p - c = 0 at h
    rw [h, norm_zero] at h1
    norm_num at h1
  have hcount : dn (P.image g) = nonUnit2 P := by
    rw [dn_eq, two_mul_nonOrthNum]
    refine dnum_image hg.injOn fun p hp q hq _ => ?_
    have hdiff : p - q = (p - c) - (q - c) := by abel
    change (¬ dist p q = 1) ↔ inner ℝ (p - c) (q - c) ≠ 0
    rw [Ne, not_iff_not, dist_eq_norm,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hdiff,
      norm_sub_sq_real, hc p hp, hc q hq]
    constructor <;> intro he <;> linarith
  have h := short_orthogonal_bound _ hz
  rwa [Finset.card_image_of_injective _ hg, hcount] at h

private lemma rel_of_no_pairs {α : Type*} {R : α → α → Prop} {P : Finset α}
    (h : dnum R P = 0) {p q : α} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) :
    ¬ R p q := by
  classical
  rw [dnum_eq_card, Finset.card_eq_zero] at h
  intro he
  apply (Finset.eq_empty_iff_forall_notMem.mp h) (p, q)
  exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩, he⟩

/-- A unit simplex has at most `d + 1` points. A linear dependence of the
lifted points `(1,p)` has constant coefficients by the squared-distance
identity. Their sum is zero, so all vanish. -/
private theorem short_simplex_bound (P : Finset E) (h : nonUnit2 P = 0) :
    #P ≤ finrank ℝ E + 1 := by
  classical
  unfold nonUnit2 at h
  have hu (p q : P) (hne : q ≠ p) : ‖(p : E) - (q : E)‖ = 1 := by
    rw [← dist_eq_norm]
    exact not_not.mp (rel_of_no_pairs h p.2 q.2
      (fun e => hne (Subtype.ext e.symm)))
  have hli : LinearIndependent ℝ (fun p : P => ((1 : ℝ), (p : E))) := by
    rw [Fintype.linearIndependent_iff]
    intro x hx p
    have hsum : ∑ q, x q = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hx
    have hvec : ∑ q, x q • (q : E) = 0 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hx
    have hconst (z : P) : x z = -∑ q, x q * ‖(q : E)‖ ^ 2 := by
      calc
        x z = ∑ q : P, (1 - ‖(z : E) - (q : E)‖ ^ 2) * x q := by
          rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
          · simp
          · intro q _ hq
            rw [hu z q hq]
            ring
        _ = ∑ q, (x q * (1 - ‖(z : E)‖ ^ 2)
            + 2 * inner ℝ (z : E) (x q • (q : E)) - x q * ‖(q : E)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [norm_sub_sq_real, real_inner_smul_right]
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, ← inner_sum, hsum, hvec]
          simp
    have hzero : (Fintype.card P : ℝ) * x p = 0 := by
      rw [← hsum]
      simpa using Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun q _ => (hconst p).trans (hconst q).symm)
    have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨p⟩
    exact (mul_eq_zero.mp hzero).resolve_left (by positivity)
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_prod, Module.finrank_self] at hc
  omega

/-- A dimension-independent form of the small-cardinality upper bound.
The inequality holds for all sizes, including beyond the sharp band. -/
theorem short_upper_general (P : Finset E) :
    unitDistNum P + (if #P ≤ finrank ℝ E + 1 then 0 else
        if #P = finrank ℝ E + 2 then 1 else #P - finrank ℝ E) ≤ (#P).choose 2 := by
  have hadd := unitDistNum_add P
  split_ifs with h1 h2
  · omega
  · have hne : nonUnit2 P ≠ 0 := fun h => h1 (short_simplex_bound P h)
    omega
  · rcases sphere_or_bound P with ⟨c, hc⟩ | h | h
    · have := short_sphere_bound hc
      omega
    · omega
    · omega

/-- The upper bound through twice the dimension. -/
theorem small_upper (d : ℕ) (_hd : 5 ≤ d) (s : Finset (EuclideanSpace ℝ (Fin d)))
    (_hn : #s ≤ 2*d) :
    unitDistNum s + (if #s ≤ d+1 then 0 else if #s = d+2 then 1 else #s-d) ≤
      (#s).choose 2 := by
  simpa only [finrank_euclideanSpace_fin] using short_upper_general s

end Erdos1085
