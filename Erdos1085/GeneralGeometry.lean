import Erdos1085.LowerBound

/-!
# A sequence of orthonormal bases in the coordinate planes

We use the paired coordinates `par`, signs `sgn` and basis vectors `bas`
of Fernando Moreno Ruiz's `Erdos1085.LowerBound`. In each plane the
two columns of block `t` are the normalizations of `(t+1, 1)` and
`(-1, t+1)`. Two different blocks share no line, and every vector of
one meets both vectors of the other in a nonzero inner product.
-/

set_option autoImplicit false

namespace Erdos1085

private noncomputable def rotRaw (d t i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((t : ℝ) + 1) • bas d i + sgn i • bas d (par i)

/-- In each coordinate plane take the two columns of the rotation
of angle `arctan (1/(t+1))`. -/
noncomputable def rot (d t i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  NormedSpace.normalize (rotRaw d t i)

private lemma rot_par_lt {d i : ℕ} (hd : Even d) (hi : i < d) : par i < d := by
  obtain ⟨k, hk⟩ := hd
  exact par_lt (by omega)

private lemma rotRaw_inner_ne {d t s i j : ℕ} (hd : Even d) (hi : i < d) (hj : j < d) :
    inner ℝ (rotRaw d t i) (rotRaw d s j) ≠ 0 ↔ (i = j ∨ (t ≠ s ∧ j = par i)) := by
  have hpi := rot_par_lt hd hi
  have hpj := rot_par_lt hd hj
  simp only [rotRaw, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_bas hi hj, inner_bas hi hpj, inner_bas hpi hj,
    inner_bas hpi hpj]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_right (par_ne i).symm, ite_eq_right (par_ne i),
      ite_eq_left rfl]
    simp only [mul_zero, mul_one, add_zero, zero_add, sgn_sq, true_or, eq_self]
    exact (iff_true_intro (by positivity))
  have hpp : par i ≠ par j := by
    unfold par
    split_ifs <;> omega
  rw [ite_eq_right hij, ite_eq_right hpp]
  by_cases h : j = par i
  · have hip : i = par j := by
      unfold par at *
      split_ifs at * <;> omega
    have hsgn : sgn j = -sgn i := by
      unfold sgn par at *
      split_ifs at * <;> first | omega | norm_num
    have hn : sgn i ≠ 0 := by unfold sgn; split_ifs <;> norm_num
    rw [ite_eq_left hip, ite_eq_left h.symm, hsgn]
    simp only [mul_zero, mul_one, add_zero, zero_add]
    have hprod : ((s : ℝ) + 1) * sgn i + -sgn i * ((t : ℝ) + 1) =
        ((s : ℝ) - t) * sgn i := by ring
    rw [hprod, mul_ne_zero_iff, and_iff_left hn, sub_ne_zero, Nat.cast_injective.ne_iff,
      ne_comm, or_iff_right hij, and_iff_left h]
  · have hip : i ≠ par j := by
      unfold par at *
      split_ifs at * <;> omega
    simp [hij, h, Ne.symm h, hip]

private lemma rotRaw_ne {d t i : ℕ} (hd : Even d) (hi : i < d) : rotRaw d t i ≠ 0 := by
  have h := (rotRaw_inner_ne (t := t) (s := t) hd hi hi).mpr (Or.inl rfl)
  intro he
  exact h (by rw [he, inner_zero_left])

theorem norm_rot {d t i : ℕ} (hd : Even d) (hi : i < d) : ‖rot d t i‖ = 1 :=
  NormedSpace.norm_normalize (rotRaw_ne hd hi)

theorem rot_inner_ne {d t s i j : ℕ} (hd : Even d) (hi : i < d) (hj : j < d) :
    inner ℝ (rot d t i) (rot d s j) ≠ 0 ↔ (i = j ∨ (t ≠ s ∧ j = par i)) := by
  have h₁ := inv_ne_zero (norm_ne_zero_iff.mpr (rotRaw_ne (t := t) hd hi))
  have h₂ := inv_ne_zero (norm_ne_zero_iff.mpr (rotRaw_ne (t := s) hd hj))
  rw [rot, rot, NormedSpace.normalize, NormedSpace.normalize, real_inner_smul_left,
    real_inner_smul_right, mul_ne_zero_iff, and_iff_right h₁, mul_ne_zero_iff,
    and_iff_right h₂, rotRaw_inner_ne hd hi hj]

/-- Equal or opposite vectors have the same orthogonality relations.
Testing against block `s` identifies the coordinate and then the block. -/
private theorem rot_line {d t s i j : ℕ} (hd : Even d) (hi : i < d) (hj : j < d)
    (h : rot d t i = rot d s j ∨ rot d t i = -rot d s j) :
    t = s ∧ i = j := by
  have test (k : ℕ) (hk : k < d) (hn : i = k ∨ (t ≠ s ∧ k = par i)) : j = k := by
    have hne := (rot_inner_ne (t := t) (s := s) hd hi hk).mpr hn
    have hne' : inner ℝ (rot d s j) (rot d s k) ≠ 0 := by
      rcases h with he | he
      · rwa [he] at hne
      · rwa [he, inner_neg_left, neg_ne_zero] at hne
    exact ((rot_inner_ne hd hj hk).mp hne').resolve_right (fun hs => hs.1 rfl)
  have he := test i hi (Or.inl rfl)
  refine ⟨?_, he.symm⟩
  by_contra ht
  exact par_ne i ((test (par i) (rot_par_lt hd hi) (Or.inr ⟨ht, rfl⟩)).symm.trans he)

theorem rot_eq {d t s i j : ℕ} (hd : Even d) (hi : i < d) (hj : j < d) :
    rot d t i = rot d s j ↔ t = s ∧ i = j := by
  constructor
  · exact fun h => rot_line hd hi hj (Or.inl h)
  · rintro ⟨rfl, rfl⟩
    rfl

theorem rot_opp {d t s i j : ℕ} (hd : Even d) (hi : i < d) (hj : j < d) :
    rot d t i ≠ -rot d s j := by
  intro h
  obtain ⟨rfl, rfl⟩ := rot_line hd hi hj (Or.inr h)
  have he := congrArg (fun v => inner ℝ (rot d t i) v) h
  rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_rot hd hi] at he
  norm_num at he

end Erdos1085
