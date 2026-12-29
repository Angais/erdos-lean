import ErdosNotes.P19.Planes

/-!
# An exact chromatic index when the larger factor has a regular action

We permit any sharply transitive family of plane automorphisms, with no
assumption that the permutations are closed under composition.
-/

set_option autoImplicit false

namespace Erdos19
open Configuration

section Blocking
variable {P L T : Type*} [Membership P L] [ProjectivePlane P L]
  [Fintype P] [Fintype L] [Fintype T]

private theorem through_two (L : Type*) {P : Type*} [Membership P L]
    [ProjectivePlane P L] [Fintype P] [Fintype L] (x y : P) :
    ∃ l : L, x ∈ l ∧ y ∈ l := by
  classical
  by_cases h : x = y
  · subst y
    have hc := ProjectivePlane.two_lt_lineCount L x
    rw [lineCount, Nat.card_eq_fintype_card] at hc
    obtain ⟨l⟩ := Fintype.card_pos_iff.mp
      (by omega : 0 < Fintype.card {l : L // x ∈ l})
    exact ⟨l, l.2, l.2⟩
  exact (HasLines.existsUnique_line P L x y h).exists

private theorem meets_two (P : Type*) {L : Type*} [Membership P L]
    [ProjectivePlane P L] [Fintype P] [Fintype L] (l m : L) :
    ∃ x : P, x ∈ l ∧ x ∈ m :=
  through_two (Dual P) (P := Dual L) l m

/-- A blocking set of at most order+1 points is a line. At each outside
point, the lines through it partition the set into nonempty parts, so all
parts have size one. Every line through two selected points is therefore
contained in the set. -/
private theorem small_blocking (f : T ↪ P)
    (ht : Fintype.card T ≤ ProjectivePlane.order P L + 1)
    (hb : ∀ l : L, ∃ t, f t ∈ l) :
    ∃ l : L, ∀ x : P, x ∈ l ↔ x ∈ Set.range f := by
  classical
  obtain ⟨_,_,_,l₀,_⟩ := @ProjectivePlane.exists_config P L _ _
  obtain ⟨a,ha⟩ := hb l₀
  obtain ⟨l₁,hn⟩ := @Nondegenerate.exists_line P L _ _ (f a)
  obtain ⟨b,hb'⟩ := hb l₁
  have hnab : f a ≠ f b := fun e => hn (e.symm ▸ hb')
  obtain ⟨l,hl,hr⟩ := through_two L (f a) (f b)
  have incl : ∀ x : P, x ∈ l → x ∈ Set.range f := by
    intro x hx
    by_contra hn
    have ex : ∀ t, ∃ m : {m : L // x ∈ m}, f t ∈ m.val := by
      intro t
      obtain ⟨m,hm,hm'⟩ := through_two L x (f t)
      exact ⟨⟨m,hm⟩,hm'⟩
    choose g hg using ex
    have unique : ∀ t (m : L), x ∈ m → f t ∈ m → (g t).val = m := by
      intro t m hm hmt
      exact (Nondegenerate.eq_or_eq (g t).2 (hg t) hm hmt).resolve_left
        (fun e => hn ⟨t,e.symm⟩)
    have surj : Function.Surjective g := by
      intro m
      obtain ⟨t,ht⟩ := hb m.val
      exact ⟨t, Subtype.ext (unique t m.val m.2 ht)⟩
    have hc := ProjectivePlane.lineCount_eq L x
    rw [lineCount, Nat.card_eq_fintype_card] at hc
    have inj := ((Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨surj, le_antisymm (ht.trans_eq hc.symm) (Fintype.card_le_of_surjective g surj)⟩).1
    exact hnab (congrArg f (inj (Subtype.ext
      ((unique a l hx hl).trans (unique b l hx hr).symm))))
  let g : {x : P // x ∈ l} → Set.range f := fun x => ⟨x, incl x x.2⟩
  have hg : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun z : Set.range f => z.val) e)
  have hC := ProjectivePlane.pointCount_eq P l
  rw [pointCount,Nat.card_eq_fintype_card] at hC
  have hle : Fintype.card (Set.range f) ≤ Fintype.card {x : P // x ∈ l} := by
    rw [Fintype.card_range f, hC]
    exact ht
  have hs := ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg, le_antisymm (Fintype.card_le_of_injective _ hg) hle⟩).2
  refine ⟨l,fun x => ⟨incl x,fun hx => ?_⟩⟩
  obtain ⟨z,hz⟩ := hs ⟨x,hx⟩
  exact (show z.val = x from congrArg Subtype.val hz) ▸ z.2

end Blocking

section Packing
variable {P L Q M : Type*} [Membership P L] [Membership Q M]

/-- Points indexing the lines through y after labeling M by points of P. -/
private def marked (f : M ↪ P) (y : Q) (x : P) := ∃ m : M, y ∈ m ∧ f m = x

private def agrees (f : M ↪ P) (y : Q) (l : L) := ∀ x : P, x ∈ l ↔ marked f y x

variable [ProjectivePlane P L] [ProjectivePlane Q M]

private theorem marked_linear {f : M ↪ P} {y z : Q} {a b : P} (hne : a ≠ b)
    (hay : marked f y a) (hby : marked f y b)
    (haz : marked f z a) (hbz : marked f z b) : y = z := by
  obtain ⟨m,hm,rfl⟩ := hay
  obtain ⟨n,hn,rfl⟩ := hby
  obtain ⟨m',hm',he⟩ := haz
  obtain ⟨n',hn',hf⟩ := hbz
  rw [f.injective he] at hm'
  rw [f.injective hf] at hn'
  exact (Nondegenerate.eq_or_eq hm hm' hn hn').resolve_right (fun e => hne (congrArg f e))

omit [ProjectivePlane Q M] in
private theorem marked_swap [DecidableEq P] (f : M ↪ P) (y : Q) (a b x : P) :
    marked (f.trans (Equiv.swap a b).toEmbedding) y x ↔ marked f y (Equiv.swap a b x) := by
  constructor
  · rintro ⟨m,hm,rfl⟩
    exact ⟨m,hm,(Equiv.swap_apply_self a b (f m)).symm⟩
  rintro ⟨m,hm,he⟩
  refine ⟨m,hm,?_⟩
  change Equiv.swap a b (f m) = x
  rw [he, Equiv.swap_apply_self]

variable [Fintype P] [Fintype L] [Fintype Q] [Fintype M]

/-- If the marked pencil of y₀ is a line l₀, exchange a point on l₀
with one outside. This destroys the agreement at y₀ without creating
any new agreement. -/
private theorem swap_away {f : M ↪ P} {y₀ : Q} {l₀ : L} (h : agrees f y₀ l₀) :
    ∃ g : M ↪ P, (∀ l : L, ¬ agrees g y₀ l) ∧
      ∀ (y : Q) (l : L), agrees g y l → agrees f y l := by
  classical
  have hc := ProjectivePlane.two_lt_pointCount P l₀
  rw [pointCount, Nat.card_eq_fintype_card] at hc
  obtain ⟨a,u,v,hau,hav,huv⟩ := Fintype.two_lt_card_iff.mp hc
  obtain ⟨b,hb⟩ := Nondegenerate.exists_point (P := P) l₀
  let g := f.trans (Equiv.swap a.val b).toEmbedding
  have gs : ∀ y x, marked g y x ↔ marked f y (Equiv.swap a.val b x) :=
    fun y x => marked_swap f y a.val b x
  have ga : ¬marked g y₀ a.val := by
    rw [gs,Equiv.swap_apply_left,← h]
    exact hb
  have gb : marked g y₀ b := by
    rw [gs,Equiv.swap_apply_right,← h]
    exact a.2
  have rest : ∀ x : P, x ≠ a.val → x ∈ l₀ → marked g y₀ x := by
    intro x hxa hx
    have hxb := ne_of_mem_of_not_mem hx hb
    rw [gs,Equiv.swap_apply_of_ne_of_ne hxa hxb, ← h]
    exact hx
  have gu := rest u.val (fun e => hau (Subtype.ext e.symm)) u.2
  have gv := rest v.val (fun e => hav (Subtype.ext e.symm)) v.2
  have hne : u.val ≠ v.val := fun e => huv (Subtype.ext e)
  have no_old : ∀ y, ¬ agrees g y l₀ := by
    intro y hy
    have ey := marked_linear hne gu gv ((hy _).mp u.2) ((hy _).mp v.2)
    exact ga (ey.symm ▸ (hy _).mp a.2)
  have no_new : ∀ l : L, ¬ agrees g y₀ l := by
    intro l hl
    have el := (Nondegenerate.eq_or_eq ((hl _).mpr gu) ((hl _).mpr gv)
      u.2 v.2).resolve_left hne
    exact no_old y₀ (el ▸ hl)
  refine ⟨g,no_new,?_⟩
  intro y l hy
  have ny : y ≠ y₀ := by
    rintro rfl
    exact no_new l hy
  have nl : l ≠ l₀ := by
    rintro rfl
    exact no_old y hy
  -- A surviving line l meets the old and new pencils of y₀ once each.
  have both : a.val ∈ l ↔ b ∈ l := by
    constructor
    · intro ha
      obtain ⟨m,hm,hm₀⟩ := through_two M y y₀
      have hm' := (hy _).mpr ⟨m,hm,rfl⟩
      have hm₀' : marked g y₀ (g m) := ⟨m,hm₀,rfl⟩
      by_cases e : g m = b
      · exact e ▸ hm'
      have e' : g m ≠ a.val := fun he => ga (he ▸ hm₀')
      rw [gs,Equiv.swap_apply_of_ne_of_ne e' e,← h] at hm₀'
      exact (e' ((Nondegenerate.eq_or_eq hm' ha hm₀' a.2).resolve_right nl)).elim
    intro hbl
    obtain ⟨x,hxl,hx₀⟩ := meets_two P l l₀
    by_cases e : x = a.val
    · exact e ▸ hxl
    have hxb := ne_of_mem_of_not_mem hx₀ hb
    exact (ny (marked_linear hxb ((hy _).mp hxl) ((hy _).mp hbl)
      (rest x e hx₀) gb)).elim
  intro x
  have hswap : x ∈ l ↔ Equiv.swap a.val b x ∈ l := by
    by_cases hxa : x = a.val
    · rw [hxa,Equiv.swap_apply_left]; exact both
    by_cases hxb : x = b
    · rw [hxb,Equiv.swap_apply_right]; exact both.symm
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  exact hswap.trans ((hy _).trans ((gs y _).trans (by rw [Equiv.swap_apply_self])))

private theorem embed_free (h : Fintype.card M ≤ Fintype.card P) (s : Finset Q) :
    ∃ f : M ↪ P, ∀ y ∈ s, ∀ l : L, ¬ agrees f y l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨f,fun y hy => (Finset.notMem_empty y hy).elim⟩
  | @insert y s _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases hbad : ∃ l : L, agrees f y l
    · obtain ⟨l,hl⟩ := hbad
      obtain ⟨g,good,imp⟩ := swap_away hl
      refine ⟨g,fun z hz m hzm => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact good m hzm
      exact hf z hz m (imp z m hzm)
    refine ⟨f, fun z hz m hzm => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hbad ⟨m,hzm⟩
    exact hf z hz m hzm

/-- Label every line of the smaller plane by a distinct point of the
larger plane. For each point of the smaller plane there is a line of
the larger plane avoiding all labels at that point. -/
theorem avoiding_labels (P L Q M : Type*) [Membership P L] [Membership Q M]
    [ProjectivePlane P L] [ProjectivePlane Q M] [Fintype P] [Fintype L]
    [Fintype Q] [Fintype M] (h : Fintype.card Q ≤ Fintype.card P) :
    ∃ (f : M ↪ P) (a : Q → L), ∀ (y : Q) (m : M), y ∈ m → f m ∉ a y := by
  classical
  have hc : Fintype.card M ≤ Fintype.card P := by
    rwa [← ProjectivePlane.card_points_eq_card_lines Q M]
  have ho : ProjectivePlane.order Q M ≤ ProjectivePlane.order P L := by
    rw [ProjectivePlane.card_points Q M, ProjectivePlane.card_points P L] at h
    by_contra! hgt
    have := Nat.pow_le_pow_left (le_of_lt hgt) 2
    omega
  obtain ⟨f,hf⟩ := embed_free (Q := Q) (L := L) hc Finset.univ
  have ex : ∀ y : Q, ∃ l : L, ∀ m : M, y ∈ m → f m ∉ l := by
    intro y
    by_contra! hb
    let j : {m : M // y ∈ m} ↪ P :=
      ⟨fun m => f m.val, fun _ _ e => Subtype.ext (f.injective e)⟩
    have ht := ProjectivePlane.lineCount_eq M y
    rw [lineCount,Nat.card_eq_fintype_card] at ht
    have hc' : Fintype.card {m : M // y ∈ m} ≤ ProjectivePlane.order P L + 1 := by omega
    have hj : ∀ l : L, ∃ t, j t ∈ l := by
      intro l
      obtain ⟨m,hm,hl⟩ := hb l
      exact ⟨⟨m,hm⟩,hl⟩
    obtain ⟨l,hl⟩ := small_blocking j hc' hj
    apply hf y (Finset.mem_univ y) l
    intro x
    rw [hl]
    constructor
    · rintro ⟨⟨m,hm⟩,e⟩
      exact ⟨m,hm,e⟩
    rintro ⟨m,hm,e⟩
    exact ⟨⟨m,hm⟩,e⟩
  choose a ha using ex
  exact ⟨f,a,ha⟩

end Packing

/-- A sharply transitive family on points and lines. For each fixed point
and for each fixed line, applying all members visits every point or line
exactly once. A regular group of plane automorphisms gives such a family
by indexing each group element by the image of a fixed base point. -/
structure SharpFamily (P L : Type*) [Membership P L] where
  pt : P → Equiv.Perm P
  ln : P → Equiv.Perm L
  preserves : ∀ i x l, (pt i x ∈ ln i l) ↔ x ∈ l
  sharp_pt : ∀ x, Function.Bijective (fun i => pt i x)
  sharp_ln : ∀ l, Function.Bijective (fun i => ln i l)

section Sharp

variable (P L Q M : Type*) [Membership P L] [Membership Q M]
  [ProjectivePlane P L] [ProjectivePlane Q M]
  [Fintype P] [Fintype L] [Fintype Q] [Fintype M]

/-- Every pair with a sharply transitive family on the larger factor
attains the lower bound. Color i reserves line (ln i) (a y) in row y
and uses the copy of line m in column (pt i) (f m). -/
theorem sharp_upper (A : SharpFamily P L) (h : Fintype.card Q ≤ Fintype.card P) :
    ∃ c : Edge P L Q M → Fin (Fintype.card P), Proper c := by
  obtain ⟨f,a,ha⟩ := avoiding_labels P L Q M h
  have rex : ∀ l : L, ∀ y : Q, ∃ i : P, A.ln i (a y) = l :=
    fun l y => (A.sharp_ln (a y)).2 l
  have cex : ∀ x : P, ∀ m : M, ∃ i : P, A.pt i (f m) = x :=
    fun x m => (A.sharp_pt (f m)).2 x
  choose r hr using rex
  choose c hc using cex
  have row : ∀ l l' y, r l y = r l' y → l = l' := by
    intro l l' y e
    exact (hr l y).symm.trans ((congrArg (fun i => A.ln i (a y)) e).trans (hr l' y))
  have col : ∀ x m m', c x m = c x m' → m = m' := by
    intro x m m' e
    apply f.injective
    apply (A.pt (c x m)).injective
    exact (hc x m).trans ((hc x m').symm.trans
      (congrArg (fun i => A.pt i (f m')) e.symm))
  have cross : ∀ x y l m, x ∈ l → y ∈ m → r l y ≠ c x m := by
    intro x y l m hxl hym e
    have eq : A.pt (r l y) (f m) = x := by rw [e,hc]
    apply ha y m hym
    apply (A.preserves (r l y) (f m) (a y)).mp
    rw [eq,hr]
    exact hxl
  let color : Edge P L Q M → P := Sum.elim (Function.uncurry r) (Function.uncurry c)
  have hcolor : Proper color := by
    rintro ⟨x,y⟩ (⟨l,z⟩ | ⟨w,m⟩) (⟨l',z'⟩ | ⟨w',m'⟩)
    all_goals simp only [Incident, color, Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair]
    · rintro ⟨_,rfl⟩ ⟨_,rfl⟩ e
      rw [row _ _ _ e]
    · rintro ⟨hx,rfl⟩ ⟨rfl,hy⟩ e
      exact (cross _ _ _ _ hx hy e).elim
    · rintro ⟨rfl,hy⟩ ⟨hx,rfl⟩ e
      exact (cross _ _ _ _ hx hy e.symm).elim
    · rintro ⟨rfl,_⟩ ⟨rfl,_⟩ e
      rw [col _ _ _ e]
  exact ⟨(Fintype.equivFin P) ∘ color,fun z u v hu hv eq =>
    hcolor z u v hu hv ((Fintype.equivFin P).injective eq)⟩

/-- An exact criterion for colorability with any palette size. -/
theorem sharp_exact (A : SharpFamily P L) (h : Fintype.card Q ≤ Fintype.card P) (k : ℕ) :
    (∃ c : Edge P L Q M → Fin k, Proper c) ↔ Fintype.card P ≤ k := by
  constructor
  · rintro ⟨c,hc⟩
    exact (max_le_iff.mp (product_lower P L Q M c hc)).1
  intro hk
  obtain ⟨c,hc⟩ := sharp_upper P L Q M A h
  exact ⟨Fin.castLE hk ∘ c, fun z e g he hg hfg => hc z e g he hg
    (Fin.ext (congrArg (@Fin.val k) hfg))⟩

end Sharp

#print axioms Erdos19.avoiding_labels
#print axioms Erdos19.sharp_exact

section Translations

variable {P L Q M G : Type*} [Membership P L] [Membership Q M]
  [ProjectivePlane P L] [ProjectivePlane Q M]
  [Fintype P] [Fintype L] [Fintype Q] [Fintype M] [AddGroup G]

/-- Translations of any common group labeling supply the required
permutations. The group may be cyclic, abelian, or noncommutative. -/
def translated (a : G ≃ P) (b : G ≃ L)
    (h : ∀ i j k, a (i+j) ∈ b (i+k) ↔ a j ∈ b k) : SharpFamily P L where
  pt i := a.symm.trans ((Equiv.addLeft (a.symm i)).trans a)
  ln i := b.symm.trans ((Equiv.addLeft (a.symm i)).trans b)
  preserves i x l := by
    change a (a.symm i + a.symm x) ∈ b (a.symm i + b.symm l) ↔ x ∈ l
    rw [h, a.apply_symm_apply, b.apply_symm_apply]
  sharp_pt x := (a.symm.trans ((Equiv.addRight (a.symm x)).trans a)).bijective
  sharp_ln l := (a.symm.trans ((Equiv.addRight (b.symm l)).trans b)).bijective

/-- A direct incidence criterion covering cyclic planes and all other
planes given by translating a block in a group. -/
theorem translated_exact (a : G ≃ P) (b : G ≃ L)
    (h : ∀ i j k, a (i+j) ∈ b (i+k) ↔ a j ∈ b k)
    (hle : Fintype.card Q ≤ Fintype.card P) (k : ℕ) :
    (∃ c : Edge P L Q M → Fin k, Proper c) ↔ Fintype.card P ≤ k :=
  sharp_exact P L Q M (translated a b h) hle k

end Translations

#print axioms Erdos19.translated_exact
end Erdos19
