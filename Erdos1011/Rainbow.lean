import Erdos1011.Footprint

/-!
# A small witness at the lower shift

The rainbow criterion and the construction from all independent k-sets
are due to Cinna Davis and OpenAI Codex, "Two possible quadratics for
the chromatic triangle threshold", Section 4, and "Vertex covers and
the cost of computing the correction", Section 1. We implement the
one-sided version followed by an ordinary Mycielski step.
-/

namespace Erdos1011
open Finset SimpleGraph Sum

variable {m r k : ℕ} {D E : Entry}

def Rainbow (F : SimpleGraph (Fin m)) (k : ℕ) : Prop :=
  ∀ f : Fin m → Fin k, (∀ a b, F.Adj a b → f a ≠ f b) →
    ∃ U : Finset (Fin m), Stable F U ∧ U.card = k ∧ ∀ i, ∃ u ∈ U, f u = i

theorem Row.rainbow (R : Row m) (hr : 3 ≤ r) (h : R.valid r) :
    Rainbow R.core (r-2) := by
  classical
  intro f hf
  have found : ∃ U ∈ R.left, ∀ i, ∃ u ∈ U, f u = i := by
    by_contra hb
    have missing (U : ↥R.left) : ∃ i, ∀ u ∈ U.val, f u ≠ i := by
      by_contra! h'
      exact hb ⟨U.val,U.property,h'⟩
    choose p hp using missing
    have hc := (color_threshold (by omega : 0 < r)).mp (R.base_color (by omega) h)
    rw [show r-1=(r-2)+1 by omega] at hc
    apply hc
    let a (x : Fin m) : Fin ((r-2)+1) := (f x).castSucc
    let b (U : ↥R.left) : Fin ((r-2)+1) := (p U).castSucc
    let c (_ : ↥R.right) := Fin.last (r-2)
    refine ⟨Coloring.mk (Sum.elim a (Sum.elim b c)) ?_⟩
    rintro (x|x|x) (y|y|y) he
    · exact fun hz => hf _ _ he (Fin.castSucc_injective _ hz)
    · exact fun hz => hp y _ he (Fin.castSucc_injective _ hz)
    · exact Fin.castSucc_ne_last _
    · exact fun hz => hp x _ he (Fin.castSucc_injective _ hz.symm)
    · exact False.elim he
    · exact Fin.castSucc_ne_last _
    · exact (Fin.castSucc_ne_last _).symm
    · exact (Fin.castSucc_ne_last _).symm
    · exact False.elim he
  obtain ⟨U,hu,hc⟩ := found
  choose v hv hi using hc
  have hinj : Function.Injective v := fun i j he => (hi i).symm.trans ((congrArg f he).trans (hi j))
  have hs : univ.image v ⊆ U := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hv _
  have hu' := h.2.2.2.2.2.2.2.1 U hu
  exact ⟨univ.image v,fun _ ha _ hb => hu' _ (hs ha) _ (hs hb),
    by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin],
    fun i => ⟨v i,mem_image.mpr ⟨_,mem_univ _,rfl⟩,hi _⟩⟩

def rainbowLoss (m k : ℕ) := (m.choose k+1)*(m+m.choose k)

theorem one_side_profile {V : Type} [Fintype V] (F : SimpleGraph V)
    (ht : F.CliqueFree 3) (hc : ↑(k+1 : ℕ) ≤ F.chromaticNumber)
    (X : Finset V) (hs : Stable F X) (hsize : Fintype.card V = m + X.card)
    (hb : X.card ≤ m.choose k) :
    ∃ c, Profile (k+2) m c ∧ -(rainbowLoss m k : ℤ) ≤ c := by
  classical
  let W := V ⊕ V ⊕ Fin 0 ⊕ Fin 1
  let G := padded F ∅ 0 1
  let a : W := inr (inr (inr 0))
  let p : V → W := inl
  let q : V → W := fun x => inr (inl x)
  let P := insert a (X.image p)
  let Q := univ.image q
  have hp : Function.Injective p := fun _ _ h => Sum.inl.inj h
  have hq : Function.Injective q := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  have hc' : ↑(k+2 : ℕ) ≤ G.chromaticNumber := padded_chromatic F ∅ hc le_rfl
  have ht' : G.CliqueFree 3 := padded_free F ∅ ht (by simp)
  have hP : P.card = X.card + 1 := by
    rw [show P = _ from rfl,card_insert_of_notMem (by simp [a,p]),card_image_of_injective _ hp]
  have hQ : Q.card = Fintype.card V := by rw [show Q = _ from rfl,card_image_of_injective _ hq,card_univ]
  have hi : Stable G P := by
    intro x hx y hy
    simp only [P,mem_insert,mem_image] at hx hy
    rcases hx with rfl|⟨u,hu,rfl⟩ <;> rcases hy with rfl|⟨v,hv,rfl⟩
    · exact not_false
    · exact not_false
    · exact not_false
    · exact hs _ hu _ hv
  have hj : Stable G Q := by
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact not_false
  have hdis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    simp [P,a,p,q] at hx
    cases hx
  have hv : m + P.card + Q.card = Fintype.card W := by
    simp only [W,Fintype.card_sum,Fintype.card_fin]
    omega
  have hu : P.card*Q.card ≤ rainbowLoss m k :=
    Nat.mul_le_mul (by omega) (by omega)
  exact ⟨_,⟨W,inferInstance,G,P,Q,ht',hc',hi,hj,hdis,hv,rfl⟩,by omega⟩

theorem Rainbow.profile {F : SimpleGraph (Fin m)} (ht : F.CliqueFree 3) (h : Rainbow F k) :
    ∃ c, Profile (k+2) m c ∧ -(rainbowLoss m k : ℤ) ≤ c := by
  classical
  let X := (univ.powersetCard k : Finset (Finset (Fin m))).filter (Stable F)
  let V := Fin m ⊕ ↥X ⊕ Fin 0
  let G := completed F (fun a : ↥X => a.val) (fun _ : Fin 0 => ∅)
  let e : ↥X → V := fun x => inr (inl x)
  let P := univ.image e
  have hc : ↑(k+1 : ℕ) ≤ G.chromaticNumber := by
    apply (color_threshold (by omega : 0 < k+1)).mpr
    rw [Nat.add_sub_cancel]
    rintro ⟨u⟩
    obtain ⟨U,hu,hk,ha⟩ := h (fun x => u (inl x)) (fun _ _ he => u.valid he)
    have hU : U ∈ X := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hk⟩,hu⟩
    obtain ⟨x,hx,hcol⟩ := ha (u (e ⟨U,hU⟩))
    exact u.valid (show G.Adj (inl x) (e ⟨U,hU⟩) from hx) hcol
  have hG : G.CliqueFree 3 := completed_free ht (fun i => (mem_filter.mp i.property).2)
    (fun _ => by simp [Stable])
  have hs : Stable G P := by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact not_false
  have hi : Function.Injective e := fun _ _ he => Sum.inl.inj (Sum.inr.inj he)
  have hp : P.card = X.card := by
    rw [show P = _ from rfl,card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  apply one_side_profile G hG hc P hs
  · simp [V,hp]
  · have := card_le_card (filter_subset (Stable F) (univ.powersetCard k))
    simpa [hp,X] using this

end Erdos1011
