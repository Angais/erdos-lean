/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
This file copies the definition of Erdos295.k from Formal Conjectures.
It uses direct Mathlib imports and adds the finite witnesses, arithmetic
checks and proofs in this file. The original conjecture and its auxiliary
statements are omitted.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Explicit upper bounds for Erdős problem 295

Each finite witness is checked by reduction in the Lean kernel.
The definition of `k` is the one in Google DeepMind's Formal Conjectures, problem 295.
The witnesses are literal lists with consecutive runs encoded by `List.range'`.
Some large denominators are written as quotients of the common denominator.
The checked properties concern the resulting list of natural numbers.

[Reference definition](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/295.lean)
-/

namespace Erdos295

/-- The minimum length of a strictly increasing expansion of one
with all denominators at least `N`. -/
noncomputable abbrev k (N : ℕ) : ℕ :=
  sInf {k | ∃ n : Fin k → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1}

/-- Check each denominator against the current lower bound, then raise it.
The other check verifies that integer division by this denominator is exact. -/
def valid (D : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | N, x :: xs => decide (N ≤ x) && (D / x * x == D) && valid D (x+1) xs

/-- The numerator of the sum with common denominator `D`. -/
def scaled (D : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => D / x + scaled D xs

private theorem valid_spec {D N : ℕ} {xs : List ℕ} (hD : 0 < D)
    (h : valid D N xs = true) :
    (∀ x ∈ xs, N ≤ x) ∧ xs.Pairwise (· < ·) ∧
    (xs.map (fun x : ℕ => (1 / x : ℝ))).sum * D = (scaled D xs : ℝ) := by
  induction xs generalizing N with
  | nil => simp [scaled]
  | cons x xs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hx, hdiv⟩, htail⟩ := h
    obtain ⟨hlo, hord, hsum⟩ := ih htail
    refine ⟨?_, List.pairwise_cons.mpr ⟨hlo, hord⟩, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hx.trans (Nat.le_of_lt (hlo y hy))
    · have hnx : x ≠ 0 := by
        intro he
        rw [he, Nat.mul_zero] at hdiv
        exact (Nat.ne_of_gt hD) hdiv.symm
      have hreal : (D : ℝ) = (↑(D / x) : ℝ) * x := by rw [← Nat.cast_mul, hdiv]
      rw [List.map_cons, List.sum_cons, add_mul, hsum, scaled, Nat.cast_add]
      congr 1
      rw [one_div, hreal, mul_comm, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hnx), mul_one]

/-- The nonempty-set condition used to bound the minimum in the definition of `k`. -/
def HasExpansion (N m : ℕ) : Prop :=
  ∃ n : Fin m → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1

/-- A successful exact-integer check gives an actual expansion over the reals. -/
theorem expansion_of_witness (N m D : ℕ) (xs : List ℕ)
    (check : 0 < D ∧ valid D N xs = true ∧ scaled D xs = D ∧ xs.length = m) :
    HasExpansion N m := by
  obtain ⟨hD, h, hsum, rfl⟩ := check
  obtain ⟨hlo, hord, hscaled⟩ := valid_spec hD h
  refine ⟨xs.get, fun i => hlo _ (List.get_mem _ _), ?_, ?_⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.mp hord i.val j.val i.isLt j.isLt hij
  · rw [hsum] at hscaled
    rw [← Fin.sum_univ_fun_getElem xs (fun x : ℕ => (1 / x : ℝ))] at hscaled
    apply mul_right_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.ne_of_gt hD))
    rw [one_mul]
    exact hscaled

theorem k_le_of_expansion {N m : ℕ} (h : HasExpansion N m) : k N ≤ m :=
  Nat.sInf_le h

#print axioms expansion_of_witness
#print axioms k_le_of_expansion

/-- The first length for which the block beginning at `N` reaches one. -/
noncomputable def h (N : ℕ) : ℕ :=
  sInf {j : ℕ | 1 ≤ ∑ i ∈ Finset.range j, (1 / (↑(N+i) : ℝ))}

/-- For distinct increasing denominators the consecutive block has the largest
reciprocal sum at its length. Existence makes the minimum in `k` attainable. -/
theorem h_le_k {N m : ℕ} (hN : 0 < N) (hex : HasExpansion N m) : h N ≤ k N := by
  have hm : HasExpansion N (k N) :=
    Nat.sInf_mem (s := {j : ℕ | HasExpansion N j}) ⟨m,hex⟩
  obtain ⟨n,hlo,hmono,hsum⟩ := hm
  have hbound : ∀ i : Fin (k N), N + i.val ≤ n i := by
    rintro ⟨i,hi⟩
    induction i with
    | zero => exact hlo ⟨0,hi⟩
    | succ i ih =>
      have h := hmono (show (⟨i,Nat.lt_of_succ_lt hi⟩ : Fin (k N)) < ⟨i+1,hi⟩ from
        Nat.lt_succ_self _)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih _) h)
  apply Nat.sInf_le
  change 1 ≤ ∑ i ∈ Finset.range (k N), (1 / (↑(N+i) : ℝ))
  rw [Finset.sum_range]
  apply le_trans hsum.ge
  exact Finset.sum_le_sum fun i _ =>
    div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (Nat.add_pos_left hN i.val))
      (Nat.cast_le.mpr (hbound i))

#print axioms h_le_k

/-- Outward-rounded bounds certify the exact crossing without any real arithmetic
in the finite computations. -/
private theorem crossing (N t W : ℕ)
    (check : 0 < N ∧ 0 < W ∧
      (∑ i ∈ Finset.range (t-1), (W/(N+i) + 1)) < W ∧
      W ≤ ∑ i ∈ Finset.range t, W/(N+i)) : h N = t := by
  obtain ⟨hN,hW,hu,hl⟩ := check
  have hw : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hpos : ∀ i : ℕ, 0 < N+i := fun i => Nat.add_pos_left hN i
  have reach : 1 ≤ ∑ i ∈ Finset.range t, (1 / (↑(N+i) : ℝ)) := by
    apply (mul_le_mul_iff_right₀ hw).mp
    rw [mul_one, Finset.mul_sum]
    have hc := (Nat.cast_le (α := ℝ)).mpr hl
    rw [Nat.cast_sum] at hc
    refine hc.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← div_eq_mul_one_div]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (hpos i))).mpr
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.div_mul_le_self W (N+i))
  have miss : (∑ i ∈ Finset.range (t-1), (1 / (↑(N+i) : ℝ))) < 1 := by
    apply (mul_lt_mul_iff_right₀ hw).mp
    rw [mul_one, Finset.mul_sum]
    have hc := (Nat.cast_lt (α := ℝ)).mpr hu
    rw [Nat.cast_sum] at hc
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hc
    rw [← div_eq_mul_one_div]
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hpos i))).mpr
    rw [← Nat.cast_mul, mul_comm _ (N+i)]
    exact Nat.cast_le.mpr (Nat.lt_mul_div_succ W (hpos i)).le
  have hfirst : 1 ≤ ∑ i ∈ Finset.range (h N), (1 / (↑(N+i) : ℝ)) :=
    Nat.sInf_mem (s := {j : ℕ | 1 ≤ ∑ i ∈ Finset.range j, (1 / (↑(N+i) : ℝ))}) ⟨t,reach⟩
  apply le_antisymm (Nat.sInf_le reach)
  by_contra! hlt
  change h N < t at hlt
  apply miss.not_ge
  refine hfirst.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show h N ≤ t-1 by omega)) ?_)
  exact fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

private theorem row {N m q : ℕ} (t : ℕ) (hk : k N ≤ m)
    (check : 0 < N ∧ (0 : ℕ) < 1000000000 ∧
      (∑ i ∈ Finset.range (t-1), (1000000000/(N+i) + 1)) < 1000000000 ∧
      1000000000 ≤ ∑ i ∈ Finset.range t, 1000000000/(N+i))
    (bounds : m ≤ t + q ∧ m ≤ 2*N - 5) : k N ≤ h N + q ∧ k N ≤ 2*N - 5 := by
  rw [crossing N t 1000000000 check]
  exact ⟨hk.trans bounds.1, hk.trans bounds.2⟩

/- Generated certificates begin here. See notes/295/generate.py. -/

def common32 : ℕ :=
  1182266884102822267511361600

def witness32 : List ℕ :=
  List.flatten [
    List.range' 32 35,
    [68, 69, 70, 72, 74, 75, 76, 77, 78, 80, 82, 84, 85, 86, 92, 93, 95, 98, 102, 111, 118,
     3607369740, 4321215901138752, 1729478827740696228]
  ]

theorem expansion_32 : HasExpansion 32 59 :=
  expansion_of_witness 32 59 common32 witness32 (by decide +kernel)

theorem k_32_le : k 32 ≤ 59 := k_le_of_expansion expansion_32

#print axioms expansion_32
#print axioms k_32_le

def common33 : ℕ :=
  68665583670824812314924205065724254878606400

def witness33 : List ℕ :=
  List.flatten [
    List.range' 33 48,
    [82, 83, 84, 85, 86, 87, 90, 92, 3358044, 96434699920, 98474561632302912,
     22451803837147541519471952, 5261730549488491365128291575917567423648]
  ]

theorem expansion_33 : HasExpansion 33 61 :=
  expansion_of_witness 33 61 common33 witness33 (by decide +kernel)

theorem k_33_le : k 33 ≤ 61 := k_le_of_expansion expansion_33

#print axioms expansion_33
#print axioms k_33_le

def common34 : ℕ :=
  61864479244448380792067018443200

def witness34 : List ℕ :=
  List.flatten [
    List.range' 34 39,
    [74, 75, 76, 77, 78, 80, 82, 84, 85, 86, 87, 90, 91, 93, 94, 95, 100, 108, 111, 119,
     608385757, 2429653970311425, 1304554536289826162880, 268131963924205461035986800]
  ]

theorem expansion_34 : HasExpansion 34 63 :=
  expansion_of_witness 34 63 common34 witness34 (by decide +kernel)

theorem k_34_le : k 34 ≤ 63 := k_le_of_expansion expansion_34

#print axioms expansion_34
#print axioms k_34_le

def common35 : ℕ :=
  32433859254793982911622772305630400

def witness35 : List ℕ :=
  List.flatten [
    List.range' 35 46,
    [82, 84, 85, 86, 87, 88, 90, 91, 92, 95, 99, 100, 105, 108, 4105857, 485522768955,
     161607332034125406, 1846714354271593440650016, 3464520033944225401006400]
  ]

theorem expansion_35 : HasExpansion 35 65 :=
  expansion_of_witness 35 65 common35 witness35 (by decide +kernel)

theorem k_35_le : k 35 ≤ 65 := k_le_of_expansion expansion_35

#print axioms expansion_35
#print axioms k_35_le

def common36 : ℕ :=
  410555180440430163438262940577600

def witness36 : List ℕ :=
  List.flatten [
    List.range' 36 43,
    [80, 82, 84, 85, 86, 87, 88, 91, 92, 94, 95, 96, 102, 105, 106, 114, 115, 119, 123, 135,
     40875961100, 44589412261555504, 1563124734448923772172592,
     98007920849947520515221518400]
  ]

theorem expansion_36 : HasExpansion 36 67 :=
  expansion_of_witness 36 67 common36 witness36 (by decide +kernel)

theorem k_36_le : k 36 ≤ 67 := k_le_of_expansion expansion_36

#print axioms expansion_36
#print axioms k_36_le

def common37 : ℕ :=
  410555180440430163438262940577600

def witness37 : List ℕ :=
  List.flatten [
    List.range' 37 42,
    [80, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 104, 108, 115,
     119, 697779, 8848439208, 29520097259927092, 302126182512461761053600,
     93244419813861040980754699200]
  ]

theorem expansion_37 : HasExpansion 37 69 :=
  expansion_of_witness 37 69 common37 witness37 (by decide +kernel)

theorem k_37_le : k 37 ≤ 69 := k_le_of_expansion expansion_37

#print axioms expansion_37
#print axioms k_37_le

def common38 : ℕ :=
  8076030954443701744994070304101969600

def witness38 : List ℕ :=
  List.flatten [
    List.range' 38 51,
    [90, 91, 92, 93, 94, 95, 96, 98, 100, 105, 106, 108, 110, 117, 995408582,
     797685710309631, 1062596501685830959848, 14133127068945899676690155400,
     255287844300417314524863926160960]
  ]

theorem expansion_38 : HasExpansion 38 70 :=
  expansion_of_witness 38 70 common38 witness38 (by decide +kernel)

theorem k_38_le : k 38 ≤ 70 := k_le_of_expansion expansion_38

#print axioms expansion_38
#print axioms k_38_le

def common39 : ℕ :=
  8076030954443701744994070304101969600

def witness39 : List ℕ :=
  List.flatten [
    List.range' 39 50,
    [90, 91, 92, 93, 94, 95, 96, 99, 100, 104, 105, 106, 108, 111, 115, 119, 120, 25528896,
     2613960161120, 27686363222086869300, 2529387806166821695995087840,
     2423778797852251424067848230522800]
  ]

theorem expansion_39 : HasExpansion 39 72 :=
  expansion_of_witness 39 72 common39 witness39 (by decide +kernel)

theorem k_39_le : k 39 ≤ 72 := k_le_of_expansion expansion_39

#print axioms expansion_39
#print axioms k_39_le

def common40 : ℕ :=
  410555180440430163438262940577600

def witness40 : List ℕ :=
  List.flatten [
    List.range' 40 39,
    [80, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 104, 105, 106,
     108, 110, 111, 114, 115, 116, 117, 122, 123, 124, 16166512544, 93232426850833600,
     253851460477616447431920, 79441791880888189519787720700]
  ]

theorem expansion_40 : HasExpansion 40 74 :=
  expansion_of_witness 40 74 common40 witness40 (by decide +kernel)

theorem k_40_le : k 40 ≤ 74 := k_le_of_expansion expansion_40

#print axioms expansion_40
#print axioms k_40_le

def common41 : ℕ :=
  97301577764381948734868316916891200

def witness41 : List ℕ :=
  List.flatten [
    List.range' 41 42,
    [84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 104, 105, 108, 110, 112,
     116, 117, 118, 123, 129, 130, 133, 134, 138, 145, 97659673020, 800582332429454400,
     14147069773877419389568740, 7759296472438751892732720647280]
  ]

theorem expansion_41 : HasExpansion 41 76 :=
  expansion_of_witness 41 76 common41 witness41 (by decide +kernel)

theorem k_41_le : k 41 ≤ 76 := k_le_of_expansion expansion_41

#print axioms expansion_41
#print axioms k_41_le

def common42 : ℕ :=
  69720375229712477164533808935312303556800

def witness42 : List ℕ :=
  List.flatten [
    List.range' 42 59,
    [102, 104, 105, 106, 108, 110, 112, 114, 119, 120, 122, 123, 124, 237827898,
     124541734949450, 6458890226412888281654, 327559357348728981083919593100,
     1310463013496520746981001888576]
  ]

theorem expansion_42 : HasExpansion 42 77 :=
  expansion_of_witness 42 77 common42 witness42 (by decide +kernel)

theorem k_42_le : k 42 ≤ 77 := k_le_of_expansion expansion_42

#print axioms expansion_42
#print axioms k_42_le

def common43 : ℕ :=
  5358777760530930707343233088577038963679204800

def witness43 : List ℕ :=
  List.flatten [
    List.range' 43 60,
    [104, 105, 106, 108, 110, 112, 115, 117, 119, 123, 124, 130, 133, 148, 4501544410,
     24261410228692950, 1200262645116359327487600, 157522030414157001327756470598240,
     2144227276122597230412250927240513917120]
  ]

theorem expansion_43 : HasExpansion 43 79 :=
  expansion_of_witness 43 79 common43 witness43 (by decide +kernel)

theorem k_43_le : k 43 ≤ 79 := k_le_of_expansion expansion_43

#print axioms expansion_43
#print axioms k_43_le

def common44 : ℕ :=
  69720375229712477164533808935312303556800

def witness44 : List ℕ :=
  List.flatten [
    List.range' 44 57,
    [102, 104, 105, 106, 108, 110, 111, 114, 115, 116, 117, 118, 119, 122, 124, 130, 132,
     143, 146, 198232920, 29855323651725, 428255431550226648459,
     433013921735005155739174900920, 3665827605537224731296798408712987200]
  ]

theorem expansion_44 : HasExpansion 44 81 :=
  expansion_of_witness 44 81 common44 witness44 (by decide +kernel)

theorem k_44_le : k 44 ≤ 81 := k_le_of_expansion expansion_44

#print axioms expansion_44
#print axioms k_44_le

def common45 : ℕ :=
  69720375229712477164533808935312303556800

def witness45 : List ℕ :=
  List.flatten [
    List.range' 45 56,
    [102, 104, 105, 106, 108, 110, 111, 112, 115, 116, 120, 126, 129, 130, 133, 136, 138,
     144, 145, 152, 153, 158, 160, 105950120719400, 124475647539839879842650,
     10183936613529684832749642283200, 34109772617276162996347264645456117200]
  ]

theorem expansion_45 : HasExpansion 45 83 :=
  expansion_of_witness 45 83 common45 witness45 (by decide +kernel)

theorem k_45_le : k 45 ≤ 83 := k_le_of_expansion expansion_45

#print axioms expansion_45
#print axioms k_45_le

def common46 : ℕ :=
  69720375229712477164533808935312303556800

def witness46 : List ℕ :=
  List.flatten [
    List.range' 46 55,
    [102, 104, 105, 106, 108, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 124, 126,
     129, 132, 134, 135, 146, 147, 148, 155, 1709428149, 23694620373355932,
     632582891761806672418368, 49910967123837552603194427403300,
     83397578025971862637002163798220458800]
  ]

theorem expansion_46 : HasExpansion 46 85 :=
  expansion_of_witness 46 85 common46 witness46 (by decide +kernel)

theorem k_46_le : k 46 ≤ 85 := k_le_of_expansion expansion_46

#print axioms expansion_46
#print axioms k_46_le

def common47 : ℕ :=
  69720375229712477164533808935312303556800

def witness47 : List ℕ :=
  List.flatten [
    List.range' 47 54,
    [102, 104, 105, 106, 108, 110, 111, 112, 114, 115, 116, 117, 118, 119, 122, 123, 124,
     126, 129, 130, 132, 138, 142, 144, 145, 150, 153, 155, 17736978840, 3085322833854710176,
     698802365189097855539690760, 4231127765456018213689239474371520]
  ]

theorem expansion_47 : HasExpansion 47 86 :=
  expansion_of_witness 47 86 common47 witness47 (by decide +kernel)

theorem k_47_le : k 47 ≤ 86 := k_le_of_expansion expansion_47

#print axioms expansion_47
#print axioms k_47_le

def common48 : ℕ :=
  77607213796072782293863037935883766647448772800

def witness48 : List ℕ :=
  List.flatten [
    List.range' 48 61,
    [110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 122, 123, 129, 130, 132, 134, 140,
     141, 146, 147, 160, 162, 151807129890, 708496611222429744, 621113918087815436052634320,
     293264414636427065330283973520693097, 644487188653369393805384936810282324318400]
  ]

theorem expansion_48 : HasExpansion 48 88 :=
  expansion_of_witness 48 88 common48 witness48 (by decide +kernel)

theorem k_48_le : k 48 ≤ 88 := k_le_of_expansion expansion_48

#print axioms expansion_48
#print axioms k_48_le

def common49 : ℕ :=
  77607213796072782293863037935883766647448772800

def witness49 : List ℕ :=
  List.flatten [
    List.range' 49 60,
    [110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 122, 123, 129, 130, 132, 134, 136,
     140, 141, 144, 146, 147, 153, 160, 162, 151807129890, 708496611222429744,
     621113918087815436052634320, 293264414636427065330283973520693097,
     644487188653369393805384936810282324318400]
  ]

theorem expansion_49 : HasExpansion 49 90 :=
  expansion_of_witness 49 90 common49 witness49 (by decide +kernel)

theorem k_49_le : k 49 ≤ 90 := k_le_of_expansion expansion_49

#print axioms expansion_49
#print axioms k_49_le

def common50 : ℕ :=
  8459186303771933270031071135011330564571916235200

def witness50 : List ℕ :=
  List.flatten [
    List.range' 50 63,
    [114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 129, 130, 132, 133, 134, 136,
     140, 141, 144, 145, 146, 152, 25315347, 241591897562400, 15118730623524596074650,
     18413345774057975037658423680800, 1846446988138238158177294893814792145064,
     2022277385553892725324186262254680986032014400]
  ]

theorem expansion_50 : HasExpansion 50 92 :=
  expansion_of_witness 50 92 common50 witness50 (by decide +kernel)

theorem k_50_le : k 50 ≤ 92 := k_le_of_expansion expansion_50

#print axioms expansion_50
#print axioms k_50_le

def common51 : ℕ :=
  1749342047920660916901891145781670987072592322134428432000

def witness51 : List ℕ :=
  List.flatten [
    List.range' 51 82,
    [134, 138, 142, 145, 148, 34105665, 102777491240502, 75058338325821869065520,
     4341941622747353115514780581552000, 20057762361551694491054890779991349578416000,
     3767933056169049793982159440890494963227494980592000]
  ]

theorem expansion_51 : HasExpansion 51 93 :=
  expansion_of_witness 51 93 common51 witness51 (by decide +kernel)

theorem k_51_le : k 51 ≤ 93 := k_le_of_expansion expansion_51

#print axioms expansion_51
#print axioms k_51_le

def common52 : ℕ :=
  1749342047920660916901891145781670987072592322134428432000

def witness52 : List ℕ :=
  List.flatten [
    List.range' 52 82,
    [136, 141, 142, 143, 152, 156, 166, 2440089696, 5310795237088185,
     9723546734589701009396400, 16221838699619919599562384553872000,
     36737546265845815592605623193548161783647374,
     16827569679900547998953691444250768397339862750]
  ]

theorem expansion_52 : HasExpansion 52 95 :=
  expansion_of_witness 52 95 common52 witness52 (by decide +kernel)

theorem k_52_le : k 52 ≤ 95 := k_le_of_expansion expansion_52

#print axioms expansion_52
#print axioms k_52_le

def common53 : ℕ :=
  10514768575588513054648621420819083891762891880353600

def witness53 : List ℕ :=
  List.flatten [
    List.range' 53 72,
    [126, 129, 130, 132, 133, 135, 136, 141, 142, 143, 144, 146, 147, 162, 164, 165, 168,
     171, 174, 176, 1732971148180, 84072598508479556256, 166317952797830454207346267200,
     1828036927825637310178126445672880803880,
     201749272335632853422015837538260944237363135200]
  ]

theorem expansion_53 : HasExpansion 53 97 :=
  expansion_of_witness 53 97 common53 witness53 (by decide +kernel)

theorem k_53_le : k 53 ≤ 97 := k_le_of_expansion expansion_53

#print axioms expansion_53
#print axioms k_53_le

def common54 : ℕ :=
  52573842877942565273243107104095419458814459401768000

def witness54 : List ℕ :=
  List.flatten [
    List.range' 54 73,
    [129, 130, 132, 133, 134, 135, 136, 138, 140, 141, 143, 144, 146, 147, 148, 154, 155,
     160, 168, 175, 26330962280, 120548608518296777, 76629640964024168842127600,
     8605265269203898242487180802931000, 4916679092471540263445568151895256702538500,
     2138158494733489515807494684138151441842515392]
  ]

theorem expansion_54 : HasExpansion 54 99 :=
  expansion_of_witness 54 99 common54 witness54 (by decide +kernel)

theorem k_54_le : k 54 ≤ 99 := k_le_of_expansion expansion_54

#print axioms expansion_54
#print axioms k_54_le

def common55 : ℕ :=
  10514768575588513054648621420819083891762891880353600

def witness55 : List ℕ :=
  List.flatten [
    List.range' 55 70,
    [126, 129, 130, 132, 133, 134, 135, 136, 138, 140, 141, 142, 143, 144, 145, 147, 148,
     152, 153, 154, 155, 159, 161, 170, 171, 181564760, 1386166773151632,
     24313016412023399547410, 36835931743646379655045820046192,
     6683930545571511159576546917530846251840, 51442454570682270311252053540014880977313725]
  ]

theorem expansion_55 : HasExpansion 55 101 :=
  expansion_of_witness 55 101 common55 witness55 (by decide +kernel)

theorem k_55_le : k 55 ≤ 101 := k_le_of_expansion expansion_55

#print axioms expansion_55
#print axioms k_55_le

def common56 : ℕ :=
  1749342047920660916901891145781670987072592322134428432000

def witness56 : List ℕ :=
  List.flatten [
    List.range' 56 81,
    [138, 140, 141, 143, 144, 145, 146, 147, 148, 152, 153, 160, 162, 165, 174, 2179195720,
     19497901638321288, 3152223059877299919821310, 10373549217872320474226317784172672,
     60770095669958742678552864103421210483642745,
     1106503404201905240664487708626933305927644349988000]
  ]

theorem expansion_56 : HasExpansion 56 102 :=
  expansion_of_witness 56 102 common56 witness56 (by decide +kernel)

theorem k_56_le : k 56 ≤ 102 := k_le_of_expansion expansion_56

#print axioms expansion_56
#print axioms k_56_le

def common57 : ℕ :=
  13353756090997411579403749204440236542538872688049072000

def witness57 : List ℕ :=
  List.flatten [
    List.range' 57 74,
    [132, 133, 134, 135, 136, 138],
    List.range' 140 9,
    [152, 154, 156, 160, 161, 162, 164, 166, 180, 541631900, 4531361568010563,
     2139577115971423882773800, 1782249147714344212308396971235200,
     9360946851711016523674755834627477265069875,
     257545922680760107606629685717265892816564564861120]
  ]

theorem expansion_57 : HasExpansion 57 104 :=
  expansion_of_witness 57 104 common57 witness57 (by decide +kernel)

theorem k_57_le : k 57 ≤ 104 := k_le_of_expansion expansion_57

#print axioms expansion_57
#print axioms k_57_le

def common58 : ℕ :=
  13353756090997411579403749204440236542538872688049072000

def witness58 : List ℕ :=
  List.flatten [
    List.range' 58 73,
    [132, 133, 134, 135, 136, 138],
    List.range' 140 8,
    [150, 152, 153, 154, 155, 156, 159, 161, 170, 171, 172, 177, 190, 6179056092,
     15277487724595098, 2649651735087577612552875, 58114850600911247594689647283907760,
     93695601118313443897378359387547550204092650,
     6523574055201471216122984467239978770170431210576000]
  ]

theorem expansion_58 : HasExpansion 58 106 :=
  expansion_of_witness 58 106 common58 witness58 (by decide +kernel)

theorem k_58_le : k 58 ≤ 106 := k_le_of_expansion expansion_58

#print axioms expansion_58
#print axioms k_58_le

def common59 : ℕ :=
  13353756090997411579403749204440236542538872688049072000

def witness59 : List ℕ :=
  List.flatten [
    List.range' 59 72,
    [132, 133, 134, 135, 136, 138],
    List.range' 140 9,
    [153, 154, 155, 156, 158, 159, 160, 161, 165, 168, 170, 182, 183, 184, 188, 74657936430,
     932202713066852178, 351069102180596157273436500, 5096532204423230557601567814324091200,
     14075595932893693848039813566560158650631085440,
     29284552831134674516236292115000518733637878701862000]
  ]

theorem expansion_59 : HasExpansion 59 108 :=
  expansion_of_witness 59 108 common59 witness59 (by decide +kernel)

theorem k_59_le : k 59 ≤ 108 := k_le_of_expansion expansion_59

#print axioms expansion_59
#print axioms k_59_le

def common60 : ℕ :=
  6676878045498705789701874602220118271269436344024536000

def witness60 : List ℕ :=
  List.flatten [
    List.range' 60 68,
    [129, 130, 132, 133, 134, 135, 136, 138],
    List.range' 140 9,
    [150, 152, 153, 154, 155, 156, 159, 162, 164, 165, 166, 168, 170, 171, 172, 175, 176,
     187, 188, 2018533440, 279320454081474575, 248143209168761568122230770,
     369073795529008193901165836929781415, 269880274187198235458650370991287261140794000,
     2394863000537555878659208967797746869178420496422000]
  ]

theorem expansion_60 : HasExpansion 60 110 :=
  expansion_of_witness 60 110 common60 witness60 (by decide +kernel)

theorem k_60_le : k 60 ≤ 110 := k_le_of_expansion expansion_60

#print axioms expansion_60
#print axioms k_60_le

def common61 : ℕ :=
  33312720618553145840562713089120360606823375590405920630576000

def witness61 : List ℕ :=
  List.flatten [
    List.range' 61 88,
    [150, 153, 154, 155, 156, 158, 161, 162, 164, 165, 172, 174, 180, 182, 183, 184, 195,
     136429390055, 2935951146689850016, 15289685229582934905274382700,
     176314143779132470745075679812130037152,
     378745884244904719748698117558392464941567632000,
     95626185881873976187443918111861043640626975205262084000]
  ]

theorem expansion_61 : HasExpansion 61 111 :=
  expansion_of_witness 61 111 common61 witness61 (by decide +kernel)

theorem k_61_le : k 61 ≤ 111 := k_le_of_expansion expansion_61

#print axioms expansion_61
#print axioms k_61_le

def common62 : ℕ :=
  33312720618553145840562713089120360606823375590405920630576000

def witness62 : List ℕ :=
  List.flatten [
    List.range' 62 87,
    [150, 152, 153, 154, 155, 158, 160, 162, 164, 165, 170, 171, 176, 177, 178, 185, 186,
     192, 194, 200, 853990873281, 121222042943261841856, 2424415368376869813519371421120,
     2844262836949528433464065379076970804000,
     19007825447249552017187837525521583440592022576000,
     546899143330594067516461667473081832920005509430094573000]
  ]

theorem expansion_62 : HasExpansion 62 113 :=
  expansion_of_witness 62 113 common62 witness62 (by decide +kernel)

theorem k_62_le : k 62 ≤ 113 := k_le_of_expansion expansion_62

#print axioms expansion_62
#print axioms k_62_le

def common63 : ℕ :=
  749502901196827228266820481792118993292919127408542808267329424000

def witness63 : List ℕ :=
  List.flatten [
    List.range' 63 92,
    [156, 158, 159, 160, 161, 162, 164, 165, 170, 171, 172, 176, 177, 178, 187, 188,
     2031677760, 25646607362511135, 3925049946681117565294900,
     6427951987736987746724655997769280, 60614033197921444857449617685465674045669300,
     17038157937000631750216169758885080689709385504867200,
     378120885811883306275632401223360865317302042202336424008000]
  ]

theorem expansion_63 : HasExpansion 63 115 :=
  expansion_of_witness 63 115 common63 witness63 (by decide +kernel)

theorem k_63_le : k 63 ≤ 115 := k_le_of_expansion expansion_63

#print axioms expansion_63
#print axioms k_63_le

def common64 : ℕ :=
  1749342047920660916901891145781670987072592322134428432000

def witness64 : List ℕ :=
  List.flatten [
    List.range' 64 73,
    [138],
    List.range' 140 9,
    [150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 164, 165, 166, 168, 171, 172,
     174, 175, 176, 178, 182, 186, 192, 196, 200, 202, 205, 59678154832, 895326166088406000,
     118101107444438000398760475, 352460497723819767391299299400491200,
     656153578916242422054632972527868731293282000,
     11143654632857867620297304423985520458352235761872000]
  ]

theorem expansion_64 : HasExpansion 64 117 :=
  expansion_of_witness 64 117 common64 witness64 (by decide +kernel)

theorem k_64_le : k 64 ≤ 117 := k_le_of_expansion expansion_64

#print axioms expansion_64
#print axioms k_64_le

def common65 : ℕ :=
  33312720618553145840562713089120360606823375590405920630576000

def witness65 : List ℕ :=
  List.flatten [
    List.range' 65 84,
    [150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 164, 165, 166, 168, 170, 171,
     172, 175, 176, 177, 180, 185, 186, 187, 188, 192, 210, 1337042896, 49013597628703008,
     23710138843825603738440300, 31611321142927753673905244411645250,
     19795336285427123155785802602556444012627584,
     104014140579361235917301345708851043157186066804209280,
     156397749382878618969777995723569768107151998077023101552000]
  ]

theorem expansion_65 : HasExpansion 65 119 :=
  expansion_of_witness 65 119 common65 witness65 (by decide +kernel)

theorem k_65_le : k 65 ≤ 119 := k_le_of_expansion expansion_65

#print axioms expansion_65
#print axioms k_65_le

def common66 : ℕ :=
  13353756090997411579403749204440236542538872688049072000

def witness66 : List ℕ :=
  List.flatten [
    List.range' 66 65,
    [132, 133, 134, 135, 136, 138],
    List.range' 140 9,
    [150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 164, 165, 166, 168, 170, 171,
     172, 174, 175, 176, 177, 178, 180, 182, 183, 184, 185, 186, 188, 190, 195, 196, 203,
     215, 429647589, 4130925142230315, 489896692813869803533500,
     24782393358449939354356866911784000, 51122620770571729011847551224797641395664000,
     2880447819455869624547832011311526432816840528052000]
  ]

theorem expansion_66 : HasExpansion 66 121 :=
  expansion_of_witness 66 121 common66 witness66 (by decide +kernel)

theorem k_66_le : k 66 ≤ 121 := k_le_of_expansion expansion_66

#print axioms expansion_66
#print axioms k_66_le

def common67 : ℕ :=
  117671955487901874837890815641362681946988303003141220897970719568000

def witness67 : List ℕ :=
  List.flatten [
    List.range' 67 96,
    [164, 165, 166, 168, 170, 171, 172, 174, 176, 177, 178, 180, 182, 183, 185, 186, 190,
     204, 213, 4645142208, 4922376770050875, 2343873059241040909533700,
     4655545775381468389617809711571474, 45080147258064476173298260007140492932815808,
     1520228816526000905888899104795639261914680393588842450,
     2637261155290389180346731563714172929626130191244564443353072000]
  ]

theorem expansion_67 : HasExpansion 67 122 :=
  expansion_of_witness 67 122 common67 witness67 (by decide +kernel)

theorem k_67_le : k 67 ≤ 122 := k_le_of_expansion expansion_67

#print axioms expansion_67
#print axioms k_67_le

def common68 : ℕ :=
  33312720618553145840562713089120360606823375590405920630576000

def witness68 : List ℕ :=
  List.flatten [
    List.range' 68 81,
    [150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 164, 165, 166, 168, 170, 171,
     172, 174, 175, 176, 177, 180, 182, 183, 185, 188, 189, 190, 192, 194, 198, 209, 210,
     212, 214, 220, 853743986760, 61856155766822932566, 674555895607502537527333984380,
     10111085238326905007086885443005305423500,
     54477940396518692394976429230791736746771234829000,
     18435373889625426585812237459391455786841934471724361168000]
  ]

theorem expansion_68 : HasExpansion 68 124 :=
  expansion_of_witness 68 124 common68 witness68 (by decide +kernel)

theorem k_68_le : k 68 ≤ 124 := k_le_of_expansion expansion_68

#print axioms expansion_68
#print axioms k_68_le

def common69 : ℕ :=
  117671955487901874837890815641362681946988303003141220897970719568000

def witness69 : List ℕ :=
  List.flatten [
    List.range' 69 94,
    [164, 165, 166, 168, 170, 171, 172, 174, 175, 176, 177, 178, 180, 183, 187, 188, 190,
     192, 198, 201, 202, 207, 210, 213, 215, 1000455977565, 3598514854737723270,
     3397780399802830099382906400, 22607041017787551141218639362413288000,
     41498143725492897038918130241084422763704304593,
     150948334073330779650906398644466214206216180256796675200,
     1897628696789257778388821410117121140896440945059526219931796800]
  ]

theorem expansion_69 : HasExpansion 69 126 :=
  expansion_of_witness 69 126 common69 witness69 (by decide +kernel)

theorem k_69_le : k 69 ≤ 126 := k_le_of_expansion expansion_69

#print axioms expansion_69
#print axioms k_69_le

def common70 : ℕ :=
  749502901196827228266820481792118993292919127408542808267329424000

def witness70 : List ℕ :=
  List.flatten [
    List.range' 70 87,
    [158, 159, 160, 161, 162, 164, 165, 166, 168, 170, 171, 172, 174, 175, 176, 177, 178,
     180, 182, 183, 184, 188, 189, 190, 194, 195, 196, 200, 201, 204, 208, 210, 214, 217,
     211989986885, 715382248225872305, 1086533214142284166715156700,
     5253858066007274600750904220145976936, 129344458409482110530500073975915103767102041500,
     202957776084879236898943612463973304543855565907817874100,
     349093107217898103524369111221294361105225490176312439807792000]
  ]

theorem expansion_70 : HasExpansion 70 128 :=
  expansion_of_witness 70 128 common70 witness70 (by decide +kernel)

theorem k_70_le : k 70 ≤ 128 := k_le_of_expansion expansion_70

#print axioms expansion_70
#print axioms k_70_le

def common71 : ℕ :=
  41640927904370300154508936603455936348626591748630593262827592445686864000

def witness71 : List ℕ :=
  List.flatten [
    List.range' 71 102,
    [174, 175, 176, 177, 178, 180, 182, 187, 188, 189, 190, 192, 194, 195, 201, 203, 204,
     205, 212, 215, 2067946489518, 206866138509500778000, 261152179668140765398622213440,
     4012430614521053567253451224343175016000,
     32674343451652949434694230784722781009784114994000,
     25089378401497531445882123119935043746581099455072871433600,
     588286215271653192300021214047294054593645714480300031473848653120]
  ]

theorem expansion_71 : HasExpansion 71 129 :=
  expansion_of_witness 71 129 common71 witness71 (by decide +kernel)

theorem k_71_le : k 71 ≤ 129 := k_le_of_expansion expansion_71

#print axioms expansion_71
#print axioms k_71_le

def common72 : ℕ :=
  171217886097869665704535860635733089664856708364580853975224869153792303184000

def witness72 : List ℕ :=
  List.flatten [
    List.range' 72 97,
    [170, 171, 172, 174, 175, 176, 177, 178, 180, 182, 183, 184, 185, 187, 188, 189, 194,
     196, 201, 202, 204, 205, 206, 208, 209, 218, 222, 403193409990, 35245115980572774276,
     30831974976621263807889103500, 287670781057959126390244926708631937000,
     61371777155446740543448852330764174819273470765526,
     3623896710924766675359626222561255033676283063310149015812992,
     613642231947032157373585776372064952122185785079884625145713584603250]
  ]

theorem expansion_72 : HasExpansion 72 131 :=
  expansion_of_witness 72 131 common72 witness72 (by decide +kernel)

theorem k_72_le : k 72 ≤ 131 := k_le_of_expansion expansion_72

#print axioms expansion_72
#print axioms k_72_le

def common73 : ℕ :=
  19180528744528005598576202949542117157359093389512019006369227289584000

def witness73 : List ℕ :=
  List.flatten [
    List.range' 73 94,
    [168, 170, 171, 172, 174, 175, 176, 177, 178, 180],
    List.range' 182 9,
    [192, 195, 196, 198, 200, 201, 203, 205, 216, 221, 222, 226, 228, 356622969240,
     36854859114696975462, 280546300204500500552873365875,
     10288569286046997593712834783580615921425,
     106109835761118921763762614750139833909796866619200,
     67379747874829082188559134199361686133857115622655343384000,
     238496243116616879547413293550182661044582676584372092903504000]
  ]

theorem expansion_73 : HasExpansion 73 133 :=
  expansion_of_witness 73 133 common73 witness73 (by decide +kernel)

theorem k_73_le : k 73 ≤ 133 := k_le_of_expansion expansion_73

#print axioms expansion_73
#print axioms k_73_le

def common74 : ℕ :=
  7203880527456061926730046032397876988312400372513092634469173493103827472000

def witness74 : List ℕ :=
  List.flatten [
    List.range' 74 105,
    [180],
    List.range' 182 9,
    [192, 194, 195, 196, 198, 201, 202, 207, 208, 217, 218, 230, 17933162100,
     179531041095371966, 9335275538351012575906350, 7393884204621162239537394231377280,
     16531757521783601070108129522373169975955150,
     22593516083819050088695821266330147805598210402224000,
     22168979834737073741828485556454239585326636476077459280036000,
     4755667601745222915205282042302560926111253290049103963277750706928000]
  ]

theorem expansion_74 : HasExpansion 74 135 :=
  expansion_of_witness 74 135 common74 witness74 (by decide +kernel)

theorem k_74_le : k 74 ≤ 135 := k_le_of_expansion expansion_74

#print axioms expansion_74
#print axioms k_74_le

def common75 : ℕ :=
  7203880527456061926730046032397876988312400372513092634469173493103827472000

def witness75 : List ℕ :=
  List.flatten [
    List.range' 75 104,
    [180],
    List.range' 182 9,
    [192, 194, 198, 200, 203, 204, 206, 208, 209, 212, 213, 216, 219, 222, 224, 244350732483,
     2015613753304678800, 2224719253193586628636118000,
     33956943450592487286241196934634881264, 11828406080486174618195287876018370698681036500,
     15806796300131730943568720370594712320493599122143177875,
     4636487547029201478648355526896935936919062898966148079088653400,
     31482051906286734083819713896636630561837213471050333811730245790904960]
  ]

theorem expansion_75 : HasExpansion 75 137 :=
  expansion_of_witness 75 137 common75 witness75 (by decide +kernel)

theorem k_75_le : k 75 ≤ 137 := k_le_of_expansion expansion_75

#print axioms expansion_75
#print axioms k_75_le

def common76 : ℕ :=
  41640927904370300154508936603455936348626591748630593262827592445686864000

def witness76 : List ℕ :=
  List.flatten [
    List.range' 76 97,
    [174, 175, 176, 177, 178, 180],
    List.range' 182 9,
    [192, 194, 195, 196, 198, 200, 201, 202, 207, 209, 210, 212, 213, 214, 215, 216, 226,
     228, 235, 291430535760, 16763270207137676040, 97965024620520000088330935750,
     322069743533520174882968848282083908328,
     13963169582811470056433259860855568255503817617760,
     25012295510042117363035756638248262706232736437862165843375,
     1628734433762526541869631066403683601977584826582118862743168]
  ]

theorem expansion_76 : HasExpansion 76 138 :=
  expansion_of_witness 76 138 common76 witness76 (by decide +kernel)

theorem k_76_le : k 76 ≤ 138 := k_le_of_expansion expansion_76

#print axioms expansion_76
#print axioms k_76_le

def common77 : ℕ :=
  41640927904370300154508936603455936348626591748630593262827592445686864000

def witness77 : List ℕ :=
  List.flatten [
    List.range' 77 96,
    [174, 175, 176, 177, 178, 180],
    List.range' 182 9,
    [192, 194, 195, 196, 198, 201, 202, 203, 205, 206, 207, 209, 214, 216, 217, 218, 222,
     225, 226, 232, 234, 236, 5061903569086, 4463873301205315977525,
     16401379576243232297165830776000, 2260258198665972318454050794746141404332400,
     30469250666048871368670811209089956286850991494758175,
     473965077294477233879722159124280956235690531767644531491986475,
     7246048346070522744934522005250410412127322218564770901256176000]
  ]

theorem expansion_77 : HasExpansion 77 140 :=
  expansion_of_witness 77 140 common77 witness77 (by decide +kernel)

theorem k_77_le : k 77 ≤ 140 := k_le_of_expansion expansion_77

#print axioms expansion_77
#print axioms k_77_le

def common78 : ℕ :=
  117671955487901874837890815641362681946988303003141220897970719568000

def witness78 : List ℕ :=
  List.flatten [
    List.range' 78 85,
    [164, 165, 166, 168, 170, 171, 172, 174, 175, 176, 177, 178, 180],
    List.range' 182 9,
    [192, 194, 195, 196, 198],
    List.range' 200 8,
    [210, 212, 214, 215, 217, 219, 222, 225, 228, 231, 234, 235, 236, 245, 246, 247,
     3635049436480, 23802794606769580496, 5119617112510959702192190257,
     7164782367142170177002363044760891460, 140800137911679147474767445438963407831925150656,
     103872353743482868154044758916139180486868383533136973000,
     599800981155041796456868851550132181089218355140001635690652800]
  ]

theorem expansion_78 : HasExpansion 78 143 :=
  expansion_of_witness 78 143 common78 witness78 (by decide +kernel)

theorem k_78_le : k 78 ≤ 143 := k_le_of_expansion expansion_78

#print axioms expansion_78
#print axioms k_78_le

def common79 : ℕ :=
  1289494614414635084884678239799219980907919666679843581569982055265585117488000

def witness79 : List ℕ :=
  List.flatten [
    List.range' 79 102,
    List.range' 182 9,
    [192, 194, 195, 196, 198, 200, 201, 202, 203, 205, 207, 208, 209, 210, 212, 214, 215,
     217, 218, 220, 224, 228, 231, 235, 238, 524757932424, 73879934472894998448,
     322220191301086708615103485048, 11583262393608073008281362446039117526000,
     18809451592581024750662189822013632881014755333250,
     199291735750204550343843109886876001151441276840653664368000,
     404578363552791762343708635783739327113223168547310870298908278694816,
     993447314649179572330260585361494592378982794052267782411388332253917656000]
  ]

theorem expansion_79 : HasExpansion 79 144 :=
  expansion_of_witness 79 144 common79 witness79 (by decide +kernel)

theorem k_79_le : k 79 ≤ 144 := k_le_of_expansion expansion_79

#print axioms expansion_79
#print axioms k_79_le

def common80 : ℕ :=
  41640927904370300154508936603455936348626591748630593262827592445686864000

def witness80 : List ℕ :=
  List.flatten [
    List.range' 80 93,
    [174, 175, 176, 177, 178, 180],
    List.range' 182 9,
    [192, 194, 195, 196, 198],
    List.range' 200 8,
    [212, 213, 215, 221, 222, 224, 225, 228, 230, 231, 235, 236, 238, 240, 244, 246, 249,
     254, 113305537563075, 18352314996023391376224, 67878857879186965650757919912256,
     583501784205224495649587421176673717278700,
     2874417174293927893837013566787130746332554214206000,
     41855683249193791326068820311974481977444018984853664681576000,
     1242085843530806865160594678701146498094752923150800693894931914860160]
  ]

theorem expansion_80 : HasExpansion 80 146 :=
  expansion_of_witness 80 146 common80 witness80 (by decide +kernel)

theorem k_80_le : k 80 ≤ 146 := k_le_of_expansion expansion_80

#print axioms expansion_80
#print axioms k_80_le

def common81 : ℕ :=
  7203880527456061926730046032397876988312400372513092634469173493103827472000

def witness81 : List ℕ :=
  List.flatten [
    List.range' 81 98,
    [180],
    List.range' 182 9,
    [192, 194, 195, 196, 198],
    List.range' 200 9,
    [210, 212, 214, 216, 218, 219, 220, 221, 224, 225, 226, 231, 232, 235, 237, 238, 240,
     242, 1045576736640, 82325309748298045312, 60618928874368294158647577120,
     34189521621393610829081595093962803350,
     163044200366146814203358763240539525456073970110,
     884453498901552244179335257178330971726806606930363177600,
     797415569966139763900311685449261435908179923348993791525267204160,
     1343005318317684922954892996345614651064951598156803250273895132942548000]
  ]

theorem expansion_81 : HasExpansion 81 148 :=
  expansion_of_witness 81 148 common81 witness81 (by decide +kernel)

theorem k_81_le : k 81 ≤ 148 := k_le_of_expansion expansion_81

#print axioms expansion_81
#print axioms k_81_le

def common82 : ℕ :=
  41640927904370300154508936603455936348626591748630593262827592445686864000

def witness82 : List ℕ :=
  List.flatten [
    List.range' 82 91,
    [174, 175, 176, 177, 178, 180],
    List.range' 182 9,
    [192, 194, 195, 196, 198],
    List.range' 200 11,
    [212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 224, 225, 231, 232, 235, 236, 237,
     240, 247, 255, 17536761900, 23356956691415776, 13526238922792495724286000,
     87855201963466339436063971610168500, 354974506369470388858216521957007015392789600,
     179426637168691191250483865193803213270769758699090400,
     770821024838118296624033329471617833034372363554474982871344000,
     14289954668623987698870602815187349467613792638514273597401370091176000]
  ]

theorem expansion_82 : HasExpansion 82 150 :=
  expansion_of_witness 82 150 common82 witness82 (by decide +kernel)

theorem k_82_le : k 82 ≤ 150 := k_le_of_expansion expansion_82

#print axioms expansion_82
#print axioms k_82_le

def common83 : ℕ :=
  4341305781868593952174563884416403755062348100827758761759490019096719046458978687552254032000

def witness83 : List ℕ :=
  List.flatten [
    List.range' 83 128,
    List.range' 212 9,
    [222, 224, 235, 237, 238, 3203245548, 45628595559338795, 1886302217259521513269872600,
     9073725857362649390385665767845498674175,
     71187610835183119972858772038473548843672754728460750,
     89594002829761057453309684433172361941521678908057721354244257010,
     61474469110282056219996895410896741558917280231772934410056320764966176294700,
     3460509276690989720575837194878395504175552957628493554356291783919305943318107437659625,
     41693212791054923910439989286111920816925311892703565539106746882081335380158258703983232]
  ]

theorem expansion_83 : HasExpansion 83 151 :=
  expansion_of_witness 83 151 common83 witness83 (by decide +kernel)

theorem k_83_le : k 83 ≤ 151 := k_le_of_expansion expansion_83

#print axioms expansion_83
#print axioms k_83_le

def common84 : ℕ :=
  233398525209048950364126761403658816544333459669051688264166752003070906265328000

def witness84 : List ℕ :=
  List.flatten [
    List.range' 84 107,
    [192, 194, 195, 196, 198],
    List.range' 200 11,
    [212, 213, 214, 215, 216, 218, 219, 221, 222, 224, 225, 226, 228, 230, 234, 242, 246,
     249, 250, 252, 253, 259, 2292961974953, 47563943338411815744,
     509521429631275092307368378000, 446957722036120990667982650162950792000,
     815610860557342460570980675298741326924502608500,
     5787125865078956181297744371669800448235266678796133474120,
     10353524765873690014308974727439342035127450389196553992665953684000,
     199070932653254412693646971316766856565103565873407220558311990647761552000]
  ]

theorem expansion_84 : HasExpansion 84 153 :=
  expansion_of_witness 84 153 common84 witness84 (by decide +kernel)

theorem k_84_le : k 84 ≤ 153 := k_le_of_expansion expansion_84

#print axioms expansion_84
#print axioms k_84_le

def common85 : ℕ :=
  233398525209048950364126761403658816544333459669051688264166752003070906265328000

def witness85 : List ℕ :=
  List.flatten [
    List.range' 85 106,
    [192, 194, 195, 196, 198],
    List.range' 200 11,
    List.range' 212 9,
    [224, 225, 226, 228, 230, 234, 235, 237, 240, 246, 254, 255, 260, 261, 265, 266,
     16759438912832, 370470074326436604960, 280238854811751355536704688000,
     3502835119834180817930853743450451018500,
     4579685878636874219655192243610330534506798471000,
     18971150773338471574509236992829391183737377864184966929875,
     55867074519819723759212011937840674718633014793167657252447112170536,
     4969309427888114255751293676623633464152901117123396530918215636243206146000]
  ]

theorem expansion_85 : HasExpansion 85 155 :=
  expansion_of_witness 85 155 common85 witness85 (by decide +kernel)

theorem k_85_le : k 85 ≤ 155 := k_le_of_expansion expansion_85

#print axioms expansion_85
#print axioms k_85_le

def common86 : ℕ :=
  8603769834781171457272804805623074954273764323780252384481978979089202817658786064000

def witness86 : List ℕ :=
  List.flatten [
    List.range' 86 111,
    [198],
    List.range' 200 11,
    List.range' 212 11,
    [224, 226, 228, 230, 231, 234, 235, 237, 238, 247, 249, 258, 259, 268, 18653928995868,
     656127179195282052544, 1902701526179444744850920824000,
     211082865942045482866132769495658684897675,
     1284253241065979133340727398372865909825411693309700,
     4011395291242304265902715675682138850473664732998725287592720,
     79870134893239711496370085592035336767316957619521013705782512576106560,
     8380619090264693464396323889419501877774268866667496943370843528456978842032000]
  ]

theorem expansion_86 : HasExpansion 86 156 :=
  expansion_of_witness 86 156 common86 witness86 (by decide +kernel)

theorem k_86_le : k 86 ≤ 156 := k_le_of_expansion expansion_86

#print axioms expansion_86
#print axioms k_86_le

def common87 : ℕ :=
  71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000

def witness87 : List ℕ :=
  List.flatten [
    List.range' 87 134,
    [222, 224, 225, 226, 228, 230, 231, 232, 234, 235, 236, 238, 240, 242, 265, 529319484,
     1587332781124728, 3578285708701604185940928, 403943789566611915393341918548805760,
     56448320928691727350484991414606896552229715584,
     949820101239555599754978329393103346133219316069167613836176,
     176017726883828238587212629396563577384316750393079370646438777487184000,
     2168269289546663091630583627441935510469301961918173559895729981403813268200182000,
     40217533478609539918019482817422884814780297676123517417657505438820285833410335275845]
  ]

theorem expansion_87 : HasExpansion 87 158 :=
  expansion_of_witness 87 158 common87 witness87 (by decide +kernel)

theorem k_87_le : k 87 ≤ 158 := k_le_of_expansion expansion_87

#print axioms expansion_87
#print axioms k_87_le

def common88 : ℕ :=
  337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000

def witness88 : List ℕ :=
  List.flatten [
    List.range' 88 123,
    List.range' 212 11,
    [224, 225, 226, 228, 231, 232, 234, 235, 237, 238, 240, 242, 248, 249, 250, 252, 261,
     3235875370, 89382911453026191, 15665157285189974194723200,
     64216627748149747640591232491681601, 202669230508018780379976577069865808351160347,
     1003287588618761292599199631112006447969936321229244000,
     1687283021658749620239602650691716455991655761033682083186297152,
     58247455892589083500047925978668495837177022333433030985834654095521104000,
     656820191486152114579554582142722179898533436123182384944933590219042925000102020480]
  ]

theorem expansion_88 : HasExpansion 88 160 :=
  expansion_of_witness 88 160 common88 witness88 (by decide +kernel)

theorem k_88_le : k 88 ≤ 160 := k_le_of_expansion expansion_88

#print axioms expansion_88
#print axioms k_88_le

def common89 : ℕ :=
  1011880766498778793918397300384524222297183148355471702686541065751702054182032170200976000

def witness89 : List ℕ :=
  List.flatten [
    List.range' 89 122,
    List.range' 212 11,
    [224, 225, 226, 228, 230, 232, 234, 237, 238, 240, 242, 244, 245, 246, 248, 250, 260,
     261, 262, 272, 451778097672, 15029169249664059516, 2817366610325352743702292298050,
     15663388659831900489867603749639453968500,
     127984614534469330984870498796065551319145809759655,
     7749185945356156263572889211591983921469466972678896003739100,
     39042433191173302196127875954692899882142466618516236350674121811228800,
     38582196485740114938162796335451974627953152029135254999839104940744384929716100,
     8607196934901634804079643070770453460975382016210722124856123496524903046041308000]
  ]

theorem expansion_89 : HasExpansion 89 162 :=
  expansion_of_witness 89 162 common89 witness89 (by decide +kernel)

theorem k_89_le : k 89 ≤ 162 := k_le_of_expansion expansion_89

#print axioms expansion_89
#print axioms k_89_le

def common90 : ℕ :=
  243490802772173293787960593800773857149290177782700562171252603357621048031564146004415962608000

def witness90 : List ℕ :=
  List.flatten [
    List.range' 90 109,
    List.range' 200 11,
    List.range' 212 11,
    [224, 225, 226, 228, 230, 231, 232, 234, 235, 237, 238, 240, 242, 245, 247, 248, 249,
     250, 252, 254, 261, 264, 267, 272, 53097376270, 1207261529788134392,
     2762623199268723246939063504, 452280106887823908444002614495282581120,
     3427718796825191477588140533838816368573660237912000,
     1781915176943780115542676602190837140315542714080863257272061040,
     214132465723335419273234393010046148560950218295122549061099400688104120175,
     57529788507352346946780122483011853036976436180326800956247971817046247198787492292705600]
  ]

theorem expansion_90 : HasExpansion 90 163 :=
  expansion_of_witness 90 163 common90 witness90 (by decide +kernel)

theorem k_90_le : k 90 ≤ 163 := k_le_of_expansion expansion_90

#print axioms expansion_90
#print axioms k_90_le

def common91 : ℕ :=
  825005310759494289012189328393554022247008970746695943736019934996445219685790014305761100984208000

def witness91 : List ℕ :=
  List.flatten [
    List.range' 91 141,
    [234, 235, 236, 237, 240, 242, 245, 246, 247, 250, 252, 254, 255, 261, 275, 190484874720,
     19171706649664889782, 5847844716234118992303486997860,
     1335361336546741468962316759722636976506500,
     2679164880778127006547345626680905031727605717972591500,
     6013501212768827260055640538608998199416065443198898172253433592940,
     4210347640950859255944882296496287693318824370876204210125162821941708831688000,
     50733841959526568130540169269536288821815373898474894674025561738974222218791270903374350,
     2759215086152154812749797084928274321896351072731424560990033227412860266507658910721609033392000]
  ]

theorem expansion_91 : HasExpansion 91 165 :=
  expansion_of_witness 91 165 common91 witness91 (by decide +kernel)

theorem k_91_le : k 91 ≤ 165 := k_le_of_expansion expansion_91

#print axioms expansion_91
#print axioms k_91_le

def common92 : ℕ :=
  15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000

def witness92 : List ℕ :=
  List.flatten [
    List.range' 92 135,
    [228, 230, 231, 232, 234, 235, 236, 237, 238, 240, 242, 244, 245, 246, 247, 249, 250,
     252, 254, 260, 278, 279, 286, 193593661007, 25480337856886598976,
     250402758706395921220187254200, 219723735557471833250416952725748504102720,
     327950236831540886148186880993389325618424833249682160,
     1965000439586588464201249385308955263744296197821614395102735442240,
     412808408098831948366808703194990115946237325053948088909388510565698889948800,
     3454953682374538386032911599834045790647085704717433677762525888686784276342967005142410,
     1514666466439747998671576896831234275998897966519374245292034636597787006280688417142792000]
  ]

theorem expansion_92 : HasExpansion 92 167 :=
  expansion_of_witness 92 167 common92 witness92 (by decide +kernel)

theorem k_92_le : k 92 ≤ 167 := k_le_of_expansion expansion_92

#print axioms expansion_92
#print axioms k_92_le

def common93 : ℕ :=
  15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000

def witness93 : List ℕ :=
  List.flatten [
    List.range' 93 134,
    [228, 230, 231, 232, 234, 235, 236, 237, 238, 240, 242, 244, 245, 246, 247, 250, 254,
     261, 262, 264, 265, 266, 272, 273, 278, 288, 3503856144048, 927287988499248165504,
     365702788501040969255857504743000, 1443250797764096072732046226311482543649268832,
     2746834164307420542338382654037114169486261706646331779000,
     1739043491329604070436924653569304137517896249433728538535543872339150,
     111954066553424045837216408549770170390575957523361343133624398704571676192304800,
     209674407273631024812143723577097615916034097304735022752337617215446972623382302420628000]
  ]

theorem expansion_93 : HasExpansion 93 168 :=
  expansion_of_witness 93 168 common93 witness93 (by decide +kernel)

theorem k_93_le : k 93 ≤ 168 := k_le_of_expansion expansion_93

#print axioms expansion_93
#print axioms k_93_le

def common94 : ℕ :=
  3672452595212901169394503268862233244123910039764791966283686374634843988644655423049408896000

def witness94 : List ℕ :=
  List.flatten [
    List.range' 94 117,
    List.range' 212 11,
    [224, 225, 226, 228, 230, 231, 232, 234, 235, 236, 237, 238, 240, 242, 244, 245, 246,
     247, 248, 250, 252, 253, 254, 255, 258, 259, 260, 261, 265, 267, 273, 274, 275, 278,
     32098328129, 199541828119671576, 497951289724737214444560790,
     139004277495002161535048802587576147112,
     1754457088926560367051150023082642726157531708243500,
     75395888864811935193946577041133067464146521157894909361135078400,
     86810439664511922155483139578322913497210297438844741728748442207106679036992,
     277068373741425283522805980785309693524860598563771556557027660925765306425461888000]
  ]

theorem expansion_94 : HasExpansion 94 170 :=
  expansion_of_witness 94 170 common94 witness94 (by decide +kernel)

theorem k_94_le : k 94 ≤ 170 := k_le_of_expansion expansion_94

#print axioms expansion_94
#print axioms k_94_le

def common95 : ℕ :=
  337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000

def witness95 : List ℕ :=
  List.flatten [
    List.range' 95 116,
    List.range' 212 11,
    [224, 225, 226, 228, 230, 231, 232, 234, 235, 236, 237, 238, 240, 242, 244, 245, 246,
     247, 248, 249, 250, 252, 253, 254, 255, 259, 260, 261, 262, 264, 267, 270, 273, 282,
     285, 292, 297, 77964322625, 2751524751703754400, 17820264312388150028692110660,
     5665267101636642193037417603992615767250,
     38511082919672660561096081070910715735478291544036260,
     33801139561348186696378778785184681718470280472568021931739875456,
     9219636248874536982382421835650698261277422198656310808454302378614881987750,
     80675780645498976949915154195714521435238577736570283379001934929597169326710]
  ]

theorem expansion_95 : HasExpansion 95 172 :=
  expansion_of_witness 95 172 common95 witness95 (by decide +kernel)

theorem k_95_le : k 95 ≤ 172 := k_le_of_expansion expansion_95

#print axioms expansion_95
#print axioms k_95_le

def common96 : ℕ :=
  825005310759494289012189328393554022247008970746695943736019934996445219685790014305761100984208000

def witness96 : List ℕ :=
  List.flatten [
    List.range' 96 137,
    [234, 235, 236, 237, 238, 240, 242, 244, 245, 246, 247, 249, 250, 252, 253, 255, 258,
     260, 261, 264, 265, 266, 267, 268, 272, 274, 282, 296, 64130113740, 6437456369618706000,
     31279717098905092756087110192, 38820746614092429522907104515779478716950,
     1142784812317224776198465847462402832841624788026633600,
     2581146241252810407360052891848042793868478309169515063989064390720,
     1037867789481759406092356171857403051697847475316265086148042075284342401742000,
     28690152641278346842622570568969226775886612928700988344066137034590916241832831840359000,
     1212290386436738964278939210704931333738616256204970599187961600466405841770511548432762695]
  ]

theorem expansion_96 : HasExpansion 96 174 :=
  expansion_of_witness 96 174 common96 witness96 (by decide +kernel)

theorem k_96_le : k 96 ≤ 174 := k_le_of_expansion expansion_96

#print axioms expansion_96
#print axioms k_96_le

def common97 : ℕ :=
  825005310759494289012189328393554022247008970746695943736019934996445219685790014305761100984208000

def witness97 : List ℕ :=
  List.flatten [
    List.range' 97 136,
    [234, 235, 236, 237, 238, 240, 242, 244, 245, 246, 247, 248, 249, 250, 252, 253, 255,
     259, 260, 262, 264, 265, 268, 270, 274, 276, 279, 287, 294, 296, 299, 2205820791216,
     1150084628740088286560, 10247778563243095074031555476305280,
     29890733011155061770950148374769734152925293875,
     302081646567428511540488461858226466279634696589516972624943,
     51445376206593777007307611299167691517578503192901137082746940117030149568,
     15838442316226745157978253688640875774709128700255497471100513058702853219806176960225,
     57630419574567272226821992721853023673724412434015946852903574273997078975795997013600]
  ]

theorem expansion_97 : HasExpansion 97 175 :=
  expansion_of_witness 97 175 common97 witness97 (by decide +kernel)

theorem k_97_le : k 97 ≤ 175 := k_le_of_expansion expansion_97

#print axioms expansion_97
#print axioms k_97_le

def common98 : ℕ :=
  133395926455166741373272070014211082802162596071277214799643629532311115007440263483133332517432064682716928000

def witness98 : List ℕ :=
  List.flatten [
    List.range' 98 152,
    [251, 252, 253, 254, 255, 256, 259, 261, 262, 265, 267, 276, 279, 280, 288, 290,
     9628508394505, 21153937308399435488256, 36778089014937447462734828824645200,
     3266684447985696893061702541661124575439647288,
     2942239738611083744963986531010920838867792635106171639872677,
     289035803533547630548725790907738577620957880041391705134736901865146991200,
     121745719424128004566046778791847050465309063983875512469799987556281241938531149588480,
     42216648633468099478178929222287362863505044771896076303877256689756327985375547276225548933504000,
     14329780476438580016464933936428304093045718774441638715183545980482448706353020032563468956647552334592000]
  ]

theorem expansion_98 : HasExpansion 98 177 :=
  expansion_of_witness 98 177 common98 witness98 (by decide +kernel)

theorem k_98_le : k 98 ≤ 177 := k_le_of_expansion expansion_98

#print axioms expansion_98
#print axioms k_98_le

def common99 : ℕ :=
  13593268923555761391235109867598903560932926020624621696656763830286448161863359497089844592000

def witness99 : List ℕ :=
  List.flatten [
    List.range' 99 124,
    [224, 225, 226, 228, 230, 231, 232, 234, 235, 236, 237, 238, 240, 242, 244, 245, 246,
     247, 248, 249, 250, 252, 253, 254, 255, 258, 259, 260, 261, 262, 264, 265, 266, 267,
     268, 270, 272, 273, 274, 275, 276, 280, 282, 285, 287, 290, 305, 3428176127080,
     6060621224518476439824, 2216908348793991245382519902112384,
     1314903059393046640148925008194887709149663360,
     2117114626911190367166887330194249282397689902476595651000,
     549275268751822713411839100330217180380580377503263349971871636604000,
     82883447086203089541691974025485627355341116760987836234574021134744574839133264,
     89250558547255787343882387014996637303594473107966606051440854758573861687478458032000]
  ]

theorem expansion_99 : HasExpansion 99 179 :=
  expansion_of_witness 99 179 common99 witness99 (by decide +kernel)

theorem k_99_le : k 99 ≤ 179 := k_le_of_expansion expansion_99

#print axioms expansion_99
#print axioms k_99_le

def common100 : ℕ :=
  110720390484036139918054506983906941236854744415070729415374858509554378326228638349214253417523294059360000

def witness100 : List ℕ :=
  List.flatten [
    List.range' 100 143,
    [244, 245, 246, 247, 248, 249, 250, 252, 253, 254, 255, 260, 261, 262, 264, 265, 267,
     268, 273, 274, 278, 280, 282, 285, 287, 288, 295, 299, 305, 658557463923840,
     1271397111746513984654400, 189255727771293855416274430813137316,
     2906448431024959038020683685360685838518196393406400,
     345858675268603250239474557993727015596059849748765160244526816000,
     18825672547411087651431723705404268141835412102050439504644208875003010080387800,
     3891087765468536865687044181734505555342041307985183124151432521030664201864943171962720000,
     3159879538399596480428860936032464948760674287138628091441768575680648745604083540065722480000]
  ]

theorem expansion_100 : HasExpansion 100 180 :=
  expansion_of_witness 100 180 common100 witness100 (by decide +kernel)

theorem k_100_le : k 100 ≤ 180 := k_le_of_expansion expansion_100

#print axioms expansion_100
#print axioms k_100_le

def common125 : ℕ :=
  111253297207738243105664634960363434430358539381493198998051301981132308795231625715821319540509864893323112457660982225915286528000

def witness125 : List ℕ :=
  List.flatten [
    List.range' 125 168,
    List.range' 294 13,
    [308, 309, 310, 312, 314, 315, 316],
    List.range' 318 11,
    [330, 333, 334, 335, 338, 340, 341, 345, 348, 351, 352, 362, 363, 364, 365, 371,
     17278919093150, 239195205913850404251939, 46233941158400607545965640126107200,
     27022187258321486111429781168512330553421056000,
     11687074586981561891768469920921453213178520945558729115997300,
     1534421534026456105364397165811266837790755184276971362370698293380198211584,
     3673149397195555157160224628724943480860914961871590907687731777897714945049283241987448832,
     307160277742315001066452653548562892753169124008926238985817137190010524046843653669577361343078589030400,
     93733836700300785273836844012625411006369091199234242602290371108757026085341481141456670539562430621388077431054336,
     201944503009451217564113222253208395678467948546841261149427353338125187895979602123472489322555416169888036251379008000]
  ]

theorem expansion_125 : HasExpansion 125 225 :=
  expansion_of_witness 125 225 common125 witness125 (by decide +kernel)

theorem k_125_le : k 125 ≤ 225 := k_le_of_expansion expansion_125

#print axioms expansion_125
#print axioms k_125_le

def common150 : ℕ :=
  22804995066019886769434127378042479195400559938850160714408485405936745314282868721121722157127803779994530074473444701770602566828919255557510063354624000

def witness150 : List ℕ :=
  List.flatten [
    List.range' 150 209,
    [360, 362, 363, 364, 365, 366, 368, 369, 370, 371, 372, 374, 375, 376, 377, 378, 380,
     381, 382, 384, 385, 386, 387, 388, 390, 391, 392, 393, 394, 396, 398, 400, 402, 403,
     404, 406, 407, 408, 410, 411, 412, 415, 417, 418, 424, 426, 432, 434, 438,
     38835393955010, 77964704019520603720960, 9884796527103514400631306199439520,
     37746207101167302138913826780924228684915601600,
     261094793965732505153370236907361776727240344769920204808960,
     1174707396660803459627842641473525981936870403774286594612005049228541400,
     19117192617322282501321977337652935658568010753678818330439856393476178308612014624000,
     245302921785016786624150289347209529517597119454632756252768873123305266785828310335642895281225125,
     87714227803749264365102569265812251942625590275144421394175477152694210313406935536845619985512287957728182224896,
     2007771650575846699769402075673598820299136607146773757855617028445596317558962523170082173219554820170924388398697201351717720,
     2778115913657899752846987642765241450134674485292300709757194891776149280252628288099652662197257734325764598847226942325057938047517173760,
     common150 / 46662]
  ]

theorem expansion_150 : HasExpansion 150 270 :=
  expansion_of_witness 150 270 common150 witness150 (by decide +kernel)

theorem k_150_le : k 150 ≤ 270 := k_le_of_expansion expansion_150

#print axioms expansion_150
#print axioms k_150_le

def common175 : ℕ :=
  386367800109585114105216957412648461121040952095821888263003159492344288670085844954632516382768337642014287077098356759459958328289841831157599121592538469635655456000

def witness175 : List ℕ :=
  List.flatten [
    List.range' 175 214,
    [390, 391, 392, 393, 394, 395, 396, 398, 399, 400, 402, 403, 404, 405, 406, 407, 408],
    List.range' 410 9,
    [420],
    List.range' 422 9,
    [432, 434, 435, 436, 437, 438, 440, 441, 442, 444, 445, 446, 447, 448, 450, 451, 452,
     453, 454, 455, 456, 458, 459, 460, 462, 464, 465, 466, 468, 469, 470, 471, 472, 474,
     475, 476, 478, 480, 483, 484, 486, 488, 489, 492, 494, 495, 497, 498, 500, 505, 515,
     518, 28215078318570, 418393334945272819666842, 775913170017455731345841938572237000,
     175325291363700934127104371822549329282074506708,
     4757713647293879752535201428227701977161065837376248105899664,
     29861107837770830765705801494837878062155801039192660926928651819935019440,
     353743484631027487699842178170479865807434291551362627363167236386625125911541005250075,
     4865021190619458351496849695083423591965859491327118577206570737943815204015268055501796711536534424,
     4329904114712081509143752137526779842836701831365186651163994569348622646050102596609119362695781437178679006624,
     20121691824796826764415295617884681976680526327892571318780996967052810875786163455952679246265922381026281287025887285897870,
     76614937574989631626981204971027317750635342313348774243794610627292178466992151789502640119311606377391527279577506276874728355422579656,
     common175 / 555178002844777920, common175 / 402225]
  ]

theorem expansion_175 : HasExpansion 175 315 :=
  expansion_of_witness 175 315 common175 witness175 (by decide +kernel)

theorem k_175_le : k 175 ≤ 315 := k_le_of_expansion expansion_175

#print axioms expansion_175
#print axioms k_175_le

def common200 : ℕ :=
  28130962167138669556378954130503332820783034321060192179628314008753928782811989138963441100138290764543884151024879885312569944927127038910008548884062380303229738571432122883626444445013434272000

def witness200 : List ℕ :=
  List.flatten [
    List.range' 200 257,
    [458, 459, 460, 462, 464, 465, 466],
    List.range' 468 11,
    [480, 481, 482, 483, 484, 485, 486, 488, 489, 490, 492, 493, 494, 495, 496, 497, 498,
     500, 501, 502, 504, 505, 506, 507, 508, 510, 511],
    List.range' 513 8,
    [522, 524, 525, 526, 527, 528],
    List.range' 530 10,
    [544, 549, 551, 552, 554, 556, 558, 561, 564, 566, 567, 568, 570, 573, 575, 578, 581,
     584, 585, 1854628594372286, 217112738483315739185307900,
     1885946424201113393748518684364776673600,
     6691911736473497060100404031984744291596638347237381,
     591283546012296405999652870614657931851892608999863556072623611920,
     1172085511920976477501647280380498189353909433161896609482954528501617495903360,
     7905141778600784645308214356832122784497261900667176349541077307088701532961287328920909440,
     230072852232075273438027525327820019570022744051585506879365773807395052603197454588490674897561480032000,
     1330539320125913252814803712649590581352958553899717818103441032746431092125372642072467986514209284894595372686619520,
     3405341745096436770210716467180179340501530950754644420981827051089262921323336344308213785973032393155231849390118696923541499200,
     14195224081657371740730798919613245147110701471131884598120598450880492451171269468954518321192838462502963502358627312149960685940457079273000,
     58808345049068632206063943085089406170238594121075206664662295853559373266900025092355356434057615005032790657209273328259428666506895897315884432529063150,
     common200 / 3328465766912156181414383280, common200 / 2846739251100576,
     common200 / 87400]
  ]

theorem expansion_200 : HasExpansion 200 360 :=
  expansion_of_witness 200 360 common200 witness200 (by decide +kernel)

theorem k_200_le : k 200 ≤ 360 := k_le_of_expansion expansion_200

#print axioms expansion_200
#print axioms k_200_le

def common225 : ℕ :=
  81750658256608696748304402523835829500045898260025579257593814352476946543960242652800107665941054344727242001842828776176273087705827935674972177447166595948142867704328436728207731123700507929964588863140961129267034275588608000

def witness225 : List ℕ :=
  List.flatten [
    List.range' 225 304,
    List.range' 530 11,
    [542, 543, 544, 545, 546],
    List.range' 548 9,
    [558, 559, 560, 561, 562, 564, 565, 566, 567, 568, 570, 572, 573, 574, 575, 576],
    List.range' 578 9,
    [588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 600, 602, 603, 604, 606, 608, 610,
     611, 612, 614, 615, 616, 620, 621, 622, 624, 627, 628, 629, 632, 633, 635, 646,
     1985851188160, 2943470465577146824704, 79369865418086163982918531584000,
     12773953726300504200933510318261073743849504,
     553978775009890163099150910917312052902331953742442652160,
     16764178508138359290103100763540272847841500953163577971028462335897600,
     5999682257889030033273867825341272267573209521002244909860252927276242140786375731200,
     90780265210461423678920736610222195314318703049862335341345816641242215600767242751165385318730850,
     38110253286262369308815922822630041423409473568978794950398877206674635857265659660657539120673585622420350262092,
     2799060794169679322771569350516511358459285087590469962418577895289809550603021558644351923053207532062715577252006349371966500,
     115555900678261089142519944404262970658598406978655022318885229942791535400683893015732272507790937370338040529314202781539547126468535078400,
     49590269787531374003085952448582089818803620293640866543559413678915980797406129921939879781383815655962576506201723815479464942606325011510447959368448000,
     1476902256128618518137253222992921823127862794427948969367023704560436752029698568951825381594289243922739683818384305818521687073058264882392285873087849911944661008160,
     common225 / 546047816808266403539971886978546120330188379520,
     common225 / 18910806221037047822058756989558772, common225 / 15167880103586596132032,
     common225 / 42623861280, common225 / 1017450]
  ]

theorem expansion_225 : HasExpansion 225 405 :=
  expansion_of_witness 225 405 common225 witness225 (by decide +kernel)

theorem k_225_le : k 225 ≤ 405 := k_le_of_expansion expansion_225

#print axioms expansion_225
#print axioms k_225_le

def common250 : ℕ :=
  99284063156599796679288136760255942793635122982121108721424009724704651618732319349782802643624540430885583143696879835968055811724091457961958096324472613894030191994622280104257615136960194143879520143827126108228982184858673828643947279872000

def witness250 : List ℕ :=
  List.flatten [
    List.range' 250 321,
    [572, 573, 574, 575, 576],
    List.range' 578 9,
    [588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 600, 602, 603, 604, 605, 606, 608,
     609, 610, 611, 612, 614, 615, 616, 618, 620, 621, 622, 623, 624, 626, 627, 628, 629,
     630],
    List.range' 632 9,
    [642, 644, 645, 646, 648, 649, 650, 651, 652, 654, 655, 656, 657, 658, 660],
    List.range' 662 11,
    [674, 675, 676, 678, 679, 680, 681, 682, 684, 685, 686, 687, 688, 689, 693, 694, 696,
     697, 699, 700, 705, 706, 708, 713, 716, 720, 5087232016958, 17523454781938472683888,
     2169218100391965745966815559189875, 1572408001942912100075518352821245822448909200,
     15837647907240963034528684564042665552187101398248592875800,
     600466931939900047864914569179709774599157503111089298357834775074099200,
     33590690968375528699584879568008212179677308975228731729542263324483441926023603331200,
     491821264209693697028247348112796122534809125724252285142477775406003198311246682958182405002833920,
     9120690867845804773442800851746596190560427351153683130559139507169680358626804040046863410620352617698990855205,
     48647272307693687933886546435464157929742931137962025607686050566253102223119597927046999691311988584005040537619915391513120,
     2599535173105692318439097743536689622540712345800478729878468060161329554252438805377526937262989860355020706139449447132116394961781043200,
     40355588285227527823633227465053553005343279846465166165052213480669485112158987864655514156108583777100665772564226483682604490652192515787121755072464,
     16011317053273208380072895568549045342703496776277983081125468097530576856430121576949690925992547619804750922541545684139027301245722339892667297635406495193131596800,
     349119909337216062295116189728903179552862086224720037317568105872142704531930605578688838963517954171644682056745084506687894100860226850572371030954362477608120816917450642899200,
     common250 / 2001202033749022072833554521696581724127469913494000,
     common250 / 229341315284692363449744068129384596320,
     common250 / 4032621012113534551103250, common250 / 60538991955750, common250 / 4367]
  ]

theorem expansion_250 : HasExpansion 250 450 :=
  expansion_of_witness 250 450 common250 witness250 (by decide +kernel)

theorem k_250_le : k 250 ≤ 450 := k_le_of_expansion expansion_250

#print axioms expansion_250
#print axioms k_250_le

def common275 : ℕ :=
  2912597923510495694211687782309327515653468914532248802976853176877907551174231598538274240836624081124712131748666760743172422016391657454117817117903364722629647152392566217481054812800881902182629043842032344716746288068089436572822508311888745600681739964354535293440000

def witness275 : List ℕ :=
  List.flatten [
    List.range' 275 356,
    List.range' 632 9,
    [642, 644, 645, 646, 648, 649, 650, 651, 652, 654, 655, 656, 657, 658, 660],
    List.range' 662 11,
    [674, 675, 676, 678, 679, 680, 681, 682, 684, 685, 686, 687, 688, 689, 690],
    List.range' 692 9,
    [702, 703, 704, 705, 706, 707, 708],
    List.range' 710 9,
    [720, 721, 722, 723, 724, 725, 726, 728, 730, 731, 732, 734, 735, 736, 737, 738, 740,
     741, 742, 744, 745, 746, 747, 748, 749, 750, 754, 756, 758, 762, 763, 766, 767, 775,
     778, 780, 781, 783, 788, 791, 792, 793, 794, 5325795682305740,
     1171036601361219180230592768, 364218795808822220757065623128740307010,
     19059921204269722095843711990093547428770726436532224,
     8474689103700811672001998195295491425622434465982086348566199389000,
     78481253430351546284955344588934562466106444871250918018532495397466552371516698,
     1510926879377191619749590885433986182178831990634917984987027087931783934638467522931627189128,
     16896266909380929861005790244205921735515779660452238225133778862946347026955062605610828639020408234536960,
     2418578611653797392350250330240085117631714429676267353256864699058645599278994397622937907111861259350216190718934476800,
     2179763017947525465878159917126999294356803361427656142732937074717443266598345058478686374579029306216058075990479199202931359985096320,
     413296724161070379906282916821567036250779990587727013444407260312810790493896011158738799077997261499885925020306877954837726038550123168053402656640,
     12202442948990522118190069013003078567163779961525536625292312521751181162556421764434119062630149212993832666948030184025244767074840059824174650075066023833486875,
     862050251787521255611901903421369600187385044007226872391750557535556090647529830022454782794786083601310666686912129172899768659083033830066056927797280041161372737580444105600,
     16328587959551090871939433833969591836028301706254380531431730616522647242285391569595789827640205930793773151293168174403946752801072515202287592492600586983813647766323887826063684947584000,
     common275 / 793420784109673324870858501611410172136750656294935728841835576404640,
     common275 / 38075531172182149949848196712815051007282131662013697500,
     common275 / 397452151618610199738453983045202410790000,
     common275 / 8301042087956196959112691200, common275 / 345856154299104, common275 / 3416]
  ]

theorem expansion_275 : HasExpansion 275 494 :=
  expansion_of_witness 275 494 common275 witness275 (by decide +kernel)

theorem k_275_le : k 275 ≤ 494 := k_le_of_expansion expansion_275

#print axioms expansion_275
#print axioms k_275_le

def common300 : ℕ :=
  31758279789208682824273370522248377642748765299258821345692596465520033108518868168324246001013096128443232766597467701574427994220022237589577932695290926309672528302784706240137520461256246484217084043808191796688062670430465169249173397168041669187770966082422433058059991951311437716966698240000

def witness300 : List ℕ :=
  List.flatten [
    List.range' 300 383,
    [684, 685, 686, 687, 688, 689, 690],
    List.range' 692 9,
    [702, 703, 704, 705, 706, 707, 708],
    List.range' 710 9,
    [720, 721, 722, 723, 724, 725, 726, 728, 730, 731, 732, 734, 735, 736, 737, 738, 740,
     741, 742, 744, 745, 746, 747, 748, 749, 750, 752, 753, 754, 755, 756, 758, 759, 760,
     762, 763, 764, 765, 766, 767, 768, 770, 771, 772],
    List.range' 774 13,
    List.range' 788 9,
    List.range' 798 11,
    [810, 812, 813, 814, 815, 817, 820, 822, 824, 833, 834, 835, 836, 837, 838, 840, 842,
     844, 845, 846, 848, 849, 855, 866, 867, 838146335503014, 103646229488978695068268840,
     2546548486612710331294529139856263089256,
     321786418798258805141699546714382241770305285635735875,
     527187637369075230902986358202341019877012107829070658295119423384384,
     1777730262504874982578323616039480372419851904404754165676389871496910126472417401192,
     82690847984937201090436435927922254223903399732506276634420897665843885816416769449393459442185648,
     20637790943005340342367966582969144148774964938831200585557550957831796886140067974006345816189450994278256935020,
     3977692393613877765859995968553751804025890342544959539982702592176504937692026842413018295244074901140517671468452974190233600,
     3291690819410546162452498880920411945335066631363773157326827383982664473986256671875407437121320488287090746489376633664731527532859440256000,
     190366152736152831676501186113614059247240864226532061879713790040225942322253563978754756730442148074264788258178484138926017002248001650451782967664019600,
     32878615438269112800584815169143401336731657338817399456304946392111534816765738441249369676164958051729484694494944171559152997708434926118226589951065686829686404862980,
     6675253195384638637893705137408986195343564795587833694761840388016799797067871450512335319378736672331271610476105623622493988428753259095763237654614523838212181076746699420866624000,
     545632279773796468243814857955871284375576582631021335884802357489577850435245909805839219605307479203983830172029980772763930521907310846839236885573395938632037755939177508443826741265250522592000,
     87549319695668065716053265540001683181278350510606795198261936564323255705002692983591945774499979180413284400856148824910431602679515784952605411524032142248089699310391096382507893166511757565277733058909032176,
     common300 / 8557404494987675691388250083669362215720520303075693742688536052959822320,
     common300 / 67239702178502677912756635327323784592323398423260272660960,
     common300 / 250196067791079522460497032321413737695934000,
     common300 / 142789930774427742926721049680, common300 / 376782057247106511,
     common300 / 70439750]
  ]

theorem expansion_300 : HasExpansion 300 538 :=
  expansion_of_witness 300 538 common300 witness300 (by decide +kernel)

theorem k_300_le : k 300 ≤ 538 := k_le_of_expansion expansion_300

#print axioms expansion_300
#print axioms k_300_le

def common1000 : ℕ :=
  116570081825174366668867347428300266174507647430453039086800753102092898663455943900816582933881777266870596685378419074590125694665536946619245410004155590966218670038347935159819185438476020378293559930064148202418968409670556627451539382558164935087166961942835304883289807403147174234607007304065752757798897715473223841691701394796217448559400933828139141013454123263604813627683729896698100753168599824357795882110655865080384499478511909525497953579926931292147833627106822096344832751010773417770917728184916404323465981109941942619236372730552169647670013547399898778971701328033600296966297660577442122312938365517536314055637684402641703012381592283173167714381314946776928047594510819023063062964133881191037438668248923263204213901874153157192881791558397130202257564292972073917381817992940559803379330455724017155286037788317509257835627397287289638135049923183017645649698273096781736865252547171947596560263421459979339569554346528703935631795049019574281503534048125309712252474793755709120071492041743968608072684033226874956465073419110949322752000000000

def witness1000 : List ℕ :=
  List.flatten [
    List.range' 1000 1381,
    [2382, 2384, 2385, 2386, 2387, 2388, 2390, 2391, 2392, 2394, 2395, 2396, 2397, 2398,
     2400],
    List.range' 2402 9,
    [2412, 2413, 2414, 2415, 2416, 2418, 2419, 2420, 2421, 2422],
    List.range' 2424 13,
    [2438, 2439, 2440, 2442, 2443, 2444, 2445, 2446],
    List.range' 2448 11,
    [2460, 2461, 2462, 2463, 2464, 2465, 2466, 2468, 2469, 2470, 2471, 2472, 2474, 2475,
     2476],
    List.range' 2478 25,
    List.range' 2504 17,
    List.range' 2522 9,
    [2532, 2533, 2534, 2535, 2536, 2537, 2538, 2540, 2541, 2542, 2544, 2545, 2546, 2547,
     2548, 2550, 2552, 2553, 2554, 2555, 2556],
    List.range' 2558 21,
    List.range' 2580 11,
    [2592],
    List.range' 2594 15,
    [2610, 2611, 2612, 2613, 2614, 2615, 2616, 2618, 2619, 2620],
    List.range' 2622 11,
    List.range' 2634 13,
    List.range' 2648 9,
    [2658, 2660, 2661, 2662, 2664, 2665, 2666, 2667, 2668, 2669, 2670, 2672, 2673, 2674,
     2675, 2676, 2678, 2679, 2680, 2681, 2682, 2684, 2685, 2686, 2688, 2690, 2691, 2692,
     2694, 2695, 2696, 2697, 2698, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2708, 2709,
     2710, 2712, 2714, 2715, 2716, 2717, 2718],
    List.range' 2720 9,
    [2730],
    List.range' 2732 9,
    [2742, 2743, 2744, 2745, 2746, 2747, 2748, 2750, 2751, 2752, 2756, 2763, 2766, 2769,
     2770, 2773, 2775, 2779, 2780, 2781, 2782, 2783, 2785, 2786, 2788, 2793, 2794, 2795,
     6708298261173386, 100498552663675254492674907000,
     1287775813880772023165063919555419360052000,
     273619585694055014985840209564457139794332918663245929000,
     13444449918499393711702682476681755581574681968200377894578232825360137856,
     31677156572192809788343636183175645414290846873968513455577134981648993177473783314588750,
     135550462666955783961677750813355866527945168297989692228188289946269139506267086690875510393925282037760,
     78182487207635404800005079205714183323145964999635951513665548886310722390422284351471290491814454074835402720542720000000,
     3534433922712459277571026745389113165153641393327474109580890086415848398183980670779007065836557780649246397764677370141735728161231360000,
     2820240381766241959339056494730683466419939592448267355199356235075214952634863797790940048674659466866423692431235225788387955903794041410890154418059239424,
     5745288264877439049252331231168046525546210784811980757298194115477086521827644667444491504014713898708327741243422314893651240132200104881375717157319521485573088330776576000,
     10737998910367193369221144798221432054362823871850724505078093482412311954888768984947921777388752880287513079285935476411419609265091966679675486034047658427494037358584158566390572127643500000,
     8072228602716902486258001677715057803872252151000617189874243905809123703499016899128036645449663973101838364367127094256740901851337370710523612954139840472538206289171420424505106383215000709754474173235200000,
     25460271422136721409847856980206393570637023203025773258350863963887139108306096824192279751756338163273306132096604137319525972890641099034426810597136956260870040923891328158579795773071905379823591674226526398218506342989235200,
     26516974860189189045395836344519311622604155559042401665917849362715487566056519260832231075705894241645529259140680807366798083064519631412159002911134008882589243690643798475453959837352351390196228406920912621115407457173603916497433751715840000,
     2611803603887134602015468389711973516228243187034625565303061438439691199663647828831771521154492565230831079904100600332737273208363546485950410813895969307929443970923890319580400663467632597365007519724431779402234303781419414986052726256530942271306840764874609375,
     147858608545221694174554040200683965252497784095646253416733441553941241941842656332286099496790180706370223811294600944492901339758807498206561804696086346530999040603268842709844896868625108861681258886728983640572755643794428950316648948822002164528362131550737467113915309885255680000,
     19307642788968709595662893371464007896641473823418772449441702783254357603796412710901033678979909463520285621984843131826450245360103446507177383108006832043483524332710059299197367555567786061184848047738009054357097138283904056534619883464914203831862369427990780717572727750696020486344925865528000000000,
     12042843925830412782189186756427286227282719244862345975510194389532329674551079392078950225947968523091171826553762771217555567882104268309416228725360605392615284026952843731958843529335316718134916497881793786952755136979924867846392989330713566179643026551949845966505468126968233999003745489566215867938855941475217160000000,
     3366825136379731918948829371751424323279719659739902047463126101388127210551558453287016511643783866565909055154916200005038722319123730320361002576451672914162310695556154732617425044986651355864758640260644821495138479290883670360968871773872433001752850946908668004527292501442300216976424973138844866931119208266905490192997447630786172800000000,
     1570895945712511750049743998876774223554170761325536790517661904690961882912785951417871322413818870268054705538846793735134514277346225338086679268310557524536711318988850833990274461716484979030937781190854603832573549274845793316114633300476500638229817322236310991369683278113521781901808498698299683077388484463246222465453864830857777294600046543588700863856640000,
     365067833284652558528226260073640871200050990392018558975129895875152225726927713005966323925092438418223514493003174556633150986756279149239292718986509412845716905226520128358245540732252576863072464072160432112934528844880101490908980370076336809100187521602730690270937784397600223677779105860129635873251988506860668780430646457533884595106650536206216930562595487274132937113600000000,
     276712429127530155801250917716337081946136230175270013353374514680692587195183396979080669776199471902637773847793368497193877239924866033706838079900561861187918842842716855696777866927102691647533171860669221089865409027496529970459083672737749784151471160319075328559312760025113948158228396572658911670507109935800213293569778396669062000516154798699788838747201548998322644136180586144681429935578939392000,
     223941192351789908543636980975297210487024524634374635991117985977337912611563942811805255025595316007249432382397415884429195597850681771614081955123902384164446851711623888250788051640525292368388194614307915767088462439425944502159802988396801331006566128478819863031606705463469712661180449089260101478689105610966461371164766452696354506542317865783023162449298861324206864006072006930722407462802268807634636855140155811430400,
     426966227906005784861458429869600965633164294323970507821254241868261316283047124413607229780694795143390793370199847723598181815085441213870786905806172735208875530165109603593264124614438241182840212231063259884322502193080938647702527286514130830550197260915596832014990427900857984533622764752741727550796196198327828641063159756645246680715871581041215724781015897091013295897017675246101996835294273368832094339162615955889000702913960280064000000,
     4128011643781304395406116932483528019288495385428223780138488728496189995723255530937392483363275300468251143960141479173323200580361479946666017608142787568888722293099944322029751384435873500436233767687821212484689458793022665203552492101829888151681141720456957872207272639197554358732015410740609391865637741290683265464617484381298557473609724160992795863052988124980168152634695055816256084325288614956587294028622694132673002888757799859571658702169737086894080000000,
     36383531534270733339542148885904254179817593056478493641683823582057517656778300077243819727125947109417125894780047813976122373691230454731812158751375568990202396760661787951111887071466415503137192973309092654483508590237049034917518250862679771454516151034067412829776127517119413082573301964355336596571837905217294139992943586952992907479264088756658620057732213975459897337204826650408392949517126990143491567089139662701918578682211362236985809007463296937000430085554021600851499417600000,
     111647797199986339454590804977476201617378973964907003800776601543730431314212024693853370903513873314985222061590026907366081492952872386457575166233254259033557970045384123116741834691926833364785456945871528104210269274935469508992608481505558386620907120293486058223964964870002266422444190579712197947988161436234872647794422898214450576597884280193044086761117963646033582781541272032928983638994699667251190453815967595202642571032261357862807628409771502729583478063972168433167654142939740954545251942400000000,
     936532361413947200245968957312469392413792691180589091176006116118369969265458909013496648958589082694123205365200479623817542019619475994664900076167733721709171588179615441728869841844480121152500754156558751664388044035570197182844155740029135490842792447625753687999893718056936191856872185762839605178058081098010166330597191021179659610115626511599447347730764867845745816495130007386390341253779719006748645137768590525513840112094581502080285383800265970754244655055487723616063462027258904318012580675568050530720303546368000000000,
     18461970893428009583983874493700706118765910319639471267002215120620566818790325275782917974953857213423898930172720752794378459100968870049388342187848269798676845348361298570428038914619837471950387258137683186736783951983895695722785699186238581078280377689108006545735537114156364124679506040587225486500332650412655646010415735737496753052331755267897097297091134687046893143086581116565933888036316809373343867665360480465526062799688838292978822218104965448644174205657692801820943949870751423432128854130673816200329000746701100619378000276565936947855360,
     281796742303413597983162041298501088583368473895440563498991541899345934487789817380584428006147258653896915816621542720566327910633262270452855466233812008111893770693365902456061404817836452924403289669624375111608205021005563401016957221458256596570589502566213082721543308936924108497896362550795351124396043928213812931580438362294140869072949255318834227415369820922469698169825493626747028486054882389477133298791639833708640764639306703659193854559705572195959237472876665978534924278530488006651703037334604382287376188281265838236345399627998045045319086383668755976500019200,
     common1000 / 115484479040904686857859400401330058722392206747578563622370458726918052260067276416264211961970951633632895502424187513341217947059621642296077645802070312007447933041084616825056639190630059419819890906142799268997106714155523182750909262971573010465352728540068493164174899572556379785726430068490906569647599362266299881408294765610991037049196904262762341169767638340048713705721604579422565080918720022043253368913318757807505815685129657633924834225920409600000,
     common1000 / 33250846789666163164827167107270329478266038587185739876935337500900913024303062041111412958117942030743907645702321009895899584832130461254503481068246825764534905032965602372126958579481142154428184169480465642492374920347175695545106420581557867174652193270861034159084860917124151577809834401980087385766675340514962746406802551885456546219683849292804348243447284152400425592822362309394630509693613215162332789776803879134169439141888000000,
     common1000 / 25189169165740157358421093065845676297642184522684404222685449074944096035439742840954412014158579638319124643989523810454495393487956415086876073886785649922916614555606828569114147887512919868517991139845444573071484078977394844964059803482726228757873786709498410858528413480493175820379830757211821310908702938243462078717755382240574774750289234106972435381453975340203873388290821595160763026600655709169673830400000000,
     common1000 / 15231966415548320840383636816906493043970474646546661159732807526983857220176384431439553645931584348424093134161807292331194286978717056467345988029426257540547368930096837753894634141436032569471454895428689228014904929211054302948248080967468213231933847757757672744824590130109801294646532078624210458525202965526814711860971953547581501510354235229613423706412886060229318228830571322823292676472832,
     common1000 / 15327535271823185495616607435426905329763020854752594823796025901147851705160338153761790668967289531331918143581906647574088100427976453606856018660675106784816778861966848645270882314706535987496427323893861293765190757136988987986298260023507094898616863840949312140154051518556772065958705404169224346798177320561635043073995236059814237427391567984421329160717899918364366250000,
     common1000 / 28393364320409549160909026996328051728669393251380289618662266823273726379793970964726840263151849365304209156220180626208941395826265619813643544178340335476203340493752643275552567723635897533311595373358167816587818997012993978601583519112460266907867217110769921436147817853609033711894634958464852378115358131334611943180650003834724094261977758774067200000,
     common1000 / 53490336414403091561845303875607130024982275546526507459702722991111155310891271417894169140446275001030972729185905867405956066659637103012622972915345092115493296576882238033080445460394769883455508133247581089152399962439920727986765080244791122015542139253500412560358666742481988080306344569331981556749775327826897685999727089590800000,
     common1000 / 1239484137367364816223733165179341366388289461470057228541271626395396985322114953881908357086466652119224903287833667722554302979848148787325435583982305391713494081954022527969782639364222574458194226229737376583761153757185762598545316040735835771518732323895854118124785579741359117366302934681837856423580794880000000,
     common1000 / 60965998475180079523207086693194627363435849113835401404537620752154116061555031740769403672850837518790723413698024575751145672055016161326379598346014046530648876975014618229851546719303879042810626162320352261674485399353522790588162520447012378506249892893457491101103864954834067730422555977500000,
     common1000 / 1848287337296623204744127385609257843526937961066408468624519892301894728974144789971721715457598836830768564237079802143036716858148998592271451739728672552744401076878645582660423945841791590873946250978974977531540703564810890868180271708037218501239368899544503767878305054720000,
     common1000 / 42971007734018438240689455590026717608192206561896655661966798194674180642562132908099093899241077146126629700643519325897788594509804018718023165671300211348849303772215432024140895142054135136887441682728659726098407129682549492227763065065821519264307601571875,
     common1000 / 10847549981133029186089901504229112636978610223284908053867319768905430502758403470346020044352320016786345243861651069364955345446193415658228907735911970159375342348641541207936048897146296266707987400483378604204915005917499904032388631976000,
     common1000 / 1235406090786600528232633831802720138344091090842278185136161658017249070403555120865599030233054452359197459864211829388304386378393660009106428781514456482666027481721932065194175048207018652606031021060464944628526300000000,
     common1000 / 744170687347345383016576362975912992968734641347959389188281384023978501475272547338623522635118440171401696912009187136926947294231916447616877004338906787992799883990267233418495596016476547770493516800000,
     common1000 / 669787063143458442727541129761768366272067559726669442842636496423954932673353816077894241356091104094845119318859429823545969602560417784004443434360888804453737161387359469676948518885600,
     common1000 / 2353136406201889220306992884189822213179704594834826525625008982796803638775383373940740058046463310876181402775573100414967208139784690563830347271076419456510984192000000,
     common1000 / 1588787583340249748386661886922098278091143719432093499617435383731322905502805647131821144232805178076576568742618925422947340603352225873144159523569664,
     common1000 / 3847856384136142792687923096160945867585195376634255078894087672233878905364393706712249771083009289386642790313472051622208497254400000,
     common1000 / 8675309418141490818986035172728645281660357310941978551272277332368788352824844707465497968521235626283644723581440000,
     common1000 / 1822572669600954812562204436821080100523177551110964611180067940655393865046033698209835913042944000,
     common1000 / 8354204496913522922364240860311426024806750008983407840252251113848358941696000000,
     common1000 / 531533802689293629800011402042977193699852294980682059334866496000,
     common1000 / 142133171150087941247021250755923044219512005125000,
     common1000 / 203754411451412949514515316251592111,
     common1000 / 451083311487526975167860950]
  ]

theorem expansion_1000 : HasExpansion 1000 1777 :=
  expansion_of_witness 1000 1777 common1000 witness1000 (by decide +kernel)

theorem k_1000_le : k 1000 ≤ 1777 := k_le_of_expansion expansion_1000

#print axioms expansion_1000
#print axioms k_1000_le

theorem h_100 : h 100 = 171 :=
  crossing 100 171 1000000000 (by decide +kernel)

theorem window_100 : 171 ≤ k 100 ∧ k 100 ≤ 180 :=
  ⟨h_100.symm.le.trans (h_le_k (by decide) expansion_100), k_100_le⟩

#print axioms h_100
#print axioms window_100

theorem h_300 : h 300 = 515 :=
  crossing 300 515 1000000000 (by decide +kernel)

theorem window_300 : 515 ≤ k 300 ∧ k 300 ≤ 538 :=
  ⟨h_300.symm.le.trans (h_le_k (by decide) expansion_300), k_300_le⟩

#print axioms h_300
#print axioms window_300

theorem h_1000 : h 1000 = 1718 :=
  crossing 1000 1718 1000000000 (by decide +kernel)

theorem window_1000 : 1718 ≤ k 1000 ∧ k 1000 ≤ 1777 :=
  ⟨h_1000.symm.le.trans (h_le_k (by decide) expansion_1000), k_1000_le⟩

#print axioms h_1000
#print axioms window_1000

set_option maxHeartbeats 800000 in
theorem span_32_100 (N : ℕ) (hlo : 32 ≤ N) (hhi : N ≤ 100) :
    k N ≤ h N + 9 ∧ k N ≤ 2*N - 5 := by
  interval_cases N
  · exact row 55 k_32_le (by decide +kernel) (by decide)
  · exact row 56 k_33_le (by decide +kernel) (by decide)
  · exact row 58 k_34_le (by decide +kernel) (by decide)
  · exact row 60 k_35_le (by decide +kernel) (by decide)
  · exact row 62 k_36_le (by decide +kernel) (by decide)
  · exact row 63 k_37_le (by decide +kernel) (by decide)
  · exact row 65 k_38_le (by decide +kernel) (by decide)
  · exact row 67 k_39_le (by decide +kernel) (by decide)
  · exact row 68 k_40_le (by decide +kernel) (by decide)
  · exact row 70 k_41_le (by decide +kernel) (by decide)
  · exact row 72 k_42_le (by decide +kernel) (by decide)
  · exact row 74 k_43_le (by decide +kernel) (by decide)
  · exact row 75 k_44_le (by decide +kernel) (by decide)
  · exact row 77 k_45_le (by decide +kernel) (by decide)
  · exact row 79 k_46_le (by decide +kernel) (by decide)
  · exact row 80 k_47_le (by decide +kernel) (by decide)
  · exact row 82 k_48_le (by decide +kernel) (by decide)
  · exact row 84 k_49_le (by decide +kernel) (by decide)
  · exact row 86 k_50_le (by decide +kernel) (by decide)
  · exact row 87 k_51_le (by decide +kernel) (by decide)
  · exact row 89 k_52_le (by decide +kernel) (by decide)
  · exact row 91 k_53_le (by decide +kernel) (by decide)
  · exact row 92 k_54_le (by decide +kernel) (by decide)
  · exact row 94 k_55_le (by decide +kernel) (by decide)
  · exact row 96 k_56_le (by decide +kernel) (by decide)
  · exact row 98 k_57_le (by decide +kernel) (by decide)
  · exact row 99 k_58_le (by decide +kernel) (by decide)
  · exact row 101 k_59_le (by decide +kernel) (by decide)
  · exact row 103 k_60_le (by decide +kernel) (by decide)
  · exact row 104 k_61_le (by decide +kernel) (by decide)
  · exact row 106 k_62_le (by decide +kernel) (by decide)
  · exact row 108 k_63_le (by decide +kernel) (by decide)
  · exact row 110 k_64_le (by decide +kernel) (by decide)
  · exact row 111 k_65_le (by decide +kernel) (by decide)
  · exact row 113 k_66_le (by decide +kernel) (by decide)
  · exact row 115 k_67_le (by decide +kernel) (by decide)
  · exact row 116 k_68_le (by decide +kernel) (by decide)
  · exact row 118 k_69_le (by decide +kernel) (by decide)
  · exact row 120 k_70_le (by decide +kernel) (by decide)
  · exact row 122 k_71_le (by decide +kernel) (by decide)
  · exact row 123 k_72_le (by decide +kernel) (by decide)
  · exact row 125 k_73_le (by decide +kernel) (by decide)
  · exact row 127 k_74_le (by decide +kernel) (by decide)
  · exact row 129 k_75_le (by decide +kernel) (by decide)
  · exact row 130 k_76_le (by decide +kernel) (by decide)
  · exact row 132 k_77_le (by decide +kernel) (by decide)
  · exact row 134 k_78_le (by decide +kernel) (by decide)
  · exact row 135 k_79_le (by decide +kernel) (by decide)
  · exact row 137 k_80_le (by decide +kernel) (by decide)
  · exact row 139 k_81_le (by decide +kernel) (by decide)
  · exact row 141 k_82_le (by decide +kernel) (by decide)
  · exact row 142 k_83_le (by decide +kernel) (by decide)
  · exact row 144 k_84_le (by decide +kernel) (by decide)
  · exact row 146 k_85_le (by decide +kernel) (by decide)
  · exact row 147 k_86_le (by decide +kernel) (by decide)
  · exact row 149 k_87_le (by decide +kernel) (by decide)
  · exact row 151 k_88_le (by decide +kernel) (by decide)
  · exact row 153 k_89_le (by decide +kernel) (by decide)
  · exact row 154 k_90_le (by decide +kernel) (by decide)
  · exact row 156 k_91_le (by decide +kernel) (by decide)
  · exact row 158 k_92_le (by decide +kernel) (by decide)
  · exact row 159 k_93_le (by decide +kernel) (by decide)
  · exact row 161 k_94_le (by decide +kernel) (by decide)
  · exact row 163 k_95_le (by decide +kernel) (by decide)
  · exact row 165 k_96_le (by decide +kernel) (by decide)
  · exact row 166 k_97_le (by decide +kernel) (by decide)
  · exact row 168 k_98_le (by decide +kernel) (by decide)
  · exact row 170 k_99_le (by decide +kernel) (by decide)
  · exact row 171 k_100_le (by decide +kernel) (by decide)

#print axioms span_32_100

theorem multiples_25 (m : ℕ) (hm : (4 ≤ m ∧ m ≤ 12) ∨ m = 40) :
    5 * k (25*m) ≤ 9 * (25*m) := by
  rcases hm with ⟨hl,hu⟩ | rfl
  · interval_cases m
    · exact (Nat.mul_le_mul_left 5 k_100_le).trans (by decide)
    · exact (Nat.mul_le_mul_left 5 k_125_le).trans (by decide)
    · exact (Nat.mul_le_mul_left 5 k_150_le).trans (by decide)
    · exact (Nat.mul_le_mul_left 5 k_175_le).trans (by decide)
    · exact (Nat.mul_le_mul_left 5 k_200_le).trans (by decide)
    · exact (Nat.mul_le_mul_left 5 k_225_le).trans (by decide)
    · exact (Nat.mul_le_mul_left 5 k_250_le).trans (by decide)
    · exact (Nat.mul_le_mul_left 5 k_275_le).trans (by decide)
    · exact (Nat.mul_le_mul_left 5 k_300_le).trans (by decide)
  · exact (Nat.mul_le_mul_left 5 k_1000_le).trans (by decide)

#print axioms multiples_25

end Erdos295
