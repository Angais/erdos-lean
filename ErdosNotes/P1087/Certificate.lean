import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# An integer certificate for the sparse four-tuple bound

The matrix P scores flags at a single root. The four matrices T score
flags at three ordered roots. A second certificate for the residual
matrix proves a stability estimate. The last index of each array is a
zero padding row and column, used only to handle out-of-range indices.

Every certificate is an integer identity of the form
D M = ∑ᵢ cᵢ vᵢ vᵢᵀ with D > 0 and cᵢ ≥ 0.
Lean checks each identity entry by entry in its kernel.
-/

namespace D9

set_option autoImplicit false

def PSD (M : ℕ → ℕ → ℤ) : Prop :=
  ∀ {α : Type} [Fintype α] (w : α → ℝ) (f : α → ℕ),
    0 ≤ ∑ a, ∑ b, w a * w b * (M (f a) (f b) : ℝ)

private def index (size i : ℕ) : Fin (size + 1) := ⟨min i size, by omega⟩

private def baseP (i j : Fin 7) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 13580784
  | 0, 1 => 196902
  | 0, 2 => 990897
  | 0, 3 => 923961
  | 0, 4 => 666414
  | 0, 5 => -3520632
  | 1, 0 => 196902
  | 1, 1 => 2960
  | 1, 2 => 14368
  | 1, 3 => 13336
  | 1, 4 => 9838
  | 1, 5 => -51072
  | 2, 0 => 990897
  | 2, 1 => 14368
  | 2, 2 => 72416
  | 2, 3 => 67505
  | 2, 4 => 48547
  | 2, 5 => -256928
  | 3, 0 => 923961
  | 3, 1 => 13336
  | 3, 2 => 67505
  | 3, 3 => 288460
  | 3, 4 => -405235
  | 3, 5 => -239836
  | 4, 0 => 666414
  | 4, 1 => 9838
  | 4, 2 => 48547
  | 4, 3 => -405235
  | 4, 4 => 933932
  | 4, 5 => -172800
  | 5, 0 => -3520632
  | 5, 1 => -51072
  | 5, 2 => -256928
  | 5, 3 => -239836
  | 5, 4 => -172800
  | 5, 5 => 913008
  | _, _ => 0

def P (i j : ℕ) : ℤ := baseP (index 6 i) (index 6 j)

private def baseT0 (i j : Fin 9) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 2169216
  | 0, 1 => -201504
  | 0, 2 => -201504
  | 0, 3 => -228096
  | 0, 4 => -201504
  | 0, 5 => -228096
  | 0, 6 => -228096
  | 0, 7 => -723072
  | 1, 0 => -201504
  | 1, 1 => 2031472
  | 1, 2 => -987424
  | 1, 3 => 960544
  | 1, 4 => -987424
  | 1, 5 => 960544
  | 1, 6 => -1857440
  | 1, 7 => 67168
  | 2, 0 => -201504
  | 2, 1 => -987424
  | 2, 2 => 2031472
  | 2, 3 => 960544
  | 2, 4 => -987424
  | 2, 5 => -1857440
  | 2, 6 => 960544
  | 2, 7 => 67168
  | 3, 0 => -228096
  | 3, 1 => 960544
  | 3, 2 => 960544
  | 3, 3 => 1778272
  | 3, 4 => -1857440
  | 3, 5 => -852896
  | 3, 6 => -852896
  | 3, 7 => 76032
  | 4, 0 => -201504
  | 4, 1 => -987424
  | 4, 2 => -987424
  | 4, 3 => -1857440
  | 4, 4 => 2031472
  | 4, 5 => 960544
  | 4, 6 => 960544
  | 4, 7 => 67168
  | 5, 0 => -228096
  | 5, 1 => 960544
  | 5, 2 => -1857440
  | 5, 3 => -852896
  | 5, 4 => 960544
  | 5, 5 => 1778272
  | 5, 6 => -852896
  | 5, 7 => 76032
  | 6, 0 => -228096
  | 6, 1 => -1857440
  | 6, 2 => 960544
  | 6, 3 => -852896
  | 6, 4 => 960544
  | 6, 5 => -852896
  | 6, 6 => 1778272
  | 6, 7 => 76032
  | 7, 0 => -723072
  | 7, 1 => 67168
  | 7, 2 => 67168
  | 7, 3 => 76032
  | 7, 4 => 67168
  | 7, 5 => 76032
  | 7, 6 => 76032
  | 7, 7 => 241024
  | _, _ => 0

def T0 (i j : ℕ) : ℤ := baseT0 (index 8 i) (index 8 j)

private def baseT4 (i j : Fin 9) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 97823840
  | 0, 1 => -56115632
  | 0, 2 => -22221456
  | 0, 3 => -16681792
  | 0, 4 => -15952576
  | 0, 5 => -10412912
  | 0, 6 => 39975600
  | 0, 7 => 16317184
  | 1, 0 => -56115632
  | 1, 1 => 34383840
  | 1, 2 => 16872992
  | 1, 3 => 11276480
  | 1, 4 => 12607552
  | 1, 5 => 7011040
  | 1, 6 => -25273504
  | 1, 7 => -11942016
  | 2, 0 => -22221456
  | 2, 1 => 16872992
  | 2, 2 => 16358992
  | 2, 3 => 10501440
  | 2, 4 => 6711552
  | 2, 5 => 854000
  | 2, 6 => -13499984
  | 2, 7 => -8606496
  | 3, 0 => -16681792
  | 3, 1 => 11276480
  | 3, 2 => 10501440
  | 3, 3 => 7667968
  | 3, 4 => 1955840
  | 3, 5 => -877632
  | 3, 6 => -8645408
  | 3, 7 => -4811904
  | 4, 0 => -15952576
  | 4, 1 => 12607552
  | 4, 2 => 6711552
  | 4, 3 => 1955840
  | 4, 4 => 11558720
  | 4, 5 => 6803008
  | 4, 6 => -10221312
  | 4, 7 => -6757280
  | 5, 0 => -10412912
  | 5, 1 => 7011040
  | 5, 2 => 854000
  | 5, 3 => -877632
  | 5, 4 => 6803008
  | 5, 5 => 5071376
  | 5, 6 => -5366736
  | 5, 7 => -2962688
  | 6, 0 => 39975600
  | 6, 1 => -25273504
  | 6, 2 => -13499984
  | 6, 3 => -8645408
  | 6, 4 => -10221312
  | 6, 5 => -5366736
  | 6, 6 => 18850656
  | 6, 7 => 9433360
  | 7, 0 => 16317184
  | 7, 1 => -11942016
  | 7, 2 => -8606496
  | 7, 3 => -4811904
  | 7, 4 => -6757280
  | 7, 5 => -2962688
  | 7, 6 => 9433360
  | 7, 7 => 5784592
  | _, _ => 0

def T4 (i j : ℕ) : ℤ := baseT4 (index 8 i) (index 8 j)

private def baseT3 (i j : Fin 9) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 106057088
  | 0, 1 => 10779968
  | 0, 2 => -30483856
  | 0, 3 => 8279344
  | 0, 4 => -30484272
  | 0, 5 => 8278320
  | 0, 6 => -22335360
  | 0, 7 => 5777696
  | 1, 0 => 10779968
  | 1, 1 => 11566368
  | 1, 2 => -4737536
  | 1, 3 => 4262688
  | 1, 4 => -4737040
  | 1, 5 => 4261440
  | 1, 6 => -5481888
  | 1, 7 => -3042240
  | 2, 0 => -30483856
  | 2, 1 => -4737536
  | 2, 2 => 20243968
  | 2, 3 => -5834784
  | 2, 4 => -1384976
  | 2, 5 => -407632
  | 2, 6 => 7747296
  | 2, 7 => -1504880
  | 3, 0 => 8279344
  | 3, 1 => 4262688
  | 3, 2 => -5834784
  | 3, 3 => 3306256
  | 3, 4 => -407648
  | 3, 5 => 430032
  | 3, 6 => -3209888
  | 3, 7 => -526400
  | 4, 0 => -30484272
  | 4, 1 => -4737040
  | 4, 2 => -1384976
  | 4, 3 => -407648
  | 4, 4 => 20243232
  | 4, 5 => -5834080
  | 4, 6 => 7746416
  | 4, 7 => -1504688
  | 5, 0 => 8278320
  | 5, 1 => 4261440
  | 5, 2 => -407632
  | 5, 3 => 430032
  | 5, 4 => -5834080
  | 5, 5 => 3305472
  | 5, 6 => -3209568
  | 5, 7 => -525936
  | 6, 0 => -22335360
  | 6, 1 => -5481888
  | 6, 2 => 7747296
  | 6, 3 => -3209888
  | 6, 4 => 7746416
  | 6, 5 => -3209568
  | 6, 6 => 7357024
  | 6, 7 => -937568
  | 7, 0 => 5777696
  | 7, 1 => -3042240
  | 7, 2 => -1504880
  | 7, 3 => -526400
  | 7, 4 => -1504688
  | 7, 5 => -525936
  | 7, 6 => -937568
  | 7, 7 => 1989904
  | _, _ => 0

def T3 (i j : ℕ) : ℤ := baseT3 (index 8 i) (index 8 j)

private def baseT7 (i j : Fin 9) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 13382832
  | 0, 1 => 1935408
  | 0, 2 => 1935408
  | 0, 3 => 3281920
  | 0, 4 => 1591120
  | 0, 5 => 3132432
  | 0, 6 => 3132432
  | 0, 7 => -9546784
  | 1, 0 => 1935408
  | 1, 1 => 5399408
  | 1, 2 => -2272016
  | 1, 3 => 793424
  | 1, 4 => -2318768
  | 1, 5 => 760064
  | 1, 6 => -171024
  | 1, 7 => -1382464
  | 2, 0 => 1935408
  | 2, 1 => -2272016
  | 2, 2 => 5399408
  | 2, 3 => 793424
  | 2, 4 => -2318768
  | 2, 5 => -171024
  | 2, 6 => 760064
  | 2, 7 => -1382464
  | 3, 0 => 3281920
  | 3, 1 => 793424
  | 3, 2 => 793424
  | 3, 3 => 3431104
  | 3, 4 => -245632
  | 3, 5 => -534560
  | 3, 6 => -534560
  | 3, 7 => -2361984
  | 4, 0 => 1591120
  | 4, 1 => -2318768
  | 4, 2 => -2318768
  | 4, 3 => -245632
  | 4, 4 => 5305456
  | 4, 5 => 691088
  | 4, 6 => 691088
  | 4, 7 => -1136544
  | 5, 0 => 3132432
  | 5, 1 => 760064
  | 5, 2 => -171024
  | 5, 3 => -534560
  | 5, 4 => 691088
  | 5, 5 => 3245488
  | 5, 6 => -473424
  | 5, 7 => -2237504
  | 6, 0 => 3132432
  | 6, 1 => -171024
  | 6, 2 => 760064
  | 6, 3 => -534560
  | 6, 4 => 691088
  | 6, 5 => -473424
  | 6, 6 => 3245488
  | 6, 7 => -2237504
  | 7, 0 => -9546784
  | 7, 1 => -1382464
  | 7, 2 => -1382464
  | 7, 3 => -2361984
  | 7, 4 => -1136544
  | 7, 5 => -2237504
  | 7, 6 => -2237504
  | 7, 7 => 6836992
  | _, _ => 0

def T7 (i j : ℕ) : ℤ := baseT7 (index 8 i) (index 8 j)

def T : ℕ → ℕ → ℕ → ℤ
  | 0 => T0
  | 3 => T3
  | 4 => T4
  | 7 => T7
  | _ => fun _ _ => 0

def pair (a b c : Bool) : ℕ := 2 * (a.toNat + b.toNat) + c.toNat

def tri (a b c : Bool) : ℕ := a.toNat + 2 * b.toNat + 4 * c.toNat

def score (ab ac ad ae bc bd be cd ce de : Bool) : ℤ :=
  P (pair ab ac bc) (pair ad ae de) +
  T (tri ab ac bc) (tri ad bd cd) (tri ae be ce)

def good (ab ac ad bc bd cd : Bool) : ℤ :=
  if ab.toNat + ac.toNat + ad.toNat + bc.toNat + bd.toNat + cd.toNat ≤ 1 then 1 else 0

def gap (ab ac ad ae bc bd be cd ce de : Bool) : ℤ :=
  16000000 * (64 * good ab ac ad bc bd cd - 1) - 64 * score ab ac ad ae bc bd be cd ce de

private def z (i : Fin 7) : ℤ := if i.val < 6 then 2 * ((i.val / 2 : ℕ) : ℤ) - 3 else 0
private def u (i : Fin 7) : ℤ := if i.val = 1 then 1 else 0

def zFlag (i : ℕ) : ℤ := z (index 6 i)
def uFlag (i : ℕ) : ℤ := u (index 6 i)

private def baseresidual (i j : Fin 7) : ℤ :=
  baseP i j - 10 * z i * z j - 10 * u i * u j

def residual (i j : ℕ) : ℤ := P i j - 10 * zFlag i * zFlag j - 10 * uFlag i * uFlag j

private structure Positive (M : ℕ → ℕ → ℤ) : Prop where
  proof : PSD M

private theorem psd_zero : Positive (fun _ _ => 0) := by
  constructor
  intro α _ w f
  simp

private theorem psd_add {A B : ℕ → ℕ → ℤ} (ha : Positive A) (hb : Positive B) :
    Positive (fun i j => A i j + B i j) := by
  constructor
  intro α _ w f
  simp only [Int.cast_add, mul_add, Finset.sum_add_distrib]
  exact add_nonneg (ha.proof w f) (hb.proof w f)

private theorem psd_outer (k : ℤ) (hk : 0 ≤ k) (v : ℕ → ℤ) :
    Positive (fun i j => k * v i * v j) := by
  constructor
  intro α _ w f
  let r (a : α) := w a * (v (f a) : ℝ)
  have he :
      (∑ a, ∑ b, w a * w b * ((k * v (f a) * v (f b) : ℤ) : ℝ)) =
        (k : ℝ) * ((∑ a, r a) * ∑ b, r b) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [r, Int.cast_mul]
    ring
  rw [he]
  exact mul_nonneg (Int.cast_nonneg hk) (mul_self_nonneg _)

private theorem psd_scaled {A B : ℕ → ℕ → ℤ} (k : ℤ) (hk : 0 < k)
    (hB : Positive B) (h : ∀ i j, k * A i j = B i j) : PSD A := by
  intro α _ w f
  apply nonneg_of_mul_nonneg_right _ (Int.cast_pos.mpr hk : 0 < (k : ℝ))
  have he : (k : ℝ) * (∑ a, ∑ b, w a * w b * (A (f a) (f b) : ℝ)) =
      ∑ a, ∑ b, w a * w b * (B (f a) (f b) : ℝ) := by
    simp only [Finset.mul_sum, ← h, Int.cast_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [he]
  exact hB.proof w f

set_option maxHeartbeats 1500000

/- Certificate for P. -/
private def vP_0 (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => 4526928
  | 1 => 65634
  | 2 => 330299
  | 3 => 307987
  | 4 => 222138
  | 5 => -1173544
  | _ => 0

private def vP_1 (i : Fin 7) : ℤ :=
  match i.val with
  | 1 => 26457834
  | 2 => 353767
  | 3 => -15119137
  | 4 => 44250066
  | 5 => -7005896
  | _ => 0

private def vP_2 (i : Fin 7) : ℤ :=
  match i.val with
  | 2 => 4643298364
  | 3 => 3598946303
  | 4 => -3136365438
  | 5 => -2030763584
  | _ => 0

private def vP_3 (i : Fin 7) : ℤ :=
  match i.val with
  | 3 => 1047036813805121
  | 4 => -2091398716162018
  | 5 => -1337455724112
  | _ => 0

private def vP_4 (i : Fin 7) : ℤ :=
  match i.val with
  | 4 => 2
  | 5 => -1
  | _ => 0

private theorem cert_P : ∀ i j : Fin 7,
    8087493055641688464407889426597368304 * baseP i j =
      5359590249044178611460943995529 * vP_0 i * vP_0 j +
      (1215426081147272738530511 * vP_1 i * vP_1 j +
      (43887595087455451836 * vP_2 i * vP_2 j +
      (1663509854916 * vP_3 i * vP_3 j +
      (2444959779629229162980459613012355368192 * vP_4 i * vP_4 j +
      0)))) := by decide +kernel

theorem psd_P : PSD P := by
  refine psd_scaled (A := P) 8087493055641688464407889426597368304 (by decide +kernel)
    (psd_add (psd_outer 5359590249044178611460943995529 (by decide +kernel)
      (fun i => vP_0 (index 6 i)))
    (psd_add (psd_outer 1215426081147272738530511 (by decide +kernel)
      (fun i => vP_1 (index 6 i)))
    (psd_add (psd_outer 43887595087455451836 (by decide +kernel)
      (fun i => vP_2 (index 6 i)))
    (psd_add (psd_outer 1663509854916 (by decide +kernel)
      (fun i => vP_3 (index 6 i)))
    (psd_add (psd_outer 2444959779629229162980459613012355368192 (by decide +kernel)
      (fun i => vP_4 (index 6 i)))
      psd_zero))))) ?_
  exact fun i j => cert_P (index 6 i) (index 6 j)

/- Certificate for T0. -/
private def vT0_0 (i : Fin 9) : ℤ :=
  match i.val with
  | 0 => 22596
  | 1 => -2099
  | 2 => -2099
  | 3 => -2376
  | 4 => -2099
  | 5 => -2376
  | 6 => -2376
  | 7 => -7532
  | _ => 0

private def vT0_1 (i : Fin 9) : ℤ :=
  match i.val with
  | 1 => 473751921
  | 2 => -236820725
  | 3 => 221100820
  | 4 => -236820725
  | 5 => 221100820
  | 6 => -442182164
  | _ => 0

private def vT0_2 (i : Fin 9) : ℤ :=
  match i.val with
  | 2 => 44704414992476
  | 3 => 41717523818420
  | 4 => -44683571213725
  | 5 => -41721559515784
  | 6 => 7710448520
  | _ => 0

private def vT0_3 (i : Fin 9) : ℤ :=
  match i.val with
  | 3 => 4075505294
  | 4 => -2936536471
  | 5 => -1349619238
  | 6 => -1349619238
  | _ => 0

private def vT0_4 (i : Fin 9) : ℤ :=
  match i.val with
  | 4 => 425912211785
  | 5 => 131440262556
  | 6 => 131440262556
  | _ => 0

private def vT0_5 (i : Fin 9) : ℤ :=
  match i.val with
  | 5 => 379576806394
  | 6 => -46335405391
  | _ => 0

private def vT0_6 (i : Fin 9) : ℤ :=
  match i.val with
  | 6 => 1
  | _ => 0

private theorem cert_T0 : ∀ i j : Fin 9,
    234603733291452325040489960525865133462772354807431865265 * baseT0 i j =
      996723242873934466449240405845417454966637726213199640 * vT0_0 i * vT0_0 j +
      (2103892773183994047486385613717474414138866840 * vT0_1 i * vT0_1 j +
      (177236637257068458262028734773142940 * vT0_2 i * vT0_2 j +
      (15549312238354595141608059987064761188040 * vT0_3 i * vT0_3 j +
      (1081243107050934196717924184083335228 * vT0_4 i * vT0_4 j +
      (1052103481980330968847619079569091712 * vT0_5 i * vT0_5 j +
      (149326711793008254208061905224401051284331638019473610597760 * vT0_6 i * vT0_6 j +
      0)))))) := by decide +kernel

private theorem psd_T0 : PSD T0 := by
  refine psd_scaled (A := T0) 234603733291452325040489960525865133462772354807431865265 (by decide +kernel)
    (psd_add (psd_outer 996723242873934466449240405845417454966637726213199640 (by decide +kernel)
      (fun i => vT0_0 (index 8 i)))
    (psd_add (psd_outer 2103892773183994047486385613717474414138866840 (by decide +kernel)
      (fun i => vT0_1 (index 8 i)))
    (psd_add (psd_outer 177236637257068458262028734773142940 (by decide +kernel)
      (fun i => vT0_2 (index 8 i)))
    (psd_add (psd_outer 15549312238354595141608059987064761188040 (by decide +kernel)
      (fun i => vT0_3 (index 8 i)))
    (psd_add (psd_outer 1081243107050934196717924184083335228 (by decide +kernel)
      (fun i => vT0_4 (index 8 i)))
    (psd_add (psd_outer 1052103481980330968847619079569091712 (by decide +kernel)
      (fun i => vT0_5 (index 8 i)))
    (psd_add (psd_outer 149326711793008254208061905224401051284331638019473610597760 (by decide +kernel)
      (fun i => vT0_6 (index 8 i)))
      psd_zero))))))) ?_
  exact fun i j => cert_T0 (index 8 i) (index 8 j)

/- Certificate for T4. -/
private def vT4_0 (i : Fin 9) : ℤ :=
  match i.val with
  | 0 => 6113990
  | 1 => -3507227
  | 2 => -1388841
  | 3 => -1042612
  | 4 => -997036
  | 5 => -650807
  | 6 => 2498475
  | 7 => 1019824
  | _ => 0

private def vT4_1 (i : Fin 9) : ℤ :=
  match i.val with
  | 1 => 838262140571
  | 2 => 1576600868473
  | 3 => 652340915276
  | 4 => 1320821349108
  | 5 => 396561395911
  | 6 => -894902941235
  | 7 => -986581132192
  | _ => 0

private def vT4_2 (i : Fin 9) : ℤ :=
  match i.val with
  | 2 => 186055586568205245
  | 3 => 183435351535475408
  | 4 => -178823189231396820
  | 5 => -181443424264126657
  | 6 => -761994148950117
  | 7 => -2306081152039294
  | _ => 0

private def vT4_3 (i : Fin 9) : ℤ :=
  match i.val with
  | 3 => 248784845998561112888
  | 4 => -519058882108287473040
  | 5 => -270274036109726360152
  | 6 => 48955796330540829993
  | 7 => 135137018054863180076
  | _ => 0

private def vT4_4 (i : Fin 9) : ℤ :=
  match i.val with
  | 4 => 14298421721274748387978
  | 5 => 14298421721274748387978
  | 6 => -2800386632247692296958
  | 7 => -7149210860637374193989
  | _ => 0

private def vT4_5 (i : Fin 9) : ℤ :=
  match i.val with
  | 6 => 1
  | _ => 0

private theorem cert_T4 : ∀ i j : Fin 9,
    21200169510291828781298839039341324006764341021532005822579036972768775328795 * baseT4 i j =
      55479762342540511270182225458245954623450391044884288845952412673933128 * vT4_0 i * vT4_0 j +
      (66184263439058928328171396817301192966643357960710156193368 * vT4_1 i * vT4_1 j +
      (2174887259703073623181585438203832737293287629136 * vT4_2 i * vT4_2 j +
      (14656243570638054258564176660526744675524 * vT4_3 i * vT4_3 j +
      (4577080263952557097983338198846789040 * vT4_4 i * vT4_4 j +
      (235457177830798354624963781207671832572806296117494351151243765074384007792316780 * vT4_5 i * vT4_5 j +
      0))))) := by decide +kernel

private theorem psd_T4 : PSD T4 := by
  refine psd_scaled (A := T4) 21200169510291828781298839039341324006764341021532005822579036972768775328795 (by decide +kernel)
    (psd_add (psd_outer 55479762342540511270182225458245954623450391044884288845952412673933128 (by decide +kernel)
      (fun i => vT4_0 (index 8 i)))
    (psd_add (psd_outer 66184263439058928328171396817301192966643357960710156193368 (by decide +kernel)
      (fun i => vT4_1 (index 8 i)))
    (psd_add (psd_outer 2174887259703073623181585438203832737293287629136 (by decide +kernel)
      (fun i => vT4_2 (index 8 i)))
    (psd_add (psd_outer 14656243570638054258564176660526744675524 (by decide +kernel)
      (fun i => vT4_3 (index 8 i)))
    (psd_add (psd_outer 4577080263952557097983338198846789040 (by decide +kernel)
      (fun i => vT4_4 (index 8 i)))
    (psd_add (psd_outer 235457177830798354624963781207671832572806296117494351151243765074384007792316780 (by decide +kernel)
      (fun i => vT4_5 (index 8 i)))
      psd_zero)))))) ?_
  exact fun i j => cert_T4 (index 8 i) (index 8 j)

/- Certificate for T3. -/
private def vT3_0 (i : Fin 9) : ℤ :=
  match i.val with
  | 0 => 6628568
  | 1 => 673748
  | 2 => -1905241
  | 3 => 517459
  | 4 => -1905267
  | 5 => 517395
  | 6 => -1395960
  | 7 => 361106
  | _ => 0

private def vT3_1 (i : Fin 9) : ℤ :=
  match i.val with
  | 1 => 1084460545640
  | 2 => -169760039315
  | 3 => 354333215773
  | 4 => -169704288551
  | 5 => 354214738665
  | 6 => -332635363236
  | 7 => -375912591202
  | _ => 0

private def vT3_2 (i : Fin 9) : ℤ :=
  match i.val with
  | 2 => 304339065813580091
  | 3 => -79152610463396077
  | 4 => -282055301740491093
  | 5 => 67972860577905823
  | 6 => 22359499770980508
  | 7 => -11179749885490254
  | _ => 0

private def vT3_3 (i : Fin 9) : ℤ :=
  match i.val with
  | 3 => 74449288148086131407061
  | 4 => -18857598892318986941622
  | 5 => -64823670997154685193280
  | 6 => -19251234301862892427562
  | 7 => 9625617150931446213781
  | _ => 0

private def vT3_4 (i : Fin 9) : ℤ :=
  match i.val with
  | 4 => 4754356676444135515852887137
  | 5 => -2383907028746857183449968060
  | 6 => 4767814057493714366899936120
  | 7 => -2383907028746857183449968060
  | _ => 0

private def vT3_5 (i : Fin 9) : ℤ :=
  match i.val with
  | 5 => 1
  | 6 => -2
  | 7 => 1
  | _ => 0

private theorem cert_T3 : ∀ i j : Fin 9,
    636810051673945551612403727152815331237361903361483296861696005550775967377116818515 * baseT3 i j =
      1537128506003578574708513156151531567572029200542822031815489573134410852846930 * vT3_0 i * vT3_0 j +
      (5669652112964365104252694557812983185375183532869949331559306032973 * vT3_1 i * vT3_1 j +
      (77178874626771259062166879326930974551219656763314172065 * vT3_2 i * vT3_2 j +
      (89937670671233808963450089193009050912696848 * vT3_3 i * vT3_3 j +
      (43178628365979629629079479526829480 * vT3_4 i * vT3_4 j +
      (2208996081388038203029747528262736771674938043602507390389943516894714058621360365140320 * vT3_5 i * vT3_5 j +
      0))))) := by decide +kernel

private theorem psd_T3 : PSD T3 := by
  refine psd_scaled (A := T3) 636810051673945551612403727152815331237361903361483296861696005550775967377116818515 (by decide +kernel)
    (psd_add (psd_outer 1537128506003578574708513156151531567572029200542822031815489573134410852846930 (by decide +kernel)
      (fun i => vT3_0 (index 8 i)))
    (psd_add (psd_outer 5669652112964365104252694557812983185375183532869949331559306032973 (by decide +kernel)
      (fun i => vT3_1 (index 8 i)))
    (psd_add (psd_outer 77178874626771259062166879326930974551219656763314172065 (by decide +kernel)
      (fun i => vT3_2 (index 8 i)))
    (psd_add (psd_outer 89937670671233808963450089193009050912696848 (by decide +kernel)
      (fun i => vT3_3 (index 8 i)))
    (psd_add (psd_outer 43178628365979629629079479526829480 (by decide +kernel)
      (fun i => vT3_4 (index 8 i)))
    (psd_add (psd_outer 2208996081388038203029747528262736771674938043602507390389943516894714058621360365140320 (by decide +kernel)
      (fun i => vT3_5 (index 8 i)))
      psd_zero)))))) ?_
  exact fun i j => cert_T3 (index 8 i) (index 8 j)

/- Certificate for T7. -/
private def vT7_0 (i : Fin 9) : ℤ :=
  match i.val with
  | 0 => 836427
  | 1 => 120963
  | 2 => 120963
  | 3 => 205120
  | 4 => 99445
  | 5 => 195777
  | 6 => 195777
  | 7 => -596674
  | _ => 0

private def vT7_1 (i : Fin 9) : ℤ :=
  match i.val with
  | 1 => 89210372444
  | 2 => -44468505932
  | 3 => 5555215981
  | 4 => -44415558552
  | 5 => 5350618319
  | 6 => -10874113818
  | 7 => -31720482
  | _ => 0

private def vT7_2 (i : Fin 9) : ℤ :=
  match i.val with
  | 2 => 5363028571327392
  | 3 => 665881518778546
  | 4 => -5323915341394032
  | 5 => -656497585483169
  | 6 => -5581725999965
  | 7 => -3802207295412
  | _ => 0

private def vT7_3 (i : Fin 9) : ℤ :=
  match i.val with
  | 3 => 1017518875677810
  | 4 => -1152203244784
  | 5 => -504696754875167
  | 6 => -504696754875167
  | 7 => -8125365927476
  | _ => 0

private def vT7_4 (i : Fin 9) : ℤ :=
  match i.val with
  | 4 => 18600532850060876966
  | 5 => 857883106310243263
  | 6 => 857883106310243263
  | 7 => -1715766212620486526
  | _ => 0

private def vT7_5 (i : Fin 9) : ℤ :=
  match i.val with
  | 5 => 1008583455810203488544429579245
  | 6 => -1001322254324511041423596002989
  | 7 => -7261201485692447120833576256
  | _ => 0

private def vT7_6 (i : Fin 9) : ℤ :=
  match i.val with
  | 6 => 1
  | 7 => -1
  | _ => 0

private theorem cert_T7 : ∀ i j : Fin 9,
    1989307785503135561044883680151749687609261160553093245739106815798398512628097932508567278130 * baseT7 i j =
      38053439891407342155045376204292777494925652291054081147339467822983208578931056649459040 * vT7_0 i * vT7_0 j +
      (1279675407093315850265750389370477679481987444051458705756442066098427976391480 * vT7_1 i * vT7_1 j +
      (266107119013891946256196495129815962791228814705493504831997751162715 * vT7_2 i * vT7_2 j +
      (4893994002604787007511988319751206539506045215030070159629854971794023 * vT7_3 i * vT7_3 j +
      (320327925735989568147625967514920716514253835639212043651552 * vT7_4 i * vT7_4 j +
      (3538577690630508799438112624689025286966 * vT7_5 i * vT7_5 j +
      (51643171710235283750733072926365557853411920218823187823009205756542813257948796379988764018027264 * vT7_6 i * vT7_6 j +
      0)))))) := by decide +kernel

private theorem psd_T7 : PSD T7 := by
  refine psd_scaled (A := T7) 1989307785503135561044883680151749687609261160553093245739106815798398512628097932508567278130 (by decide +kernel)
    (psd_add (psd_outer 38053439891407342155045376204292777494925652291054081147339467822983208578931056649459040 (by decide +kernel)
      (fun i => vT7_0 (index 8 i)))
    (psd_add (psd_outer 1279675407093315850265750389370477679481987444051458705756442066098427976391480 (by decide +kernel)
      (fun i => vT7_1 (index 8 i)))
    (psd_add (psd_outer 266107119013891946256196495129815962791228814705493504831997751162715 (by decide +kernel)
      (fun i => vT7_2 (index 8 i)))
    (psd_add (psd_outer 4893994002604787007511988319751206539506045215030070159629854971794023 (by decide +kernel)
      (fun i => vT7_3 (index 8 i)))
    (psd_add (psd_outer 320327925735989568147625967514920716514253835639212043651552 (by decide +kernel)
      (fun i => vT7_4 (index 8 i)))
    (psd_add (psd_outer 3538577690630508799438112624689025286966 (by decide +kernel)
      (fun i => vT7_5 (index 8 i)))
    (psd_add (psd_outer 51643171710235283750733072926365557853411920218823187823009205756542813257948796379988764018027264 (by decide +kernel)
      (fun i => vT7_6 (index 8 i)))
      psd_zero))))))) ?_
  exact fun i j => cert_T7 (index 8 i) (index 8 j)

/- Certificate for residual. -/
private def vresidual_0 (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => 4526898
  | 1 => 65604
  | 2 => 330289
  | 3 => 307977
  | 4 => 222148
  | 5 => -1173534
  | _ => 0

private def vresidual_1 (i : Fin 7) : ℤ :=
  match i.val with
  | 1 => 2939486
  | 2 => -8181262
  | 3 => -31555378
  | 4 => 79169774
  | 5 => -8029509
  | _ => 0

private def vresidual_2 (i : Fin 7) : ℤ :=
  match i.val with
  | 2 => 148608839
  | 3 => -438417027
  | 4 => 1517914762
  | 5 => -320540354
  | _ => 0

private def vresidual_3 (i : Fin 7) : ℤ :=
  match i.val with
  | 3 => 16663103012708
  | 4 => -33198371573434
  | 5 => -63917225991
  | _ => 0

private def vresidual_4 (i : Fin 7) : ℤ :=
  match i.val with
  | 4 => 2
  | 5 => -1
  | _ => 0

private theorem cert_residual : ∀ i j : Fin 7,
    1372971062607349768579696233394214 * baseresidual i j =
      909875413102316267284813729 * vresidual_0 i * vresidual_0 j +
      (1238142196427969063006 * vresidual_1 i * vresidual_1 j +
      (3143006987584242491 * vresidual_2 i * vresidual_2 j +
      (1108896107869 * vresidual_3 i * vresidual_3 j +
      (48459499597658052876190820928373817 * vresidual_4 i * vresidual_4 j +
      0)))) := by decide +kernel

theorem psd_residual : PSD residual := by
  refine psd_scaled (A := residual) 1372971062607349768579696233394214 (by decide +kernel)
    (psd_add (psd_outer 909875413102316267284813729 (by decide +kernel)
      (fun i => vresidual_0 (index 6 i)))
    (psd_add (psd_outer 1238142196427969063006 (by decide +kernel)
      (fun i => vresidual_1 (index 6 i)))
    (psd_add (psd_outer 3143006987584242491 (by decide +kernel)
      (fun i => vresidual_2 (index 6 i)))
    (psd_add (psd_outer 1108896107869 (by decide +kernel)
      (fun i => vresidual_3 (index 6 i)))
    (psd_add (psd_outer 48459499597658052876190820928373817 (by decide +kernel)
      (fun i => vresidual_4 (index 6 i)))
      psd_zero))))) ?_
  exact fun i j => cert_residual (index 6 i) (index 6 j)

theorem psd_T (m : ℕ) : PSD (T m) := by
  intro α _ w f
  match m with
  | 0 => exact psd_T0 w f
  | 1 => exact psd_zero.proof w f
  | 2 => exact psd_zero.proof w f
  | 3 => exact psd_T3 w f
  | 4 => exact psd_T4 w f
  | 5 => exact psd_zero.proof w f
  | 6 => exact psd_zero.proof w f
  | 7 => exact psd_T7 w f
  | _ + 8 => exact psd_zero.proof w f

end D9
