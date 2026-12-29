import ErdosNotes.P789.Ten.Deduce13

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c5480 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e79 x) → (¬ e137 x) → False :=
  fun n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n119 : ¬ e119 x := fun p119 => c5471 h p119 n137
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let p153 : e153 x := Classical.byContradiction fun n153 => c5476 h n153 n79 n137
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n308 : ¬ e308 x := fun p308 => c5479 h p308 p153 n137
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n151 : ¬ e151 x := fun p151 => c4449 h p153 n141 p151 n135 n308 n157
  let p42 : e42 x := Classical.byContradiction fun n42 => c5478 h n308 n42 n79 n137
  let n307 : ¬ e307 x := fun p307 => c4988 h p153 p307 n119 n157 n159 n135 n117
  let n191 : ¬ e191 x := fun p191 => c4935 h p191 p42 n151 n135
  c3678 h n191 p42 n308 n151 n307 n135 p153

theorem c5481 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e135 x) → (¬ e119 x) → e308 x → False :=
  fun n153 n135 n119 p308 =>
  let p157 : e157 x := Classical.byContradiction fun n157 => c5466 h p308 n119 n157 n153 n135
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  c5427 h p308 p157 n141 n153 n135

theorem c5482 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e137 x) → False :=
  fun n137 =>
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n119 : ¬ e119 x := fun p119 => c5471 h p119 n137
  let p79 : e79 x := Classical.byContradiction fun n79 => c5480 h n79 n137
  let p308 : e308 x := Classical.byContradiction fun n308 => c4398 h p79 n308
  let n153 : ¬ e153 x := fun p153 => c5479 h p308 p153 n137
  c5481 h n153 n135 n119 p308

theorem c5483 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → False :=
  fun p39 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c193 h p39 p137

theorem c5484 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → False :=
  fun p40 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c231 h p40 p137

theorem c5485 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → False :=
  fun p42 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c286 h p42 p137

theorem c5486 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → False :=
  fun p43 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c314 h p43 p137

theorem c5487 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → False :=
  fun p44 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c346 h p44 p137

theorem c5489 {x : ℕ → ℤ} (h : OddEvenBad x) : e54 x → False :=
  fun p54 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c451 h p54 p137

theorem c5493 {x : ℕ → ℤ} (h : OddEvenBad x) : e78 x → False :=
  fun p78 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c712 h p78 p137

theorem c5494 {x : ℕ → ℤ} (h : OddEvenBad x) : e79 x → False :=
  fun p79 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c729 h p79 p137

theorem c5495 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → False :=
  fun p93 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c803 h p93 p137

theorem c5496 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → False :=
  fun p95 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c859 h p95 p137

theorem c5497 {x : ℕ → ℤ} (h : OddEvenBad x) : e96 x → False :=
  fun p96 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c888 h p96 p137

theorem c5498 {x : ℕ → ℤ} (h : OddEvenBad x) : e101 x → False :=
  fun p101 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c927 h p101 p137

theorem c5499 {x : ℕ → ℤ} (h : OddEvenBad x) : e103 x → False :=
  fun p103 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c975 h p103 p137

theorem c5500 {x : ℕ → ℤ} (h : OddEvenBad x) : e104 x → False :=
  fun p104 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1002 h p104 p137

theorem c5503 {x : ℕ → ℤ} (h : OddEvenBad x) : e119 x → False :=
  fun p119 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1152 h p119 p137

theorem c5504 {x : ℕ → ℤ} (h : OddEvenBad x) : e120 x → False :=
  fun p120 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1174 h p120 p137

theorem c5505 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → False :=
  fun p135 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1373 h p135 p137

theorem c5506 {x : ℕ → ℤ} (h : OddEvenBad x) : e136 x → False :=
  fun p136 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1433 h p136 p137

theorem c5507 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → False :=
  fun p141 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1442 h p137 p141

theorem c5508 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → False :=
  fun p143 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1443 h p137 p143

theorem c5509 {x : ℕ → ℤ} (h : OddEvenBad x) : e144 x → False :=
  fun p144 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1444 h p137 p144

theorem c5514 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → False :=
  fun p159 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1450 h p137 p159

theorem c5515 {x : ℕ → ℤ} (h : OddEvenBad x) : e160 x → False :=
  fun p160 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1451 h p137 p160

theorem c5516 {x : ℕ → ℤ} (h : OddEvenBad x) : e208 x → False :=
  fun p208 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1452 h p137 p208

theorem c5525 {x : ℕ → ℤ} (h : OddEvenBad x) : e268 x → False :=
  fun p268 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1461 h p137 p268

theorem c5526 {x : ℕ → ℤ} (h : OddEvenBad x) : e272 x → False :=
  fun p272 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1462 h p137 p272

theorem c5529 {x : ℕ → ℤ} (h : OddEvenBad x) : e280 x → False :=
  fun p280 =>
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  c1465 h p137 p280

theorem c5532 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → e157 x → False :=
  fun n77 p157 =>
  let n119 : ¬ e119 x := fun p119 => c5503 h p119
  let n39 : ¬ e39 x := fun p39 => c5483 h p39
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n42 : ¬ e42 x := fun p42 => c5485 h p42
  let n79 : ¬ e79 x := fun p79 => c5494 h p79
  let n93 : ¬ e93 x := fun p93 => c5495 h p93
  let n208 : ¬ e208 x := fun p208 => c5516 h p208
  let n95 : ¬ e95 x := fun p95 => c5496 h p95
  let n44 : ¬ e44 x := fun p44 => c5487 h p44
  let n43 : ¬ e43 x := fun p43 => c5486 h p43
  let n96 : ¬ e96 x := fun p96 => c5497 h p96
  let n64 : ¬ e64 x := fun p64 => c4947 h p64 n77 p157 n42 n79
  let n63 : ¬ e63 x := fun p63 => c5419 h n77 n93 n208 n119 n96 n95 n44 n43 p63 n42 p157 n79
  c4690 h p137 n64 n39 n119 n77 p157 n117 n63 n42 n79

theorem c5533 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → False :=
  fun p157 =>
  let n79 : ¬ e79 x := fun p79 => c5494 h p79
  let n96 : ¬ e96 x := fun p96 => c5497 h p96
  let n42 : ¬ e42 x := fun p42 => c5485 h p42
  let n93 : ¬ e93 x := fun p93 => c5495 h p93
  let n119 : ¬ e119 x := fun p119 => c5503 h p119
  let n208 : ¬ e208 x := fun p208 => c5516 h p208
  let n43 : ¬ e43 x := fun p43 => c5486 h p43
  let n95 : ¬ e95 x := fun p95 => c5496 h p95
  let n40 : ¬ e40 x := fun p40 => c5484 h p40
  let n39 : ¬ e39 x := fun p39 => c5483 h p39
  let n77 : ¬ e77 x := fun p77 => c5445 h n40 n39 n208 n96 n95 n43 p77 n119 n93 n42 p157 n79
  c5532 h n77 p157

theorem c5534 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → False :=
  fun n76 =>
  let n157 : ¬ e157 x := fun p157 => c5533 h p157
  let p137 : e137 x := Classical.byContradiction fun n137 => c5482 h n137
  let n135 : ¬ e135 x := fun p135 => c5505 h p135
  let n79 : ¬ e79 x := fun p79 => c5494 h p79
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  c5218 h n76 n157 p137 n135 n79 n117

theorem c5544 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → False :=
  fun p75 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c5534 h n76
  c684 h p75 p76

theorem c5546 {x : ℕ → ℤ} (h : OddEvenBad x) : e158 x → False :=
  fun p158 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c5534 h n76
  c698 h p76 p158

theorem c5549 {x : ℕ → ℤ} (h : OddEvenBad x) : e279 x → False :=
  fun p279 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c5534 h n76
  c701 h p76 p279

theorem c5562 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → False :=
  fun p102 =>
  let n279 : ¬ e279 x := fun p279 => c5549 h p279
  let n280 : ¬ e280 x := fun p280 => c5529 h p280
  let n101 : ¬ e101 x := fun p101 => c5498 h p101
  let n93 : ¬ e93 x := fun p93 => c5495 h p93
  let n268 : ¬ e268 x := fun p268 => c5525 h p268
  let n272 : ¬ e272 x := fun p272 => c5526 h p272
  let n143 : ¬ e143 x := fun p143 => c5508 h p143
  let n103 : ¬ e103 x := fun p103 => c5499 h p103
  let n95 : ¬ e95 x := fun p95 => c5496 h p95
  let n141 : ¬ e141 x := fun p141 => c5507 h p141
  let n157 : ¬ e157 x := fun p157 => c5533 h p157
  let n119 : ¬ e119 x := fun p119 => c5503 h p119
  let n159 : ¬ e159 x := fun p159 => c5514 h p159
  let n135 : ¬ e135 x := fun p135 => c5505 h p135
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  c5200 h p102 n141 n93 n101 n280 n272 n268 n143 n103 n95 n279 n157 n119 n159 n135 n117

theorem c5563 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e94 x) → False :=
  fun n94 =>
  let n102 : ¬ e102 x := fun p102 => c5562 h p102
  let n78 : ¬ e78 x := fun p78 => c5493 h p78
  let n93 : ¬ e93 x := fun p93 => c5495 h p93
  let n120 : ¬ e120 x := fun p120 => c5504 h p120
  let n119 : ¬ e119 x := fun p119 => c5503 h p119
  let n103 : ¬ e103 x := fun p103 => c5499 h p103
  let n42 : ¬ e42 x := fun p42 => c5485 h p42
  let n95 : ¬ e95 x := fun p95 => c5496 h p95
  let n104 : ¬ e104 x := fun p104 => c5500 h p104
  let n39 : ¬ e39 x := fun p39 => c5483 h p39
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n96 : ¬ e96 x := fun p96 => c5497 h p96
  let p76 : e76 x := Classical.byContradiction fun n76 => c5534 h n76
  let n101 : ¬ e101 x := fun p101 => c5498 h p101
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c5568 {x : ℕ → ℤ} (h : OddEvenBad x) : e134 x → False :=
  fun p134 =>
  let p94 : e94 x := Classical.byContradiction fun n94 => c5563 h n94
  c828 h p94 p134

theorem c5574 {x : ℕ → ℤ} (h : OddEvenBad x) : e267 x → False :=
  fun p267 =>
  let p94 : e94 x := Classical.byContradiction fun n94 => c5563 h n94
  c836 h p94 p267

theorem c5585 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e142 x) → False :=
  fun n142 =>
  let n134 : ¬ e134 x := fun p134 => c5568 h p134
  let n160 : ¬ e160 x := fun p160 => c5515 h p160
  let n54 : ¬ e54 x := fun p54 => c5489 h p54
  let n136 : ¬ e136 x := fun p136 => c5506 h p136
  let n78 : ¬ e78 x := fun p78 => c5493 h p78
  let n39 : ¬ e39 x := fun p39 => c5483 h p39
  let n159 : ¬ e159 x := fun p159 => c5514 h p159
  let n143 : ¬ e143 x := fun p143 => c5508 h p143
  let n135 : ¬ e135 x := fun p135 => c5505 h p135
  let n141 : ¬ e141 x := fun p141 => c5507 h p141
  let n157 : ¬ e157 x := fun p157 => c5533 h p157
  let n42 : ¬ e42 x := fun p42 => c5485 h p42
  let n158 : ¬ e158 x := fun p158 => c5546 h p158
  let n75 : ¬ e75 x := fun p75 => c5544 h p75
  let n144 : ¬ e144 x := fun p144 => c5509 h p144
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c5586 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e271 x) → False :=
  fun n271 =>
  let n267 : ¬ e267 x := fun p267 => c5574 h p267
  let n119 : ¬ e119 x := fun p119 => c5503 h p119
  let n157 : ¬ e157 x := fun p157 => c5533 h p157
  let n279 : ¬ e279 x := fun p279 => c5549 h p279
  let n135 : ¬ e135 x := fun p135 => c5505 h p135
  let n272 : ¬ e272 x := fun p272 => c5526 h p272
  let n93 : ¬ e93 x := fun p93 => c5495 h p93
  let n95 : ¬ e95 x := fun p95 => c5496 h p95
  let n101 : ¬ e101 x := fun p101 => c5498 h p101
  let n141 : ¬ e141 x := fun p141 => c5507 h p141
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n143 : ¬ e143 x := fun p143 => c5508 h p143
  let n103 : ¬ e103 x := fun p103 => c5499 h p103
  let n268 : ¬ e268 x := fun p268 => c5525 h p268
  let n159 : ¬ e159 x := fun p159 => c5514 h p159
  let n280 : ¬ e280 x := fun p280 => c5529 h p280
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c5596 {x : ℕ → ℤ} (h : OddEvenBad x) : False :=
  let p142 : e142 x := Classical.byContradiction fun n142 => c5585 h n142
  let p271 : e271 x := Classical.byContradiction fun n271 => c5586 h n271
  c1559 h p142 p271

theorem impossible (x : ℕ → ℤ) : ¬OddEvenBad x := fun h => c5596 h

#print axioms impossible

end Erdos789.Ten
