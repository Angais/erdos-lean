import ErdosNotes.P789.Ten.Deduce12

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c5348 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e42 x) → (¬ e135 x) → (¬ e159 x) → (¬ e79 x) → e117 x → False :=
  fun p315 n42 n135 n159 n79 p117 =>
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n39 : ¬ e39 x := fun p39 => c210 h p39 p315
  let n43 : ¬ e43 x := fun p43 => c329 h p43 p315
  c4069 h p315 n39 n159 n43 n79 n157 n135 n76 n42

theorem c5349 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e173 x) → (¬ e304 x) → (¬ e64 x) → (¬ e303 x) → (¬ e309 x) → (¬ e121 x) → (¬ e175 x) → (¬ e123 x) → (¬ e155 x) → (¬ e151 x) → (¬ e137 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n307 n173 n304 n64 n303 n309 n121 n175 n123 n155 n151 n137 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n315 : ¬ e315 x := fun p315 => c5348 h p315 n42 n135 n159 n79 p117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p63 : e63 x := Classical.byContradiction fun n63 => c4722 h n304 n155 n316 n173 n153 n235 n175 n307 n303 n64 n240 n315 n159 n151 n135 p117 n63 n308
  c5347 h p63 n316 n307 n173 n304 n64 n303 n309 n175 n155 n151 n137 n159 n153 n308 p117

theorem c5350 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e64 x) → (¬ e235 x) → (¬ e240 x) → (¬ e42 x) → (¬ e155 x) → (¬ e151 x) → (¬ e159 x) → (¬ e153 x) → (¬ e79 x) → e117 x → False :=
  fun p307 n64 n235 n240 n42 n155 n151 n159 n153 n79 p117 =>
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n39 : ¬ e39 x := fun p39 => c208 h p39 p307
  let n236 : ¬ e236 x := fun p236 => c2126 h p236 p307
  let n238 : ¬ e238 x := fun p238 => c2135 h p238 p307
  let p63 : e63 x := Classical.byContradiction fun n63 => c4731 h p307 n64 n235 n240 n159 n151 n39 n135 p117 n63 n42 n79
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c2512 h p63 p117 p237

theorem c5351 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e240 x) → (¬ e42 x) → (¬ e135 x) → (¬ e159 x) → (¬ e79 x) → e117 x → False :=
  fun p173 n240 n42 n135 n159 n79 p117 =>
  let n39 : ¬ e39 x := fun p39 => c197 h p39 p173
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n43 : ¬ e43 x := fun p43 => c319 h p43 p173
  c4746 h p173 n40 n240 n43 n159 n39 n135 p117 n42 n79

theorem c5352 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e303 x) → (¬ e309 x) → (¬ e121 x) → (¬ e175 x) → (¬ e123 x) → (¬ e155 x) → (¬ e151 x) → (¬ e137 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n64 n303 n309 n121 n175 n123 n155 n151 n137 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n315 : ¬ e315 x := fun p315 => c5348 h p315 n42 n135 n159 n79 p117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n173 : ¬ e173 x := fun p173 => c5351 h p173 n240 n42 n135 n159 n79 p117
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n307 : ¬ e307 x := fun p307 => c5350 h p307 n64 n235 n240 n42 n155 n151 n159 n153 n79 p117
  let p304 : e304 x := Classical.byContradiction fun n304 => c5349 h n307 n173 n304 n64 n303 n309 n121 n175 n123 n155 n151 n137 n159 n153 n308 p117
  let n43 : ¬ e43 x := fun p43 => c3802 h p304 p43 n123 n121 n308
  let n39 : ¬ e39 x := fun p39 => c4235 h p304 n123 p39 n307 n175 n309 n137 n135 n308
  let p63 : e63 x := Classical.byContradiction fun n63 => c4737 h n64 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n177 : ¬ e177 x := fun p177 => c4736 h p177 n240 n43 n159 n39 n135 p117 n42 n79
  let n237 : ¬ e237 x := fun p237 => c2512 h p63 p117 p237
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n236 : ¬ e236 x := fun p236 => c1921 h p179 p236
  let n238 : ¬ e238 x := fun p238 => c1922 h p179 p238
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c5353 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → (¬ e309 x) → (¬ e121 x) → (¬ e123 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → e117 x → False :=
  fun p64 n309 n121 n123 n151 n137 n135 n308 p117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n43 : ¬ e43 x := fun p43 => c302 h p43 p64
  let n63 : ¬ e63 x := fun p63 => c544 h p63 p64
  c4752 h n123 n121 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308

theorem c5354 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e309 x) → (¬ e121 x) → (¬ e175 x) → (¬ e123 x) → (¬ e143 x) → (¬ e155 x) → (¬ e151 x) → (¬ e137 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n309 n121 n175 n123 n143 n155 n151 n137 n141 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n319 : ¬ e319 x := fun p319 => c1142 h p117 p319
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n315 : ¬ e315 x := fun p315 => c5348 h p315 n42 n135 n159 n79 p117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n173 : ¬ e173 x := fun p173 => c5351 h p173 n240 n42 n135 n159 n79 p117
  let n64 : ¬ e64 x := fun p64 => c5353 h p64 n309 n121 n123 n151 n137 n135 n308 p117
  let n307 : ¬ e307 x := fun p307 => c5350 h p307 n64 n235 n240 n42 n155 n151 n159 n153 n79 p117
  let p303 : e303 x := Classical.byContradiction fun n303 => c5352 h n64 n303 n309 n121 n175 n123 n155 n151 n137 n159 n153 n308 p117
  c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157

theorem c5357 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e42 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e159 x) → (¬ e79 x) → e117 x → False :=
  fun p121 n42 n151 n137 n135 n159 n79 p117 =>
  let n80 : ¬ e80 x := fun p80 => c746 h p80 p117
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n74 : ¬ e74 x := fun p74 => c678 h p74 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n56 : ¬ e56 x := fun p56 => c483 h p56 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n30 : ¬ e30 x := fun p30 => c138 h p30 p121
  let n39 : ¬ e39 x := fun p39 => c190 h p39 p121
  let n40 : ¬ e40 x := fun p40 => c227 h p40 p121
  let n43 : ¬ e43 x := fun p43 => c308 h p43 p121
  let n44 : ¬ e44 x := fun p44 => c340 h p44 p121
  let n240 : ¬ e240 x := fun p240 => c1206 h p121 p240
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let p64 : e64 x := Classical.byContradiction fun n64 => c4730 h p121 n64 n235 n240 n43 n159 n151 n39 n135 p117 n42 n79
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n63 : ¬ e63 x := fun p63 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n53 : ¬ e53 x := fun p53 => c2498 h p53 p64 p117
  let n59 : ¬ e59 x := fun p59 => c2501 h p59 p64 p117
  let p71 : e71 x := Classical.byContradiction fun n71 => c4751 h p121 n71 n30 n53 p64 n39 n109 n74 n73 n72 n70 n69 n56 n55 n54 n52 n63 n42
  let p77 : e77 x := Classical.byContradiction fun n77 => c4739 h n77 n59 n53 n62 n50 n49 n48 n46 n45 n44 n40 n43 n39 n80 n78 n76 n75 n61 n60 n58 n57 n56 n55 n54 n52 n42 n79
  c636 h p71 p77

theorem c5358 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e309 x) → (¬ e143 x) → (¬ e155 x) → (¬ e151 x) → (¬ e137 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n123 n309 n143 n155 n151 n137 n141 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n315 : ¬ e315 x := fun p315 => c5348 h p315 n42 n135 n159 n79 p117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n121 : ¬ e121 x := fun p121 => c5357 h p121 n42 n151 n137 n135 n159 n79 p117
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let p175 : e175 x := Classical.byContradiction fun n175 => c5354 h n309 n121 n175 n123 n143 n155 n151 n137 n141 n159 n153 n308 p117
  let n64 : ¬ e64 x := fun p64 => c5353 h p64 n309 n121 n123 n151 n137 n135 n308 p117
  let n236 : ¬ e236 x := fun p236 => c1875 h p175 p236
  let n238 : ¬ e238 x := fun p238 => c1876 h p175 p238
  let p63 : e63 x := Classical.byContradiction fun n63 => c4728 h p175 n64 n235 n240 n159 n151 p117 n63 n79
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c2512 h p63 p117 p237

theorem c5359 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → e123 x → (¬ e235 x) → (¬ e240 x) → (¬ e155 x) → (¬ e151 x) → (¬ e159 x) → (¬ e153 x) → (¬ e79 x) → e117 x → False :=
  fun n64 p123 n235 n240 n155 n151 n159 n153 n79 p117 =>
  let n238 : ¬ e238 x := fun p238 => c1235 h p123 p238
  let n236 : ¬ e236 x := fun p236 => c1234 h p123 p236
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let p63 : e63 x := Classical.byContradiction fun n63 => c4732 h n153 p123 n64 n235 n240 n159 n151 p117 n63 n79
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c2512 h p63 p117 p237

theorem c5360 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e309 x) → (¬ e143 x) → (¬ e155 x) → (¬ e151 x) → (¬ e137 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n309 n143 n155 n151 n137 n141 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n315 : ¬ e315 x := fun p315 => c5348 h p315 n42 n135 n159 n79 p117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let p123 : e123 x := Classical.byContradiction fun n123 => c5358 h n123 n309 n143 n155 n151 n137 n141 n159 n153 n308 p117
  let n43 : ¬ e43 x := fun p43 => c309 h p43 p123
  let n66 : ¬ e66 x := fun p66 => c567 h p66 p123
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n152 : ¬ e152 x := fun p152 => c1220 h p123 p152
  let n156 : ¬ e156 x := fun p156 => c1222 h p123 p156
  let n160 : ¬ e160 x := fun p160 => c1224 h p123 p160
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n232 : ¬ e232 x := fun p232 => c1233 h p123 p232
  let p64 : e64 x := Classical.byContradiction fun n64 => c5359 h n64 p123 n235 n240 n155 n151 n159 n153 n79 p117
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n63 : ¬ e63 x := fun p63 => c544 h p63 p64
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let p144 : e144 x := Classical.byContradiction fun n144 => c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  c1586 h p144 p154

theorem c5361 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e137 x) → (¬ e159 x) → (¬ e79 x) → e117 x → False :=
  fun p309 n137 n159 n79 p117 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n46 : ¬ e46 x := fun p46 => c379 h p46 p309
  let n145 : ¬ e145 x := fun p145 => c1611 h p145 p309
  let n147 : ¬ e147 x := fun p147 => c1627 h p147 p309
  let n233 : ¬ e233 x := fun p233 => c2122 h p233 p309
  let n240 : ¬ e240 x := fun p240 => c2139 h p240 p309
  c4479 h p309 n137 n233 n159 n240 n239 n147 n145 n61 n58 n46 n79 n76 n157

theorem c5362 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → (¬ e151 x) → (¬ e137 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n155 n151 n137 n141 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n121 : ¬ e121 x := fun p121 => c5357 h p121 n42 n151 n137 n135 n159 n79 p117
  let p143 : e143 x := Classical.byContradiction fun n143 => c5360 h n309 n143 n155 n151 n137 n141 n159 n153 n308 p117
  let n123 : ¬ e123 x := fun p123 => c1217 h p123 p143
  let n175 : ¬ e175 x := fun p175 => c1572 h p143 p175
  let n303 : ¬ e303 x := fun p303 => c1578 h p143 p303
  let n64 : ¬ e64 x := fun p64 => c5353 h p64 n309 n121 n123 n151 n137 n135 n308 p117
  c5352 h n64 n303 n309 n121 n175 n123 n155 n151 n137 n159 n153 n308 p117

theorem c5363 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e137 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n151 n137 n141 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n315 : ¬ e315 x := fun p315 => c5348 h p315 n42 n135 n159 n79 p117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n173 : ¬ e173 x := fun p173 => c5351 h p173 n240 n42 n135 n159 n79 p117
  let p155 : e155 x := Classical.byContradiction fun n155 => c5362 h n155 n151 n137 n141 n159 n153 n308 p117
  let n123 : ¬ e123 x := fun p123 => c1221 h p123 p155
  let n175 : ¬ e175 x := fun p175 => c1729 h p155 p175
  let n177 : ¬ e177 x := fun p177 => c1730 h p155 p177
  let n189 : ¬ e189 x := fun p189 => c1735 h p155 p189
  c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308

theorem c5364 {x : ℕ → ℤ} (h : OddEvenBad x) : e256 x → (¬ e253 x) → e183 x → (¬ e199 x) → e302 x → e151 x → (¬ e137 x) → (¬ e159 x) → (¬ e79 x) → e117 x → False :=
  fun p256 n253 p183 n199 p302 p151 n137 n159 n79 p117 =>
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n245 : ¬ e245 x := fun p245 => c1668 h p151 p245
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n246 : ¬ e246 x := fun p246 => c2147 h p246 p256
  let n250 : ¬ e250 x := fun p250 => c2151 h p250 p256
  let n10 : ¬ e10 x := fun p10 => c2286 h p10 p151 p256
  let n13 : ¬ e13 x := fun p13 => c2342 h p13 p151 p256
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n37 : ¬ e37 x := fun p37 => c2300 h p11 p37 p302
  let p34 : e34 x := Classical.byContradiction fun n34 => c54 h n34 n169 n245 n37 n171 n246 n58 n185 n253 n61 n187 n254 n70 n193 n257 n73 n195 n258
  let n46 : ¬ e46 x := fun p46 => c162 h p34 p46
  let n49 : ¬ e49 x := fun p49 => c163 h p34 p49
  c3922 h p183 n199 n250 n249 n179 n177 n159 n79 n309 n49 n137 p302 n157 n76 n46

theorem c5365 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e137 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n137 n141 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n319 : ¬ e319 x := fun p319 => c1142 h p117 p319
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let p151 : e151 x := Classical.byContradiction fun n151 => c5363 h n151 n137 n141 n159 n153 n308 p117
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n178 : ¬ e178 x := fun p178 => c1659 h p151 p178
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n307 : ¬ e307 x := fun p307 => c1685 h p151 p307
  let n143 : ¬ e143 x := fun p143 => c3787 h p151 p143 n135 n157 n159 n308
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  let n313 : ¬ e313 x := fun p313 => c3731 h p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308
  let p183 : e183 x := Classical.byContradiction fun n183 => c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n186 : ¬ e186 x := fun p186 => c1968 h p183 p186
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n188 : ¬ e188 x := fun p188 => c1970 h p183 p188
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n200 : ¬ e200 x := fun p200 => c1975 h p183 p200
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let n198 : ¬ e198 x := fun p198 => c1602 h p145 p198
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n259 : ¬ e259 x := fun p259 => c1608 h p145 p259
  let n256 : ¬ e256 x := fun p256 => c5364 h p256 n253 p183 n199 p302 p151 n137 n159 n79 p117
  let p64 : e64 x := Classical.byContradiction fun n64 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let p180 : e180 x := Classical.byContradiction fun n180 => c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200
  let p250 : e250 x := Classical.byContradiction fun n250 => c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260
  let p13 : e13 x := Classical.byContradiction fun n13 => c4905 h p180 n13 p151
  c2341 h p13 p151 p250

theorem c5366 {x : ℕ → ℤ} (h : OddEvenBad x) : e137 x → (¬ e135 x) → (¬ e79 x) → e117 x → False :=
  fun p137 n135 n79 p117 =>
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  c4754 h p137 n135 p117 n42 n79

theorem c5367 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e151 x) → (¬ e317 x) → (¬ e315 x) → (¬ e193 x) → (¬ e189 x) → (¬ e155 x) → (¬ e159 x) → (¬ e153 x) → e117 x → False :=
  fun p175 n151 n317 n315 n193 n189 n155 n159 n153 p117 =>
  let n319 : ¬ e319 x := fun p319 => c1142 h p117 p319
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n199 : ¬ e199 x := fun p199 => c1871 h p175 p199
  let n316 : ¬ e316 x := fun p316 => c1890 h p175 p316
  let n318 : ¬ e318 x := fun p318 => c1891 h p175 p318
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c5368 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e151 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n123 n151 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n137 : ¬ e137 x := fun p137 => c5366 h p137 n135 n79 p117
  let p141 : e141 x := Classical.byContradiction fun n141 => c5365 h n137 n141 n159 n153 n308 p117
  let n155 : ¬ e155 x := fun p155 => c1516 h p141 p155
  let n189 : ¬ e189 x := fun p189 => c1528 h p141 p189
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n315 : ¬ e315 x := fun p315 => c1552 h p141 p315
  let n317 : ¬ e317 x := fun p317 => c1553 h p141 p317
  let n175 : ¬ e175 x := fun p175 => c5367 h p175 n151 n317 n315 n193 n189 n155 n159 n153 p117
  let n303 : ¬ e303 x := fun p303 => c1549 h p141 p303
  let n121 : ¬ e121 x := fun p121 => c1195 h p121 p141
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n64 : ¬ e64 x := fun p64 => c5353 h p64 n309 n121 n123 n151 n137 n135 n308 p117
  c5352 h n64 n303 n309 n121 n175 n123 n155 n151 n137 n159 n153 n308 p117

theorem c5369 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n151 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n137 : ¬ e137 x := fun p137 => c5366 h p137 n135 n79 p117
  let p141 : e141 x := Classical.byContradiction fun n141 => c5365 h n137 n141 n159 n153 n308 p117
  let n240 : ¬ e240 x := fun p240 => c1537 h p141 p240
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n155 : ¬ e155 x := fun p155 => c1516 h p141 p155
  let p123 : e123 x := Classical.byContradiction fun n123 => c5368 h n123 n151 n159 n153 n308 p117
  let n160 : ¬ e160 x := fun p160 => c1224 h p123 p160
  let p64 : e64 x := Classical.byContradiction fun n64 => c5359 h n64 p123 n235 n240 n155 n151 n159 n153 n79 p117
  c4743 h p141 n160 p64 n240 n159 n137 p117 n79

theorem c5370 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n319 : ¬ e319 x := fun p319 => c1142 h p117 p319
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n137 : ¬ e137 x := fun p137 => c5366 h p137 n135 n79 p117
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let p141 : e141 x := Classical.byContradiction fun n141 => c5365 h n137 n141 n159 n153 n308 p117
  let n121 : ¬ e121 x := fun p121 => c1195 h p121 p141
  let n125 : ¬ e125 x := fun p125 => c1249 h p125 p141
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n155 : ¬ e155 x := fun p155 => c1516 h p141 p155
  let n165 : ¬ e165 x := fun p165 => c1520 h p141 p165
  let n169 : ¬ e169 x := fun p169 => c1521 h p141 p169
  let n173 : ¬ e173 x := fun p173 => c1522 h p141 p173
  let n177 : ¬ e177 x := fun p177 => c1524 h p141 p177
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n189 : ¬ e189 x := fun p189 => c1528 h p141 p189
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n259 : ¬ e259 x := fun p259 => c1540 h p141 p259
  let n303 : ¬ e303 x := fun p303 => c1549 h p141 p303
  let n307 : ¬ e307 x := fun p307 => c1550 h p141 p307
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  let p151 : e151 x := Classical.byContradiction fun n151 => c5369 h n151 n159 n153 n308 p117
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n243 : ¬ e243 x := fun p243 => c1667 h p151 p243
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n64 : ¬ e64 x := fun p64 => c4885 h p64 p141 n76 n157 p151 n137 n79
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n260 : ¬ e260 x := fun p260 => c2677 h p141 p260 p302
  let n183 : ¬ e183 x := fun p183 => c2672 h p141 p183 p302
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n10 : ¬ e10 x := fun p10 => c2286 h p10 p151 p256
  let n13 : ¬ e13 x := fun p13 => c2342 h p13 p151 p256
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n31 : ¬ e31 x := fun p31 => c3331 h p31 n10 p302
  let n43 : ¬ e43 x := fun p43 => c2301 h p11 p43 p302
  let n252 : ¬ e252 x := fun p252 => c2310 h p11 p141 p252
  let p40 : e40 x := Classical.byContradiction fun n40 => c4910 h n40 n70 n252 n43 n31 n195 n199 n260 n258 n183 n259 n257 n251 n197 n193 n181 n55 n52 n76 p151 n79
  let n28 : ¬ e28 x := fun p28 => c119 h p28 p40
  let n244 : ¬ e244 x := fun p244 => c2456 h p40 p151 p244
  c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258

theorem c5371 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → (¬ e308 x) → False :=
  fun p159 n308 =>
  let n135 : ¬ e135 x := fun p135 => c1387 h p135 p159
  let n137 : ¬ e137 x := fun p137 => c1450 h p137 p159
  let n151 : ¬ e151 x := fun p151 => c1646 h p151 p159
  let n309 : ¬ e309 x := fun p309 => c1772 h p159 p309
  c4338 h p159 n309 n137 n151 n135 n308

theorem c5372 {x : ℕ → ℤ} (h : OddEvenBad x) : e146 x → e135 x → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun p146 p135 n137 n308 p117 =>
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n20 : ¬ e20 x := fun p20 => c2397 h p20 p135 p153
  let n18 : ¬ e18 x := fun p18 => c2376 h p18 p135 p153
  let n17 : ¬ e17 x := fun p17 => c2367 h p17 p135 p153
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n218 : ¬ e218 x := fun p218 => c1406 h p135 p218
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n113 : ¬ e113 x := fun p113 => c1087 h p113 p117
  let n101 : ¬ e101 x := fun p101 => c923 h p101 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n233 : ¬ e233 x := fun p233 => c1615 h p146 p233
  let p81 : e81 x := Classical.byContradiction fun n81 => c5342 h p146 n20 n18 n17 p135 n274 n272 n240 n147 n145 n143 n141 n105 n103 n159 n123 n137 n121 n107 n81 n49 n79 p117
  let p46 : e46 x := Classical.byContradiction fun n46 => c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147
  let n28 : ¬ e28 x := fun p28 => c122 h p28 p81
  let n31 : ¬ e31 x := fun p31 => c149 h p31 p81
  let n85 : ¬ e85 x := fun p85 => c757 h p81 p85
  let n87 : ¬ e87 x := fun p87 => c758 h p81 p87
  let n203 : ¬ e203 x := fun p203 => c2490 h p46 p81 p203
  let n211 : ¬ e211 x := fun p211 => c2491 h p46 p117 p211
  let n217 : ¬ e217 x := fun p217 => c2492 h p46 p117 p217
  let n204 : ¬ e204 x := fun p204 => c2496 h p46 p135 p204
  c37 h n28 n85 n203 n31 n87 n204 n52 n101 n211 n55 n103 n212 n70 n113 n217 n73 n115 n218

theorem c5373 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e151 x) → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun p135 n151 n137 n308 p117 =>
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n129 : ¬ e129 x := fun p129 => c1306 h p129 p135
  let n210 : ¬ e210 x := fun p210 => c1402 h p135 p210
  let n216 : ¬ e216 x := fun p216 => c1405 h p135 p216
  let n225 : ¬ e225 x := fun p225 => c1410 h p135 p225
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n146 : ¬ e146 x := fun p146 => c5372 h p146 p135 n137 n308 p117
  let p45 : e45 x := Classical.byContradiction fun n45 => c3357 h p135 n48 n45 n146 n159 n75 p153
  let n34 : ¬ e34 x := fun p34 => c161 h p34 p45
  let n39 : ¬ e39 x := fun p39 => c174 h p39 p45
  let n46 : ¬ e46 x := fun p46 => c361 h p45 p46
  let n89 : ¬ e89 x := fun p89 => c365 h p45 p89
  let n97 : ¬ e97 x := fun p97 => c366 h p45 p97
  let n109 : ¬ e109 x := fun p109 => c367 h p45 p109
  let n205 : ¬ e205 x := fun p205 => c368 h p45 p205
  let n209 : ¬ e209 x := fun p209 => c369 h p45 p209
  let n215 : ¬ e215 x := fun p215 => c370 h p45 p215
  let n206 : ¬ e206 x := fun p206 => c2488 h p45 p135 p206
  let n226 : ¬ e226 x := fun p226 => c2489 h p45 p135 p226
  let p233 : e233 x := Classical.byContradiction fun n233 => c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147
  let n40 : ¬ e40 x := fun p40 => c2450 h p40 p117 p233
  let p81 : e81 x := Classical.byContradiction fun n81 => c5344 h p135 p153 n159 n123 n216 n215 n209 n137 n129 n121 n111 n109 n107 n99 n97 n89 n81 n66 n49 n44 n43 n42 n40 n39 n79 p117
  let n64 : ¬ e64 x := fun p64 => c363 h p45 p64
  let p37 : e37 x := Classical.byContradiction fun n37 => c5343 h n37 n226 n206 n205 n64 n46 n34 n236 n230 n229 n225 n210 n151 n235 n216 n215 n209 n137 n129 n111 n109 n99 n97 n89 n49
  c167 h p37 p81

theorem c5374 {x : ℕ → ℤ} (h : OddEvenBad x) : e136 x → (¬ e304 x) → (¬ e167 x) → (¬ e316 x) → (¬ e191 x) → (¬ e307 x) → (¬ e303 x) → (¬ e175 x) → (¬ e173 x) → (¬ e135 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e308 x) → False :=
  fun p136 n304 n167 n316 n191 n307 n303 n175 n173 n135 n151 n315 n189 n308 =>
  let n125 : ¬ e125 x := fun p125 => c1247 h p125 p136
  let n127 : ¬ e127 x := fun p127 => c1276 h p127 p136
  let n165 : ¬ e165 x := fun p165 => c1434 h p136 p165
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5375 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → (¬ e307 x) → (¬ e109 x) → (¬ e175 x) → (¬ e173 x) → (¬ e135 x) → (¬ e151 x) → (¬ e309 x) → (¬ e137 x) → (¬ e315 x) → (¬ e308 x) → False :=
  fun p43 n307 n109 n175 n173 n135 n151 n309 n137 n315 n308 =>
  let n127 : ¬ e127 x := fun p127 => c311 h p43 p127
  let n302 : ¬ e302 x := fun p302 => c4990 h p43 n127 p302 n175 n109 n151 n135 n308
  c5053 h p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308

theorem c5376 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e43 x) → (¬ e307 x) → (¬ e39 x) → (¬ e303 x) → (¬ e175 x) → (¬ e123 x) → (¬ e151 x) → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun n304 n43 n307 n39 n303 n175 n123 n151 n137 n308 p117 =>
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5373 h p135 n151 n137 n308 p117
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n121 : ¬ e121 x := fun p121 => c5357 h p121 n42 n151 n137 n135 n159 n79 p117
  let n64 : ¬ e64 x := fun p64 => c5353 h p64 n309 n121 n123 n151 n137 n135 n308 p117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n173 : ¬ e173 x := fun p173 => c5351 h p173 n240 n42 n135 n159 n79 p117
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n167 : ¬ e167 x := fun p167 => c4455 h p167 n191 n64 p153 n79 n76
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n228 : ¬ e228 x := fun p228 => c4451 h p228 n123 n304 n173 n309 n175 n307 n137 p153 n303 n121 n151 n135 n308
  let n136 : ¬ e136 x := fun p136 => c5374 h p136 n304 n167 n316 n191 n307 n303 n175 n173 n135 n151 n315 n189 n308
  let p40 : e40 x := Classical.byContradiction fun n40 => c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let n165 : ¬ e165 x := fun p165 => c233 h p40 p165
  let n127 : ¬ e127 x := fun p127 => c4502 h p127 p40 n64 n235 n137 n151 n46
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5377 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → e63 x → (¬ e303 x) → (¬ e175 x) → (¬ e123 x) → (¬ e151 x) → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun n307 p63 n303 n175 n123 n151 n137 n308 p117 =>
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n135 : ¬ e135 x := fun p135 => c5373 h p135 n151 n137 n308 p117
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n121 : ¬ e121 x := fun p121 => c5357 h p121 n42 n151 n137 n135 n159 n79 p117
  let n64 : ¬ e64 x := fun p64 => c5353 h p64 n309 n121 n123 n151 n137 n135 n308 p117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n173 : ¬ e173 x := fun p173 => c5351 h p173 n240 n42 n135 n159 n79 p117
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n43 : ¬ e43 x := fun p43 => c5375 h p43 n307 n109 n175 n173 n135 n151 n309 n137 n315 n308
  let n177 : ¬ e177 x := fun p177 => c4736 h p177 n240 n43 n159 n39 n135 p117 n42 n79
  let p304 : e304 x := Classical.byContradiction fun n304 => c5376 h n304 n43 n307 n39 n303 n175 n123 n151 n137 n308 p117
  let n199 : ¬ e199 x := fun p199 => c2706 h p153 p199 p304
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n195 : ¬ e195 x := fun p195 => c1917 h p179 p195
  let n256 : ¬ e256 x := fun p256 => c1924 h p179 p256
  let n258 : ¬ e258 x := fun p258 => c1925 h p179 p258
  let n260 : ¬ e260 x := fun p260 => c1926 h p179 p260
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c5378 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → (¬ e303 x) → (¬ e175 x) → (¬ e123 x) → (¬ e151 x) → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun p63 n303 n175 n123 n151 n137 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n135 : ¬ e135 x := fun p135 => c5373 h p135 n151 n137 n308 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let p307 : e307 x := Classical.byContradiction fun n307 => c5377 h n307 p63 n303 n175 n123 n151 n137 n308 p117
  let n134 : ¬ e134 x := fun p134 => c1372 h p134 p307
  let n136 : ¬ e136 x := fun p136 => c1441 h p136 p307
  let n142 : ¬ e142 x := fun p142 => c1560 h p142 p307
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c5379 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → (¬ e307 x) → (¬ e175 x) → (¬ e173 x) → (¬ e135 x) → (¬ e151 x) → (¬ e309 x) → (¬ e137 x) → (¬ e315 x) → (¬ e308 x) → False :=
  fun p43 n307 n175 n173 n135 n151 n309 n137 n315 n308 =>
  let n109 : ¬ e109 x := fun p109 => c307 h p43 p109
  let n127 : ¬ e127 x := fun p127 => c311 h p43 p127
  let n302 : ¬ e302 x := fun p302 => c4990 h p43 n127 p302 n175 n109 n151 n135 n308
  c5053 h p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308

theorem c5380 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e307 x) → (¬ e308 x) → (¬ e123 x) → (¬ e121 x) → (¬ e42 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → e117 x → (¬ e64 x) → (¬ e63 x) → False :=
  fun n43 n307 n308 n123 n121 n42 n151 n137 n135 n309 p117 n64 n63 =>
  let p177 : e177 x := Classical.byContradiction fun n177 => c4735 h n177 n123 n307 n121 n64 n43 n151 n137 n135 n309 p117 n63 n42 n308
  let p39 : e39 x := Classical.byContradiction fun n39 => c4752 h n123 n121 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  c198 h p39 p177

theorem c5381 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e63 x) → (¬ e175 x) → (¬ e123 x) → (¬ e151 x) → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun n307 n63 n175 n123 n151 n137 n308 p117 =>
  let n135 : ¬ e135 x := fun p135 => c5373 h p135 n151 n137 n308 p117
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n121 : ¬ e121 x := fun p121 => c5357 h p121 n42 n151 n137 n135 n159 n79 p117
  let n64 : ¬ e64 x := fun p64 => c5353 h p64 n309 n121 n123 n151 n137 n135 n308 p117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n173 : ¬ e173 x := fun p173 => c5351 h p173 n240 n42 n135 n159 n79 p117
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n43 : ¬ e43 x := fun p43 => c5379 h p43 n307 n175 n173 n135 n151 n309 n137 n315 n308
  c5380 h n43 n307 n308 n123 n121 n42 n151 n137 n135 n309 p117 n64 n63

theorem c5382 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e175 x) → (¬ e123 x) → (¬ e151 x) → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun n63 n175 n123 n151 n137 n308 p117 =>
  let n135 : ¬ e135 x := fun p135 => c5373 h p135 n151 n137 n308 p117
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n121 : ¬ e121 x := fun p121 => c5357 h p121 n42 n151 n137 n135 n159 n79 p117
  let n64 : ¬ e64 x := fun p64 => c5353 h p64 n309 n121 n123 n151 n137 n135 n308 p117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let p307 : e307 x := Classical.byContradiction fun n307 => c5381 h n307 n63 n175 n123 n151 n137 n308 p117
  let n39 : ¬ e39 x := fun p39 => c208 h p39 p307
  c4731 h p307 n64 n235 n240 n159 n151 n39 n135 p117 n63 n42 n79

theorem c5383 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e123 x) → (¬ e151 x) → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun n175 n123 n151 n137 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n135 : ¬ e135 x := fun p135 => c5373 h p135 n151 n137 n308 p117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n173 : ¬ e173 x := fun p173 => c5351 h p173 n240 n42 n135 n159 n79 p117
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let p63 : e63 x := Classical.byContradiction fun n63 => c5382 h n63 n175 n123 n151 n137 n308 p117
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let p303 : e303 x := Classical.byContradiction fun n303 => c5378 h p63 n303 n175 n123 n151 n137 n308 p117
  let n40 : ¬ e40 x := fun p40 => c243 h p40 p303
  let n43 : ¬ e43 x := fun p43 => c326 h p43 p303
  let n228 : ¬ e228 x := fun p228 => c2108 h p228 p303
  let p307 : e307 x := Classical.byContradiction fun n307 => c4981 h p153 p303 n173 n307 n175 n157 n159 n135 n308
  let p136 : e136 x := Classical.byContradiction fun n136 => c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79
  c1441 h p136 p307

theorem c5384 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e151 x) → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun n123 n151 n137 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n135 : ¬ e135 x := fun p135 => c5373 h p135 n151 n137 n308 p117
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n121 : ¬ e121 x := fun p121 => c5357 h p121 n42 n151 n137 n135 n159 n79 p117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n64 : ¬ e64 x := fun p64 => c5353 h p64 n309 n121 n123 n151 n137 n135 n308 p117
  let p175 : e175 x := Classical.byContradiction fun n175 => c5383 h n175 n123 n151 n137 n308 p117
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n199 : ¬ e199 x := fun p199 => c1871 h p175 p199
  let n256 : ¬ e256 x := fun p256 => c1878 h p175 p256
  let n258 : ¬ e258 x := fun p258 => c1879 h p175 p258
  let n260 : ¬ e260 x := fun p260 => c1880 h p175 p260
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c5385 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → (¬ e64 x) → e123 x → (¬ e151 x) → (¬ e137 x) → (¬ e235 x) → False :=
  fun p40 n64 p123 n151 n137 n235 =>
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  c4464 h p40 p123 n64 n137 n235 n151 n46

theorem c5386 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e151 x) → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun n64 n151 n137 n308 p117 =>
  let p123 : e123 x := Classical.byContradiction fun n123 => c5384 h n123 n151 n137 n308 p117
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n43 : ¬ e43 x := fun p43 => c309 h p43 p123
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let n135 : ¬ e135 x := fun p135 => c5373 h p135 n151 n137 n308 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n93 : ¬ e93 x := fun p93 => c5345 h p93 n308 p117
  let n40 : ¬ e40 x := fun p40 => c5385 h p40 n64 p123 n151 n137 n235
  let p39 : e39 x := Classical.byContradiction fun n39 => c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79
  let n28 : ¬ e28 x := fun p28 => c118 h p28 p39
  let n85 : ¬ e85 x := fun p85 => c182 h p39 p85
  let n109 : ¬ e109 x := fun p109 => c188 h p39 p109
  let n203 : ¬ e203 x := fun p203 => c200 h p39 p203
  let n207 : ¬ e207 x := fun p207 => c201 h p39 p207
  let n215 : ¬ e215 x := fun p215 => c202 h p39 p215
  c4702 h p123 n43 n215 n207 n203 n93 n85 n64 n40 n28 n109

theorem c5387 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e137 x) → (¬ e308 x) → e117 x → False :=
  fun n151 n137 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n309 : ¬ e309 x := fun p309 => c5361 h p309 n137 n159 n79 p117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n135 : ¬ e135 x := fun p135 => c5373 h p135 n151 n137 n308 p117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let p123 : e123 x := Classical.byContradiction fun n123 => c5384 h n123 n151 n137 n308 p117
  let n43 : ¬ e43 x := fun p43 => c309 h p43 p123
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let p64 : e64 x := Classical.byContradiction fun n64 => c5386 h n64 n151 n137 n308 p117
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79

theorem c5388 {x : ℕ → ℤ} (h : OddEvenBad x) : e151 x → e153 x → (¬ e308 x) → (¬ e157 x) → False :=
  fun p151 p153 n308 n157 =>
  let n135 : ¬ e135 x := fun p135 => c1383 h p135 p151
  c4887 h p153 n157 p151 n135 n308

theorem c5389 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → e117 x → False :=
  fun n308 p117 =>
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5370 h n159 n153 n308 p117
  let n151 : ¬ e151 x := fun p151 => c5388 h p151 p153 n308 n157
  let p137 : e137 x := Classical.byContradiction fun n137 => c5387 h n151 n137 n308 p117
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  let n135 : ¬ e135 x := fun p135 => c1373 h p135 p137
  c4754 h p137 n135 p117 n42 n79

theorem c5390 {x : ℕ → ℤ} (h : OddEvenBad x) : e146 x → e135 x → (¬ e137 x) → e117 x → False :=
  fun p146 p135 n137 p117 =>
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let p153 : e153 x := Classical.byContradiction fun n153 => c5346 h p135 n159 n153 n79 p117
  let n20 : ¬ e20 x := fun p20 => c2397 h p20 p135 p153
  let n18 : ¬ e18 x := fun p18 => c2376 h p18 p135 p153
  let n17 : ¬ e17 x := fun p17 => c2367 h p17 p135 p153
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n274 : ¬ e274 x := fun p274 => c1423 h p135 p274
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n218 : ¬ e218 x := fun p218 => c1406 h p135 p218
  let n212 : ¬ e212 x := fun p212 => c1403 h p135 p212
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let p308 : e308 x := Classical.byContradiction fun n308 => c5389 h n308 p117
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n113 : ¬ e113 x := fun p113 => c1087 h p113 p117
  let n101 : ¬ e101 x := fun p101 => c923 h p101 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n233 : ¬ e233 x := fun p233 => c1615 h p146 p233
  let p81 : e81 x := Classical.byContradiction fun n81 => c5342 h p146 n20 n18 n17 p135 n274 n272 n240 n147 n145 n143 n141 n105 n103 n159 n123 n137 n121 n107 n81 n49 n79 p117
  let p46 : e46 x := Classical.byContradiction fun n46 => c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147
  let n28 : ¬ e28 x := fun p28 => c122 h p28 p81
  let n31 : ¬ e31 x := fun p31 => c149 h p31 p81
  let n203 : ¬ e203 x := fun p203 => c2490 h p46 p81 p203
  let n211 : ¬ e211 x := fun p211 => c2491 h p46 p117 p211
  let n217 : ¬ e217 x := fun p217 => c2492 h p46 p117 p217
  let n204 : ¬ e204 x := fun p204 => c2496 h p46 p135 p204
  c37 h n28 n85 n203 n31 n87 n204 n52 n101 n211 n55 n103 n212 n70 n113 n217 n73 n115 n218

theorem c5391 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e137 x) → e117 x → False :=
  fun p135 n137 p117 =>
  let p308 : e308 x := Classical.byContradiction fun n308 => c5389 h n308 p117
  let n109 : ¬ e109 x := fun p109 => c3067 h p109 p308
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n129 : ¬ e129 x := fun p129 => c1306 h p129 p135
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n210 : ¬ e210 x := fun p210 => c1402 h p135 p210
  let n216 : ¬ e216 x := fun p216 => c1405 h p135 p216
  let n225 : ¬ e225 x := fun p225 => c1410 h p135 p225
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let p153 : e153 x := Classical.byContradiction fun n153 => c5346 h p135 n159 n153 n79 p117
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n146 : ¬ e146 x := fun p146 => c5390 h p146 p135 n137 p117
  let p45 : e45 x := Classical.byContradiction fun n45 => c3357 h p135 n48 n45 n146 n159 n75 p153
  let n34 : ¬ e34 x := fun p34 => c161 h p34 p45
  let n39 : ¬ e39 x := fun p39 => c174 h p39 p45
  let n46 : ¬ e46 x := fun p46 => c361 h p45 p46
  let n89 : ¬ e89 x := fun p89 => c365 h p45 p89
  let n97 : ¬ e97 x := fun p97 => c366 h p45 p97
  let n205 : ¬ e205 x := fun p205 => c368 h p45 p205
  let n209 : ¬ e209 x := fun p209 => c369 h p45 p209
  let n215 : ¬ e215 x := fun p215 => c370 h p45 p215
  let n206 : ¬ e206 x := fun p206 => c2488 h p45 p135 p206
  let n226 : ¬ e226 x := fun p226 => c2489 h p45 p135 p226
  let p233 : e233 x := Classical.byContradiction fun n233 => c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147
  let n40 : ¬ e40 x := fun p40 => c2450 h p40 p117 p233
  let p81 : e81 x := Classical.byContradiction fun n81 => c5344 h p135 p153 n159 n123 n216 n215 n209 n137 n129 n121 n111 n109 n107 n99 n97 n89 n81 n66 n49 n44 n43 n42 n40 n39 n79 p117
  let n64 : ¬ e64 x := fun p64 => c363 h p45 p64
  let p37 : e37 x := Classical.byContradiction fun n37 => c5343 h n37 n226 n206 n205 n64 n46 n34 n236 n230 n229 n225 n210 n151 n235 n216 n215 n209 n137 n129 n111 n109 n99 n97 n89 n49
  c167 h p37 p81

theorem c5392 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → e117 x → False :=
  fun p93 p117 =>
  let p308 : e308 x := Classical.byContradiction fun n308 => c5389 h n308 p117
  let n183 : ¬ e183 x := fun p183 => c2659 h p117 p183 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n113 : ¬ e113 x := fun p113 => c1087 h p113 p117
  let n101 : ¬ e101 x := fun p101 => c923 h p101 p117
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n115 : ¬ e115 x := fun p115 => c798 h p93 p115
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5309 h n153 n183 p93 n157 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n181 : ¬ e181 x := fun p181 => c2697 h p153 p181 p308
  let n185 : ¬ e185 x := fun p185 => c2700 h p153 p185 p308
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n311 : ¬ e311 x := fun p311 => c2709 h p153 p308 p311
  let n195 : ¬ e195 x := fun p195 => c5295 h p195 n183 n141 n147 p13 n121 p308
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  let p293 : e293 x := Classical.byContradiction fun n293 => c3408 h n183 p13 n293 n121 n81 p308 p153
  let p298 : e298 x := Classical.byContradiction fun n298 => c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298
  let n313 : ¬ e313 x := fun p313 => c2201 h p293 p313
  let n187 : ¬ e187 x := fun p187 => c2016 h p187 p298
  c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141

theorem c5393 {x : ℕ → ℤ} (h : OddEvenBad x) : e117 x → False :=
  fun p117 =>
  let p308 : e308 x := Classical.byContradiction fun n308 => c5389 h n308 p117
  let n93 : ¬ e93 x := fun p93 => c5392 h p93 p117
  let p135 : e135 x := Classical.byContradiction fun n135 => c5280 h n93 n135 p308
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  c5391 h p135 n137 p117

theorem c5394 {x : ℕ → ℤ} (h : OddEvenBad x) : e1 x → False :=
  fun p1 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  c5310 h n117 p1

theorem c5396 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e40 x) → (¬ e102 x) → (¬ e39 x) → e157 x → e135 x → False :=
  fun n93 n40 n102 n39 p157 p135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n212 : ¬ e212 x := fun p212 => c1403 h p135 p212
  let n208 : ¬ e208 x := fun p208 => c1401 h p135 p208
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n104 : ¬ e104 x := fun p104 => c1000 h p104 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n96 : ¬ e96 x := fun p96 => c887 h p96 p135
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n41 : ¬ e41 x := fun p41 => c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c5397 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → (¬ e40 x) → e63 x → (¬ e39 x) → e157 x → (¬ e64 x) → (¬ e141 x) → (¬ e153 x) → e135 x → False :=
  fun p46 n40 p63 n39 p157 n64 n141 n153 p135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let p93 : e93 x := Classical.byContradiction fun n93 => c5396 h n93 n40 n102 n39 p157 p135
  let n312 : ¬ e312 x := fun p312 => c5225 h p312 p93
  let n317 : ¬ e317 x := fun p317 => c2616 h p93 p157 p317
  let n311 : ¬ e311 x := fun p311 => c2615 h p93 p157 p311
  let n301 : ¬ e301 x := fun p301 => c819 h p93 p301
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n85 : ¬ e85 x := fun p85 => c768 h p85 p93
  let n168 : ¬ e168 x := fun p168 => c2514 h p63 p135 p168
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let n257 : ¬ e257 x := fun p257 => c2518 h p63 p157 p257
  let n194 : ¬ e194 x := fun p194 => c2517 h p63 p157 p194
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n19 : ¬ e19 x := fun p19 => c2389 h p19 p135 p157
  let n18 : ¬ e18 x := fun p18 => c2377 h p18 p135 p157
  let n17 : ¬ e17 x := fun p17 => c2368 h p17 p135 p157
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n303 : ¬ e303 x := fun p303 => c1432 h p135 p303
  let n289 : ¬ e289 x := fun p289 => c1430 h p135 p289
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n218 : ¬ e218 x := fun p218 => c1406 h p135 p218
  let n216 : ¬ e216 x := fun p216 => c1405 h p135 p216
  let n177 : ¬ e177 x := fun p177 => c1398 h p135 p177
  let n175 : ¬ e175 x := fun p175 => c1397 h p135 p175
  let n174 : ¬ e174 x := fun p174 => c1396 h p135 p174
  let n173 : ¬ e173 x := fun p173 => c1395 h p135 p173
  let n167 : ¬ e167 x := fun p167 => c1393 h p135 p167
  let n165 : ¬ e165 x := fun p165 => c1391 h p135 p165
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n127 : ¬ e127 x := fun p127 => c1275 h p127 p135
  let n125 : ¬ e125 x := fun p125 => c1246 h p125 p135
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n108 : ¬ e108 x := fun p108 => c1040 h p108 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n100 : ¬ e100 x := fun p100 => c920 h p100 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n97 : ¬ e97 x := fun p97 => c373 h p46 p97
  let p118 : e118 x := Classical.byContradiction fun n118 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let p87 : e87 x := Classical.byContradiction fun n87 => c5277 h p93 n119 n79 n77 p157 n109 n85 n87 n117
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p217 : e217 x := Classical.byContradiction fun n217 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let n83 : ¬ e83 x := fun p83 => c762 h p83 p87
  let n29 : ¬ e29 x := fun p29 => c128 h p29 p41
  let n32 : ¬ e32 x := fun p32 => c2438 h p32 p41 p63
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let n31 : ¬ e31 x := fun p31 => c2434 h p31 p41 p63
  let p28 : e28 x := Classical.byContradiction fun n28 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n199 : ¬ e199 x := fun p199 => c5233 h p199 n312 n317 n311 n301 n30 n27 n168 n194 p157 p135
  let n16 : ¬ e16 x := fun p16 => c2355 h p16 p28 p46
  let n195 : ¬ e195 x := fun p195 => c5229 h p195 n199 p28 n39 p157 p135
  let p191 : e191 x := Classical.byContradiction fun n191 => c5232 h n199 n191 p217 n83 p28 n30 n27 p93 n40 n168 n257 n194 n189 n45 n39 n64 p157 p135 n79
  let p20 : e20 x := Classical.byContradiction fun n20 => c6 h n16 n17 n18 n19 n20
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let n318 : ¬ e318 x := fun p318 => c2050 h p191 p318
  let n304 : ¬ e304 x := fun p304 => c2666 h p135 p191 p304
  let n290 : ¬ e290 x := fun p290 => c2618 h p93 p191 p290
  let n294 : ¬ e294 x := fun p294 => c2619 h p93 p191 p294
  let n181 : ¬ e181 x := fun p181 => c2400 h p20 p181 p191
  let n176 : ¬ e176 x := fun p176 => c2422 h p28 p176 p191
  let n183 : ¬ e183 x := fun p183 => c5192 h p183 n105 n294 n290 n300 n289 n199 n179 n107 n99 n97 n177 n299 n197 n119 n117
  let p193 : e193 x := Classical.byContradiction fun n193 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n184 : ¬ e184 x := fun p184 => c1996 h p184 p193
  let n182 : ¬ e182 x := fun p182 => c2423 h p28 p182 p193
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c5398 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → e63 x → (¬ e39 x) → e157 x → (¬ e64 x) → (¬ e141 x) → (¬ e153 x) → e135 x → False :=
  fun n40 p63 n39 p157 n64 n141 n153 p135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n108 : ¬ e108 x := fun p108 => c1040 h p108 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n100 : ¬ e100 x := fun p100 => c920 h p100 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n50 : ¬ e50 x := fun p50 => c398 h p50 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let p93 : e93 x := Classical.byContradiction fun n93 => c5396 h n93 n40 n102 n39 p157 p135
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n46 : ¬ e46 x := fun p46 => c5397 h p46 n40 p63 n39 p157 n64 n141 n153 p135
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let p118 : e118 x := Classical.byContradiction fun n118 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  let p77 : e77 x := Classical.byContradiction fun n77 => c4739 h n77 n59 n53 n62 n50 n49 n48 n46 n45 n44 n40 n43 n39 n80 n78 n76 n75 n61 n60 n58 n57 n56 n55 n54 n52 n42 n79
  c704 h p77 p118

theorem c5399 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → (¬ e39 x) → e157 x → (¬ e64 x) → (¬ e141 x) → (¬ e153 x) → e135 x → False :=
  fun p63 n39 p157 n64 n141 n153 p135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n104 : ¬ e104 x := fun p104 => c1000 h p104 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n96 : ¬ e96 x := fun p96 => c887 h p96 p135
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let p40 : e40 x := Classical.byContradiction fun n40 => c5398 h n40 p63 n39 p157 n64 n141 n153 p135
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  let n93 : ¬ e93 x := fun p93 => c223 h p40 p93
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let p77 : e77 x := Classical.byContradiction fun n77 => c4803 h n46 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n43 n80 n78 p63 n42 n79
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c704 h p77 p118

theorem c5400 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → e157 x → (¬ e64 x) → (¬ e141 x) → (¬ e153 x) → e135 x → False :=
  fun n39 p157 n64 n141 n153 p135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n218 : ¬ e218 x := fun p218 => c1406 h p135 p218
  let n216 : ¬ e216 x := fun p216 => c1405 h p135 p216
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n116 : ¬ e116 x := fun p116 => c1131 h p116 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n112 : ¬ e112 x := fun p112 => c1079 h p112 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n104 : ¬ e104 x := fun p104 => c1000 h p104 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n96 : ¬ e96 x := fun p96 => c887 h p96 p135
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n63 : ¬ e63 x := fun p63 => c5399 h p63 n39 p157 n64 n141 n153 p135
  let n93 : ¬ e93 x := fun p93 => c5241 h p93 n113 n80 n70 n69 n52 n75 n64 n63 n76 p135 n79 n117
  let n41 : ¬ e41 x := fun p41 => c4195 h n109 n64 n113 n70 n69 n75 n220 n218 n216 n120 n119 n116 n115 n112 n111 n80 n78 n72 n79 p41 n76 n117 n63
  let p77 : e77 x := Classical.byContradiction fun n77 => c5220 h n63 n64 n109 n77 n53 n113 n80 n76 n75 n74 n70 n69 n52 p135 n79 n117
  let p40 : e40 x := Classical.byContradiction fun n40 => c4052 h n39 n40 n96 n93 n113 n104 n103 n101 n69 n56 n55 n54 n52 n75 n43 n95 n44 n220 n159 n120 n119 n116 n115 n112 n111 n80 n78 n72 n66 n79 n41 n76 n117 n63 n42
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n110 : ¬ e110 x := fun p110 => c226 h p40 p110
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let p114 : e114 x := Classical.byContradiction fun n114 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  c951 h p102 p114

theorem c5401 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e64 x) → (¬ e141 x) → (¬ e153 x) → e135 x → False :=
  fun p157 n64 n141 n153 p135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n218 : ¬ e218 x := fun p218 => c1406 h p135 p218
  let n216 : ¬ e216 x := fun p216 => c1405 h p135 p216
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n116 : ¬ e116 x := fun p116 => c1131 h p116 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n112 : ¬ e112 x := fun p112 => c1079 h p112 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n68 : ¬ e68 x := fun p68 => c603 h p68 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let p39 : e39 x := Classical.byContradiction fun n39 => c5400 h n39 p157 n64 n141 n153 p135
  let n63 : ¬ e63 x := fun p63 => c178 h p39 p63
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n215 : ¬ e215 x := fun p215 => c202 h p39 p215
  let p77 : e77 x := Classical.byContradiction fun n77 => c4167 h p39 n64 n109 n119 n112 n111 n79 n68 n66 n77 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n76 n117 n63
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c5402 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e153 x) → e135 x → False :=
  fun n157 n153 p135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let p76 : e76 x := Classical.byContradiction fun n76 => c5250 h n76 n157 p135 n79 n117
  c5263 h n153 p76 n157 p135 n117

theorem c5403 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e157 x → e135 x → False :=
  fun p64 p157 p135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n116 : ¬ e116 x := fun p116 => c1131 h p116 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n112 : ¬ e112 x := fun p112 => c1079 h p112 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n63 : ¬ e63 x := fun p63 => c544 h p63 p64
  let n110 : ¬ e110 x := fun p110 => c558 h p64 p110
  let n114 : ¬ e114 x := fun p114 => c2524 h p64 p114 p157
  let p77 : e77 x := Classical.byContradiction fun n77 => c4947 h p64 n77 p157 n42 n79
  let p118 : e118 x := Classical.byContradiction fun n118 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  c704 h p77 p118

theorem c5404 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → e135 x → False :=
  fun n153 p135 =>
  let p157 : e157 x := Classical.byContradiction fun n157 => c5402 h n157 n153 p135
  let n64 : ¬ e64 x := fun p64 => c5403 h p64 p157 p135
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  c5401 h p157 n64 n141 n153 p135

theorem c5405 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e137 x) → False :=
  fun p135 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n96 : ¬ e96 x := fun p96 => c887 h p96 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n104 : ¬ e104 x := fun p104 => c1000 h p104 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n125 : ¬ e125 x := fun p125 => c1246 h p125 p135
  let n127 : ¬ e127 x := fun p127 => c1275 h p127 p135
  let n129 : ¬ e129 x := fun p129 => c1306 h p129 p135
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n161 : ¬ e161 x := fun p161 => c1389 h p135 p161
  let n163 : ¬ e163 x := fun p163 => c1390 h p135 p163
  let n165 : ¬ e165 x := fun p165 => c1391 h p135 p165
  let n166 : ¬ e166 x := fun p166 => c1392 h p135 p166
  let n167 : ¬ e167 x := fun p167 => c1393 h p135 p167
  let n169 : ¬ e169 x := fun p169 => c1394 h p135 p169
  let n173 : ¬ e173 x := fun p173 => c1395 h p135 p173
  let n174 : ¬ e174 x := fun p174 => c1396 h p135 p174
  let n175 : ¬ e175 x := fun p175 => c1397 h p135 p175
  let n177 : ¬ e177 x := fun p177 => c1398 h p135 p177
  let n178 : ¬ e178 x := fun p178 => c1399 h p135 p178
  let n190 : ¬ e190 x := fun p190 => c1400 h p135 p190
  let n221 : ¬ e221 x := fun p221 => c1408 h p135 p221
  let n232 : ¬ e232 x := fun p232 => c1413 h p135 p232
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n269 : ¬ e269 x := fun p269 => c1421 h p135 p269
  let n270 : ¬ e270 x := fun p270 => c1422 h p135 p270
  let n274 : ¬ e274 x := fun p274 => c1423 h p135 p274
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n287 : ¬ e287 x := fun p287 => c1429 h p135 p287
  let n295 : ¬ e295 x := fun p295 => c1431 h p135 p295
  let n303 : ¬ e303 x := fun p303 => c1432 h p135 p303
  let p153 : e153 x := Classical.byContradiction fun n153 => c5404 h n153 p135
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n17 : ¬ e17 x := fun p17 => c2367 h p17 p135 p153
  let n18 : ¬ e18 x := fun p18 => c2376 h p18 p135 p153
  let n20 : ¬ e20 x := fun p20 => c2397 h p20 p135 p153
  let p76 : e76 x := Classical.byContradiction fun n76 => c5250 h n76 n157 p135 n79 n117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n309 : ¬ e309 x := fun p309 => c4666 h p309 p76 n42
  let n291 : ¬ e291 x := fun p291 => c2583 h p76 p135 p291
  let n231 : ¬ e231 x := fun p231 => c2580 h p76 p135 p231
  let n273 : ¬ e273 x := fun p273 => c2581 h p76 p135 p273
  let n233 : ¬ e233 x := fun p233 => c5243 h p233 p153 n75 n157 p135 n117
  let p97 : e97 x := Classical.byContradiction fun n97 => c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n45 : ¬ e45 x := fun p45 => c366 h p45 p97
  let n93 : ¬ e93 x := fun p93 => c788 h p93 p97
  let n305 : ¬ e305 x := fun p305 => c908 h p97 p305
  let n313 : ¬ e313 x := fun p313 => c2567 h p76 p97 p313
  let n102 : ¬ e102 x := fun p102 => c2566 h p76 p97 p102
  let n222 : ¬ e222 x := fun p222 => c2637 h p97 p135 p222
  let p146 : e146 x := Classical.byContradiction fun n146 => c3357 h p135 n48 n45 n146 n159 n75 p153
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n186 : ¬ e186 x := fun p186 => c1614 h p146 p186
  let n301 : ¬ e301 x := fun p301 => c839 h p94 p301
  let n30 : ¬ e30 x := fun p30 => c2429 h p30 p94 p97
  let n22 : ¬ e22 x := fun p22 => c2402 h p22 p94 p97
  let n27 : ¬ e27 x := fun p27 => c2410 h p27 p94 p97
  let p25 : e25 x := Classical.byContradiction fun n25 => c42 h n22 n121 n221 n25 n123 n222 n52 n141 n231 n55 n143 n232 n58 n145 n233 n61 n147 n234
  let n19 : ¬ e19 x := fun p19 => c2383 h p19 p25 p76
  let p16 : e16 x := Classical.byContradiction fun n16 => c6 h n16 n17 n18 n19 n20
  let n63 : ¬ e63 x := fun p63 => c2354 h p16 p25 p63
  let n131 : ¬ e131 x := fun p131 => c2360 h p16 p131 p135
  let n171 : ¬ e171 x := fun p171 => c2361 h p16 p135 p171
  let n199 : ¬ e199 x := fun p199 => c5271 h p199 n171 n131 n301 n305 p153 n303 n169 n167 n165 n163 n161 n129 n127 n125 n123 n121
  let p191 : e191 x := Classical.byContradiction fun n191 => c5270 h n199 n191 n63 n27 n30 n186 p94 n313 n93 n45 n39 p153 n291 p76 n157 n295 n287 n190 n178 n177 n175 n174 n173 n167 n166 n165 n159 n147 n137 n119 n115 n111 n103 n95 n78 n66 n60 n54 n48 n42 n309 n117
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n304 : ¬ e304 x := fun p304 => c2666 h p135 p191 p304
  let n306 : ¬ e306 x := fun p306 => c2667 h p135 p191 p306
  let p302 : e302 x := Classical.byContradiction fun n302 => c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n183 : ¬ e183 x := fun p183 => c2699 h p153 p183 p302
  let n187 : ¬ e187 x := fun p187 => c2701 h p153 p187 p302
  let n181 : ¬ e181 x := fun p181 => c3742 h p181 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let n176 : ¬ e176 x := fun p176 => c5264 h p176 n300 n181 n183 n199 n93 n101 n291 n299 n197 n287 n175 n173 n119 n103 n95 n117
  let p185 : e185 x := Classical.byContradiction fun n185 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n184 : ¬ e184 x := fun p184 => c1994 h p184 p185
  let n288 : ¬ e288 x := fun p288 => c2598 h p76 p185 p288
  let p182 : e182 x := Classical.byContradiction fun n182 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let p292 : e292 x := Classical.byContradiction fun n292 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  c1961 h p182 p292

theorem c5406 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e175 x) → (¬ e151 x) → (¬ e308 x) → e63 x → e157 x → (¬ e137 x) → False :=
  fun p93 n175 n151 n308 p63 p157 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let n48 : ¬ e48 x := fun p48 => c380 h p48 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n108 : ¬ e108 x := fun p108 => c1041 h p108 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n100 : ¬ e100 x := fun p100 => c791 h p93 p100
  let n173 : ¬ e173 x := fun p173 => c807 h p93 p173
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let p77 : e77 x := Classical.byContradiction fun n77 => c5128 h n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c5407 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → (¬ e309 x) → (¬ e175 x) → (¬ e151 x) → (¬ e308 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n77 n309 n175 n151 n308 p63 n42 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let p173 : e173 x := Classical.byContradiction fun n173 => c5128 h n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117
  c5129 h p173 n77 n102 n53 n220 n212 n120 n104 n103 n101 n80 n78 n76 n75 n56 n55 n52 n119 n54 n42 n39 n79 n117

theorem c5408 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e165 x) → (¬ e127 x) → (¬ e167 x) → (¬ e304 x) → (¬ e191 x) → (¬ e316 x) → (¬ e173 x) → (¬ e118 x) → (¬ e307 x) → (¬ e119 x) → (¬ e93 x) → (¬ e175 x) → (¬ e151 x) → (¬ e308 x) → e63 x → (¬ e42 x) → e157 x → (¬ e135 x) → False :=
  fun n165 n127 n167 n304 n191 n316 n173 n118 n307 n119 n93 n175 n151 n308 p63 n42 p157 n135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let p125 : e125 x := Classical.byContradiction fun n125 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n95 : ¬ e95 x := fun p95 => c5121 h p95 n304 n316 n191 n165 n127 n173 n175 n307 n303 n151 n315 n189 n135 n308
  let n94 : ¬ e94 x := fun p94 => c2508 h p63 p94 p125
  c4429 h n304 n316 n42 n191 n173 n127 n95 n93 n167 n175 n119 n118 n102 n315 n307 n303 n94 n151 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117

theorem c5409 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e167 x) → (¬ e304 x) → (¬ e191 x) → (¬ e316 x) → (¬ e173 x) → e77 x → (¬ e119 x) → (¬ e40 x) → (¬ e93 x) → (¬ e175 x) → (¬ e43 x) → (¬ e151 x) → (¬ e308 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → (¬ e135 x) → False :=
  fun n127 n167 n304 n191 n316 n173 p77 n119 n40 n93 n175 n43 n151 n308 p63 n42 p157 n79 n135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let p165 : e165 x := Classical.byContradiction fun n165 => c5408 h n165 n127 n167 n304 n191 n316 n173 n118 n307 n119 n93 n175 n151 n308 p63 n42 p157 n135
  let n95 : ¬ e95 x := fun p95 => c861 h p95 p165
  let p94 : e94 x := Classical.byContradiction fun n94 => c4429 h n304 n316 n42 n191 n173 n127 n95 n93 n167 n175 n119 n118 n102 n315 n307 n303 n94 n151 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117
  c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117

theorem c5410 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → e77 x → (¬ e119 x) → (¬ e40 x) → (¬ e93 x) → (¬ e43 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → False :=
  fun p127 p77 n119 n40 n93 n43 p63 n42 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n96 : ¬ e96 x := fun p96 => c885 h p96 p127
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c5411 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → e77 x → (¬ e119 x) → (¬ e40 x) → (¬ e93 x) → (¬ e43 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → False :=
  fun p167 p77 n119 n40 n93 n43 p63 n42 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n95 : ¬ e95 x := fun p95 => c862 h p95 p167
  let n96 : ¬ e96 x := fun p96 => c891 h p96 p167
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c5412 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e173 x) → (¬ e309 x) → (¬ e40 x) → (¬ e175 x) → (¬ e121 x) → (¬ e43 x) → (¬ e151 x) → (¬ e308 x) → (¬ e123 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n191 n173 n309 n40 n175 n121 n43 n151 n308 n123 p63 n42 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n93 : ¬ e93 x := fun p93 => c5406 h p93 n175 n151 n308 p63 p157 n137
  let p77 : e77 x := Classical.byContradiction fun n77 => c5407 h n77 n309 n175 n151 n308 p63 n42 p157 n79 n137
  let n167 : ¬ e167 x := fun p167 => c5411 h p167 p77 n119 n40 n93 n43 p63 n42 p157 n79
  let n127 : ¬ e127 x := fun p127 => c5410 h p127 p77 n119 n40 n93 n43 p63 n42 p157 n79
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let p304 : e304 x := Classical.byContradiction fun n304 => c5409 h n127 n167 n304 n191 n316 n173 p77 n119 n40 n93 n175 n43 n151 n308 p63 n42 p157 n79 n135
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let p95 : e95 x := Classical.byContradiction fun n95 => c4474 h n95 p304 n173 n123 p77 n309 n175 n307 n75 n137 n220 n212 n120 n104 n103 n101 n78 n55 n54 n52 n119 n43 n121 n135 n308 n76 n117 n42
  let p179 : e179 x := Classical.byContradiction fun n179 => c3675 h p95 n161 n179 n191 n163 n302 n151
  c2627 h p95 p179 p304

theorem c5413 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → e191 x → e77 x → (¬ e119 x) → (¬ e40 x) → (¬ e93 x) → (¬ e43 x) → (¬ e151 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → (¬ e135 x) → False :=
  fun n95 p191 p77 n119 n40 n93 n43 n151 p63 n42 p157 n79 n135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n127 : ¬ e127 x := fun p127 => c5410 h p127 p77 n119 n40 n93 n43 p63 n42 p157 n79
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n125 : ¬ e125 x := fun p125 => c884 h p96 p125
  c4632 h p96 n93 n95 p191 n125 n127 n151 n135 n109

theorem c5414 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e118 x) → (¬ e119 x) → e63 x → e157 x → False :=
  fun p95 n118 n119 p63 p157 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let n48 : ¬ e48 x := fun p48 => c380 h p48 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n108 : ¬ e108 x := fun p108 => c1041 h p108 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n98 : ¬ e98 x := fun p98 => c845 h p95 p98
  let n99 : ¬ e99 x := fun p99 => c846 h p95 p99
  let n100 : ¬ e100 x := fun p100 => c847 h p95 p100
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c5415 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e309 x) → (¬ e40 x) → (¬ e175 x) → (¬ e121 x) → (¬ e43 x) → (¬ e151 x) → (¬ e308 x) → (¬ e123 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n309 n40 n175 n121 n43 n151 n308 n123 p63 n42 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n93 : ¬ e93 x := fun p93 => c5406 h p93 n175 n151 n308 p63 p157 n137
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p77 : e77 x := Classical.byContradiction fun n77 => c5407 h n77 n309 n175 n151 n308 p63 n42 p157 n79 n137
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n95 : ¬ e95 x := fun p95 => c5414 h p95 n118 n119 p63 p157
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  let n191 : ¬ e191 x := fun p191 => c5413 h n95 p191 p77 n119 n40 n93 n43 n151 p63 n42 p157 n79 n135
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let p173 : e173 x := Classical.byContradiction fun n173 => c5412 h n191 n173 n309 n40 n175 n121 n43 n151 n308 n123 p63 n42 p157 n79 n137
  c892 h p96 p173

theorem c5416 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e93 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → False :=
  fun p309 n93 p63 n42 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n94 : ¬ e94 x := fun p94 => c842 h p94 p309
  let n95 : ¬ e95 x := fun p95 => c879 h p95 p309
  let n96 : ¬ e96 x := fun p96 => c903 h p96 p309
  let n119 : ¬ e119 x := fun p119 => c1166 h p119 p309
  let p77 : e77 x := Classical.byContradiction fun n77 => c4693 h p309 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c704 h p77 p118

theorem c5417 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e121 x) → (¬ e43 x) → (¬ e151 x) → (¬ e308 x) → (¬ e123 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n175 n121 n43 n151 n308 n123 p63 n42 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n1 : ¬ e1 x := fun p1 => c5394 h p1
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n93 : ¬ e93 x := fun p93 => c5406 h p93 n175 n151 n308 p63 p157 n137
  let n309 : ¬ e309 x := fun p309 => c5416 h p309 n93 p63 n42 p157 n79
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p77 : e77 x := Classical.byContradiction fun n77 => c5407 h n77 n309 n175 n151 n308 p63 n42 p157 n79 n137
  let p40 : e40 x := Classical.byContradiction fun n40 => c5415 h n309 n40 n175 n121 n43 n151 n308 n123 p63 n42 p157 n79 n137
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n3 : ¬ e3 x := fun p3 => c2262 h p3 p77 p157
  let n4 : ¬ e4 x := fun p4 => c2265 h p4 p77 p157
  let n5 : ¬ e5 x := fun p5 => c2267 h p5 p77 p157
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n95 : ¬ e95 x := fun p95 => c5414 h p95 n118 n119 p63 p157
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let p2 : e2 x := Classical.byContradiction fun n2 => c1 h n1 n2 n3 n4 n5
  c2259 h p2 p40 p96

theorem c5418 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → e175 x → (¬ e43 x) → e63 x → (¬ e42 x) → (¬ e64 x) → e157 x → (¬ e79 x) → False :=
  fun p93 p175 n43 p63 n42 n64 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n300 : ¬ e300 x := fun p300 => c1888 h p175 p300
  let n290 : ¬ e290 x := fun p290 => c1884 h p175 p290
  let n260 : ¬ e260 x := fun p260 => c1880 h p175 p260
  let n258 : ¬ e258 x := fun p258 => c1879 h p175 p258
  let n256 : ¬ e256 x := fun p256 => c1878 h p175 p256
  let n199 : ¬ e199 x := fun p199 => c1871 h p175 p199
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n187 : ¬ e187 x := fun p187 => c1868 h p175 p187
  let n179 : ¬ e179 x := fun p179 => c1867 h p175 p179
  let n119 : ¬ e119 x := fun p119 => c1159 h p119 p175
  let n44 : ¬ e44 x := fun p44 => c351 h p44 p175
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let n257 : ¬ e257 x := fun p257 => c2518 h p63 p157 p257
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n48 : ¬ e48 x := fun p48 => c380 h p48 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n259 : ¬ e259 x := fun p259 => c1757 h p157 p259
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n108 : ¬ e108 x := fun p108 => c1041 h p108 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n40 : ¬ e40 x := fun p40 => c223 h p40 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n100 : ¬ e100 x := fun p100 => c791 h p93 p100
  let n177 : ¬ e177 x := fun p177 => c808 h p93 p177
  let n293 : ¬ e293 x := fun p293 => c2614 h p93 p157 p293
  let p118 : e118 x := Classical.byContradiction fun n118 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n255 : ¬ e255 x := fun p255 => c265 h p41 p255
  let n289 : ¬ e289 x := fun p289 => c266 h p41 p289
  let p193 : e193 x := Classical.byContradiction fun n193 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n294 : ¬ e294 x := fun p294 => c2059 h p193 p294
  c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300

theorem c5419 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → (¬ e93 x) → (¬ e208 x) → (¬ e119 x) → (¬ e96 x) → (¬ e95 x) → (¬ e44 x) → (¬ e43 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → False :=
  fun n77 n93 n208 n119 n96 n95 n44 n43 p63 n42 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let p46 : e46 x := Classical.byContradiction fun n46 => c4803 h n46 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n43 n80 n78 p63 n42 n79
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let n41 : ¬ e41 x := fun p41 => c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c5420 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e43 x) → e63 x → (¬ e42 x) → (¬ e64 x) → e157 x → (¬ e79 x) → False :=
  fun p175 n43 p63 n42 n64 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n44 : ¬ e44 x := fun p44 => c351 h p44 p175
  let n95 : ¬ e95 x := fun p95 => c865 h p95 p175
  let n96 : ¬ e96 x := fun p96 => c893 h p96 p175
  let n119 : ¬ e119 x := fun p119 => c1159 h p119 p175
  let n208 : ¬ e208 x := fun p208 => c1872 h p175 p208
  let n93 : ¬ e93 x := fun p93 => c5418 h p93 p175 n43 p63 n42 n64 p157 n79
  let p77 : e77 x := Classical.byContradiction fun n77 => c5419 h n77 n93 n208 n119 n96 n95 n44 n43 p63 n42 p157 n79
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n40 : ¬ e40 x := fun p40 => c224 h p40 p94
  c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117

theorem c5421 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e151 x) → (¬ e308 x) → (¬ e123 x) → e63 x → (¬ e42 x) → (¬ e64 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n43 n151 n308 n123 p63 n42 n64 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n175 : ¬ e175 x := fun p175 => c5420 h p175 n43 p63 n42 n64 p157 n79
  let n93 : ¬ e93 x := fun p93 => c5406 h p93 n175 n151 n308 p63 p157 n137
  let p121 : e121 x := Classical.byContradiction fun n121 => c5417 h n175 n121 n43 n151 n308 n123 p63 n42 p157 n79 n137
  let n309 : ¬ e309 x := fun p309 => c5416 h p309 n93 p63 n42 p157 n79
  let n40 : ¬ e40 x := fun p40 => c227 h p40 p121
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  let n96 : ¬ e96 x := fun p96 => c882 h p96 p121
  let n119 : ¬ e119 x := fun p119 => c1146 h p119 p121
  let p77 : e77 x := Classical.byContradiction fun n77 => c5407 h n77 n309 n175 n151 n308 p63 n42 p157 n79 n137
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c5422 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e308 x) → (¬ e123 x) → e63 x → (¬ e42 x) → (¬ e64 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n151 n308 n123 p63 n42 n64 p157 n79 n137 =>
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let p43 : e43 x := Classical.byContradiction fun n43 => c5421 h n43 n151 n308 n123 p63 n42 n64 p157 n79 n137
  let n127 : ¬ e127 x := fun p127 => c311 h p43 p127
  let n173 : ¬ e173 x := fun p173 => c319 h p43 p173
  let n175 : ¬ e175 x := fun p175 => c320 h p43 p175
  let n307 : ¬ e307 x := fun p307 => c327 h p43 p307
  let n309 : ¬ e309 x := fun p309 => c328 h p43 p309
  let n302 : ¬ e302 x := fun p302 => c4990 h p43 n127 p302 n175 n109 n151 n135 n308
  c5053 h p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308

theorem c5423 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e118 x) → (¬ e119 x) → e63 x → e157 x → False :=
  fun p93 n118 n119 p63 p157 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let n48 : ¬ e48 x := fun p48 => c380 h p48 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n108 : ¬ e108 x := fun p108 => c1041 h p108 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n100 : ¬ e100 x := fun p100 => c791 h p93 p100
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c5424 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e211 x) → e77 x → (¬ e43 x) → (¬ e119 x) → e63 x → (¬ e42 x) → e157 x → (¬ e79 x) → False :=
  fun n40 n211 p77 n43 n119 p63 n42 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n93 : ¬ e93 x := fun p93 => c5423 h p93 n118 n119 p63 p157
  let n95 : ¬ e95 x := fun p95 => c5414 h p95 n118 n119 p63 p157
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n207 : ¬ e207 x := fun p207 => c896 h p96 p207
  let n208 : ¬ e208 x := fun p208 => c897 h p96 p208
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5425 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e41 x) → (¬ e44 x) → e151 x → e63 x → (¬ e42 x) → (¬ e64 x) → e157 x → (¬ e79 x) → False :=
  fun n43 n41 n44 p151 p63 n42 n64 p157 n79 =>
  let n1 : ¬ e1 x := fun p1 => c5394 h p1
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let p77 : e77 x := Classical.byContradiction fun n77 => c5100 h n43 n41 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 p151 p63 n79
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n3 : ¬ e3 x := fun p3 => c2262 h p3 p77 p157
  let n4 : ¬ e4 x := fun p4 => c2265 h p4 p77 p157
  let n5 : ¬ e5 x := fun p5 => c2267 h p5 p77 p157
  let n95 : ¬ e95 x := fun p95 => c5414 h p95 n118 n119 p63 p157
  let p217 : e217 x := Classical.byContradiction fun n217 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let p2 : e2 x := Classical.byContradiction fun n2 => c1 h n1 n2 n3 n4 n5
  let n211 : ¬ e211 x := fun p211 => c2094 h p211 p217
  let n93 : ¬ e93 x := fun p93 => c5423 h p93 n118 n119 p63 p157
  let p40 : e40 x := Classical.byContradiction fun n40 => c5424 h n40 n211 p77 n43 n119 p63 n42 p157 n79
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n96 : ¬ e96 x := fun p96 => c2259 h p2 p40 p96
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c5426 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e123 x) → e63 x → (¬ e42 x) → (¬ e64 x) → e157 x → (¬ e141 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n308 n123 p63 n42 n64 p157 n141 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n147 : ¬ e147 x := fun p147 => c1621 h p147 p157
  let n145 : ¬ e145 x := fun p145 => c1597 h p145 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let p151 : e151 x := Classical.byContradiction fun n151 => c5422 h n151 n308 n123 p63 n42 n64 p157 n79 n137
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n307 : ¬ e307 x := fun p307 => c1685 h p151 p307
  let n309 : ¬ e309 x := fun p309 => c1686 h p151 p309
  let n317 : ¬ e317 x := fun p317 => c2694 h p151 p157 p317
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n183 : ¬ e183 x := fun p183 => c2712 h p157 p183 p302
  let n187 : ¬ e187 x := fun p187 => c2713 h p157 p187 p302
  let n292 : ¬ e292 x := fun p292 => c2718 h p157 p292 p302
  let n294 : ¬ e294 x := fun p294 => c2719 h p157 p294 p302
  let n300 : ¬ e300 x := fun p300 => c2720 h p157 p300 p302
  let n195 : ¬ e195 x := fun p195 => c2714 h p157 p195 p302
  let n199 : ¬ e199 x := fun p199 => c2715 h p157 p199 p302
  let n185 : ¬ e185 x := fun p185 => c4921 h p185 n195 n183 n317 n153 n145 n143 n141 n318 n314 n312 n306 n304 p151
  let p193 : e193 x := Classical.byContradiction fun n193 => c4918 h n193 n185 n195 n187 n183 n317 n153 n147 n145 n143 n141 n318 n314 n312 n306 n304 p151
  let n44 : ¬ e44 x := fun p44 => c5097 h p44 p193 n102 n113 n104 n103 n101 n76 n75 n70 n69 p302 p151 p63 n79 n117
  let n28 : ¬ e28 x := fun p28 => c5098 h p28 p193 n199 n183 n198 n197 n75 p151 p63
  let n41 : ¬ e41 x := fun p41 => c5099 h p41 n28 n71 n53 n70 n69 n56 n55 n52 p151 p63
  let p43 : e43 x := Classical.byContradiction fun n43 => c5425 h n43 n41 n44 p151 p63 n42 n64 p157 n79
  let n93 : ¬ e93 x := fun p93 => c305 h p43 p93
  let n95 : ¬ e95 x := fun p95 => c306 h p43 p95
  let n4 : ¬ e4 x := fun p4 => c2263 h p4 p43 p151
  let n291 : ¬ e291 x := fun p291 => c2476 h p43 p157 p291
  let n13 : ¬ e13 x := fun p13 => c2317 h p13 p43 p302
  let n11 : ¬ e11 x := fun p11 => c2301 h p11 p43 p302
  let n15 : ¬ e15 x := fun p15 => c2351 h p15 p43 p302
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let p8 : e8 x := Classical.byContradiction fun n8 => c5 h n4 n8 n11 n13 n15
  let n83 : ¬ e83 x := fun p83 => c2272 h p10 p83 p302
  let n81 : ¬ e81 x := fun p81 => c2269 h p8 p81 p151
  c4920 h n185 n81 n291 n95 n93 n83 n39 n199 n195 n300 n294 n292 n187 n183 n317 n299 n198 n197 n153 n147 n145 n143 n141 n107 n105 n103 n101 n75 n54 n42 n318 n314 n312 n306 n282 n304 p151 n117

theorem c5427 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e157 x → (¬ e141 x) → (¬ e153 x) → (¬ e135 x) → False :=
  fun p308 p157 n141 n153 n135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let p93 : e93 x := Classical.byContradiction fun n93 => c5280 h n93 n135 p308
  let n181 : ¬ e181 x := fun p181 => c2711 h p157 p181 p308
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n119 : ¬ e119 x := fun p119 => c2330 h p13 p119 p308
  let p183 : e183 x := Classical.byContradiction fun n183 => c5308 h n105 n181 n143 n141 n153 n183 p13 n125 n121 n115 n107 n101 n81 p308
  c5300 h p183 n119 n179 n115 n111 n107 n99 n97 p308 n117

theorem c5428 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → (¬ e42 x) → (¬ e64 x) → e157 x → (¬ e141 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun p63 n42 n64 p157 n141 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n308 : ¬ e308 x := fun p308 => c5427 h p308 p157 n141 n153 n135
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let p123 : e123 x := Classical.byContradiction fun n123 => c5426 h n308 n123 p63 n42 n64 p157 n141 n153 n79 n137
  let n43 : ¬ e43 x := fun p43 => c309 h p43 p123
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n96 : ¬ e96 x := fun p96 => c883 h p96 p123
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  let n119 : ¬ e119 x := fun p119 => c1147 h p119 p123
  let n93 : ¬ e93 x := fun p93 => c5322 h p123 p93
  let p77 : e77 x := Classical.byContradiction fun n77 => c5124 h p123 n111 n43 n71 n59 n77 n102 n53 n220 n218 n212 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n62 n61 n60 n58 n57 n56 n55 n52 n119 p63 n79 n117
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n40 : ¬ e40 x := fun p40 => c224 h p40 p94
  c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117

theorem c5429 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → e93 x → (¬ e63 x) → (¬ e64 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n151 p93 n63 n64 n308 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n216 : ¬ e216 x := fun p216 => c812 h p93 p216
  let n215 : ¬ e215 x := fun p215 => c811 h p93 p215
  let n112 : ¬ e112 x := fun p112 => c797 h p93 p112
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n110 : ¬ e110 x := fun p110 => c795 h p93 p110
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n66 : ¬ e66 x := fun p66 => c565 h p66 p93
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p77 : e77 x := Classical.byContradiction fun n77 => c4953 h n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c5430 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e63 x) → (¬ e42 x) → (¬ e64 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun p93 n63 n42 n64 n308 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n43 : ¬ e43 x := fun p43 => c305 h p43 p93
  let n44 : ¬ e44 x := fun p44 => c335 h p44 p93
  let n66 : ¬ e66 x := fun p66 => c565 h p66 p93
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n110 : ¬ e110 x := fun p110 => c795 h p93 p110
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n112 : ¬ e112 x := fun p112 => c797 h p93 p112
  let n215 : ¬ e215 x := fun p215 => c811 h p93 p215
  let n216 : ¬ e216 x := fun p216 => c812 h p93 p216
  let p151 : e151 x := Classical.byContradiction fun n151 => c5429 h n151 p93 n63 n64 n308 p157 n79 n137
  let n68 : ¬ e68 x := fun p68 => c605 h p68 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let n41 : ¬ e41 x := fun p41 => c4195 h n109 n64 n113 n70 n69 n75 n220 n218 n216 n120 n119 n116 n115 n112 n111 n80 n78 n72 n79 p41 n76 n117 n63
  let p118 : e118 x := Classical.byContradiction fun n118 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let p77 : e77 x := Classical.byContradiction fun n77 => c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63
  c704 h p77 p118

theorem c5431 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → (¬ e109 x) → (¬ e151 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n77 n109 n151 n63 n42 n308 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n309 : ¬ e309 x := fun p309 => c4693 h p309 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  c4953 h n109 n77 p157 n151 n63 n137 n135 n309 n308 n117

theorem c5432 {x : ℕ → ℤ} (h : OddEvenBad x) : e96 x → (¬ e95 x) → (¬ e40 x) → (¬ e43 x) → e77 x → (¬ e119 x) → (¬ e93 x) → e157 x → (¬ e79 x) → False :=
  fun p96 n95 n40 n43 p77 n119 n93 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n207 : ¬ e207 x := fun p207 => c896 h p96 p207
  let n208 : ¬ e208 x := fun p208 => c897 h p96 p208
  let n211 : ¬ e211 x := fun p211 => c2605 h p77 p96 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5433 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → (¬ e111 x) → e102 x → (¬ e118 x) → (¬ e119 x) → (¬ e63 x) → e157 x → False :=
  fun p189 n111 p102 n118 n119 n63 p157 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  let n110 : ¬ e110 x := fun p110 => c950 h p102 p110
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n66 : ¬ e66 x := fun p66 => c580 h p66 p189
  let n112 : ¬ e112 x := fun p112 => c1085 h p112 p189
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c5434 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e316 x) → (¬ e304 x) → e208 x → e102 x → (¬ e175 x) → (¬ e118 x) → (¬ e307 x) → (¬ e119 x) → (¬ e151 x) → (¬ e63 x) → (¬ e303 x) → (¬ e308 x) → e157 x → (¬ e135 x) → False :=
  fun n111 n316 n304 p208 p102 n175 n118 n307 n119 n151 n63 n303 n308 p157 n135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n173 : ¬ e173 x := fun p173 => c1848 h p173 p208
  let n167 : ¬ e167 x := fun p167 => c1816 h p167 p208
  let n127 : ¬ e127 x := fun p127 => c1287 h p127 p208
  let n315 : ¬ e315 x := fun p315 => c966 h p102 p315
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  let n110 : ¬ e110 x := fun p110 => c950 h p102 p110
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n189 : ¬ e189 x := fun p189 => c5433 h p189 n111 p102 n118 n119 n63 p157
  let p191 : e191 x := Classical.byContradiction fun n191 => c4365 h p208 n127 n191 n304 n167 n316 n173 n175 n189 n315 n307 n303 n151 n135 n308
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c5435 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e40 x) → (¬ e121 x) → (¬ e175 x) → (¬ e39 x) → (¬ e309 x) → (¬ e123 x) → (¬ e43 x) → (¬ e119 x) → (¬ e151 x) → (¬ e93 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n95 n40 n121 n175 n39 n309 n123 n43 n119 n151 n93 n63 n42 n308 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c5431 h n77 n109 n151 n63 n42 n308 p157 n79 n137
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  let n96 : ¬ e96 x := fun p96 => c5432 h p96 n95 n40 n43 p77 n119 n93 p157 n79
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n207 : ¬ e207 x := fun p207 => c954 h p102 p207
  let n211 : ¬ e211 x := fun p211 => c955 h p102 p211
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n269 : ¬ e269 x := fun p269 => c958 h p102 p269
  let n315 : ¬ e315 x := fun p315 => c966 h p102 p315
  let n125 : ¬ e125 x := fun p125 => c2640 h p102 p125 p157
  let p208 : e208 x := Classical.byContradiction fun n208 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  let n127 : ¬ e127 x := fun p127 => c1287 h p127 p208
  let n165 : ¬ e165 x := fun p165 => c1799 h p165 p208
  let n167 : ¬ e167 x := fun p167 => c1816 h p167 p208
  let n173 : ¬ e173 x := fun p173 => c1848 h p173 p208
  let n177 : ¬ e177 x := fun p177 => c1900 h p177 p208
  let n304 : ¬ e304 x := fun p304 => c3604 h p304 n309 n307 p208 n123 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p111 : e111 x := Classical.byContradiction fun n111 => c5434 h n111 n316 n304 p208 p102 n175 n118 n307 n119 n151 n63 n303 n308 p157 n135
  let n81 : ¬ e81 x := fun p81 => c761 h p81 p111
  let n83 : ¬ e83 x := fun p83 => c765 h p83 p111
  let n85 : ¬ e85 x := fun p85 => c770 h p85 p111
  let n87 : ¬ e87 x := fun p87 => c776 h p87 p111
  let n89 : ¬ e89 x := fun p89 => c782 h p89 p111
  let n91 : ¬ e91 x := fun p91 => c783 h p91 p111
  let n97 : ¬ e97 x := fun p97 => c906 h p97 p111
  let n99 : ¬ e99 x := fun p99 => c911 h p99 p111
  let n129 : ¬ e129 x := fun p129 => c1050 h p111 p129
  let n131 : ¬ e131 x := fun p131 => c1051 h p111 p131
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n261 : ¬ e261 x := fun p261 => c1068 h p111 p261
  let n263 : ¬ e263 x := fun p263 => c1069 h p111 p263
  let n265 : ¬ e265 x := fun p265 => c1070 h p111 p265
  let n282 : ¬ e282 x := fun p282 => c3590 h p282 n269 n267 n265 n263 n261 n137 n131 n129 n127 n125 n123 n121 n99 n97 n95 n93 n91 n89 n87 n85 n83 n81 n135
  let p189 : e189 x := Classical.byContradiction fun n189 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c4939 h p189 p111 n179 n173 n177 n175 n282

theorem c5436 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → e95 x → (¬ e121 x) → (¬ e175 x) → (¬ e309 x) → (¬ e123 x) → (¬ e307 x) → (¬ e308 x) → (¬ e137 x) → False :=
  fun p304 p95 n121 n175 n309 n123 n307 n308 n137 =>
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n173 : ¬ e173 x := fun p173 => c863 h p95 p173
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  c2627 h p95 p179 p304

theorem c5437 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e121 x) → (¬ e175 x) → (¬ e309 x) → (¬ e123 x) → (¬ e118 x) → (¬ e307 x) → (¬ e109 x) → (¬ e119 x) → (¬ e151 x) → (¬ e63 x) → (¬ e303 x) → (¬ e64 x) → (¬ e308 x) → (¬ e220 x) → (¬ e218 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun p95 n121 n175 n309 n123 n118 n307 n109 n119 n151 n63 n303 n64 n308 n220 n218 n120 n116 n115 n113 n78 n76 n75 n73 n72 n70 n69 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n110 : ¬ e110 x := fun p110 => c850 h p95 p110
  let n111 : ¬ e111 x := fun p111 => c851 h p95 p111
  let n112 : ¬ e112 x := fun p112 => c852 h p95 p112
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n173 : ¬ e173 x := fun p173 => c863 h p95 p173
  let n189 : ¬ e189 x := fun p189 => c867 h p95 p189
  let n215 : ¬ e215 x := fun p215 => c871 h p95 p215
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n304 : ¬ e304 x := fun p304 => c5436 h p304 p95 n121 n175 n309 n123 n307 n308 n137
  let p191 : e191 x := Classical.byContradiction fun n191 => c5121 h p95 n304 n316 n191 n165 n127 n173 n175 n307 n303 n151 n315 n189 n135 n308
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n216 : ¬ e216 x := fun p216 => c2034 h p191 p216
  let p114 : e114 x := Classical.byContradiction fun n114 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117

theorem c5438 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e114 x) → (¬ e316 x) → (¬ e304 x) → (¬ e127 x) → (¬ e315 x) → (¬ e189 x) → (¬ e173 x) → (¬ e165 x) → (¬ e125 x) → (¬ e110 x) → (¬ e66 x) → (¬ e175 x) → (¬ e118 x) → (¬ e307 x) → (¬ e109 x) → (¬ e119 x) → (¬ e151 x) → (¬ e63 x) → (¬ e303 x) → (¬ e308 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e135 x) → False :=
  fun n111 n114 n316 n304 n127 n315 n189 n173 n165 n125 n110 n66 n175 n118 n307 n109 n119 n151 n63 n303 n308 n120 n116 n115 n113 n78 n75 n72 n69 n135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n167 : ¬ e167 x := fun p167 => c4067 h p167 n110 n118 n114 n113 n69 n72 n120 n109 n78 n111 n115 n75 n119 n117 n63
  let p112 : e112 x := Classical.byContradiction fun n112 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c1086 h p112 p191

theorem c5439 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e114 x) → (¬ e316 x) → (¬ e135 x) → (¬ e304 x) → (¬ e127 x) → (¬ e315 x) → (¬ e189 x) → (¬ e173 x) → (¬ e165 x) → (¬ e125 x) → (¬ e110 x) → (¬ e66 x) → (¬ e175 x) → (¬ e118 x) → (¬ e307 x) → (¬ e109 x) → (¬ e119 x) → (¬ e151 x) → (¬ e63 x) → (¬ e303 x) → (¬ e308 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → False :=
  fun n114 n316 n135 n304 n127 n315 n189 n173 n165 n125 n110 n66 n175 n118 n307 n109 n119 n151 n63 n303 n308 n120 n116 n115 n113 n78 n75 n72 n69 =>
  let p111 : e111 x := Classical.byContradiction fun n111 => c5438 h n111 n114 n316 n304 n127 n315 n189 n173 n165 n125 n110 n66 n175 n118 n307 n109 n119 n151 n63 n303 n308 n120 n116 n115 n113 n78 n75 n72 n69 n135
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5440 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e175 x) → (¬ e39 x) → (¬ e309 x) → (¬ e123 x) → (¬ e43 x) → (¬ e119 x) → (¬ e151 x) → (¬ e63 x) → (¬ e42 x) → (¬ e64 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n121 n175 n39 n309 n123 n43 n119 n151 n63 n42 n64 n308 p157 n79 n137 =>
  let n1 : ¬ e1 x := fun p1 => c5394 h p1
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c5431 h n77 n109 n151 n63 n42 n308 p157 n79 n137
  let n4 : ¬ e4 x := fun p4 => c2265 h p4 p77 p157
  let n3 : ¬ e3 x := fun p3 => c2262 h p3 p77 p157
  let n5 : ¬ e5 x := fun p5 => c2267 h p5 p77 p157
  let p2 : e2 x := Classical.byContradiction fun n2 => c1 h n1 n2 n3 n4 n5
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n93 : ¬ e93 x := fun p93 => c5430 h p93 n63 n42 n64 n308 p157 n79 n137
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n95 : ¬ e95 x := fun p95 => c5437 h p95 n121 n175 n309 n123 n118 n307 n109 n119 n151 n63 n303 n64 n308 n220 n218 n120 n116 n115 n113 n78 n76 n75 n73 n72 n70 n69 n79 n137
  let p40 : e40 x := Classical.byContradiction fun n40 => c5435 h n95 n40 n121 n175 n39 n309 n123 n43 n119 n151 n93 n63 n42 n308 p157 n79 n137
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  let n66 : ¬ e66 x := fun p66 => c218 h p40 p66
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n110 : ¬ e110 x := fun p110 => c226 h p40 p110
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let n165 : ¬ e165 x := fun p165 => c233 h p40 p165
  let n173 : ¬ e173 x := fun p173 => c234 h p40 p173
  let n189 : ¬ e189 x := fun p189 => c236 h p40 p189
  let n235 : ¬ e235 x := fun p235 => c239 h p40 p235
  let n315 : ¬ e315 x := fun p315 => c246 h p40 p315
  let n96 : ¬ e96 x := fun p96 => c2259 h p2 p40 p96
  let n127 : ¬ e127 x := fun p127 => c4502 h p127 p40 n64 n235 n137 n151 n46
  let n304 : ¬ e304 x := fun p304 => c4473 h p40 n95 p304 n173 n123 n118 n309 n175 n307 n75 n137 n120 n104 n103 n101 n78 n54 n119 n121 n135 n308 n117 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  c5439 h n114 n316 n135 n304 n127 n315 n189 n173 n165 n125 n110 n66 n175 n118 n307 n109 n119 n151 n63 n303 n308 n120 n116 n115 n113 n78 n75 n72 n69

theorem c5441 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e39 x) → (¬ e43 x) → e77 x → (¬ e119 x) → (¬ e93 x) → (¬ e42 x) → e157 x → (¬ e79 x) → False :=
  fun p121 n39 n43 p77 n119 n93 n42 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n40 : ¬ e40 x := fun p40 => c227 h p40 p121
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  let n96 : ¬ e96 x := fun p96 => c882 h p96 p121
  let n208 : ¬ e208 x := fun p208 => c1202 h p121 p208
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n207 : ¬ e207 x := fun p207 => c954 h p102 p207
  let n211 : ¬ e211 x := fun p211 => c955 h p102 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5442 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e309 x) → (¬ e123 x) → (¬ e43 x) → (¬ e119 x) → (¬ e151 x) → (¬ e63 x) → (¬ e42 x) → (¬ e64 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n39 n309 n123 n43 n119 n151 n63 n42 n64 n308 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c5431 h n77 n109 n151 n63 n42 n308 p157 n79 n137
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n93 : ¬ e93 x := fun p93 => c5430 h p93 n63 n42 n64 n308 p157 n79 n137
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n121 : ¬ e121 x := fun p121 => c5441 h p121 n39 n43 p77 n119 n93 n42 p157 n79
  let p175 : e175 x := Classical.byContradiction fun n175 => c5440 h n121 n175 n39 n309 n123 n43 n119 n151 n63 n42 n64 n308 p157 n79 n137
  let n44 : ¬ e44 x := fun p44 => c351 h p44 p175
  let n66 : ¬ e66 x := fun p66 => c578 h p66 p175
  let n95 : ¬ e95 x := fun p95 => c865 h p95 p175
  let n96 : ¬ e96 x := fun p96 => c893 h p96 p175
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n112 : ¬ e112 x := fun p112 => c1084 h p112 p175
  let n41 : ¬ e41 x := fun p41 => c4197 h n118 n39 n109 n96 n113 n104 n103 n101 n69 n54 n75 n95 n93 n120 n119 n116 n115 n112 n111 n78 n72 p41 n117 n63 n42
  let p40 : e40 x := Classical.byContradiction fun n40 => c4052 h n39 n40 n96 n93 n113 n104 n103 n101 n69 n56 n55 n54 n52 n75 n43 n95 n44 n220 n159 n120 n119 n116 n115 n112 n111 n80 n78 n72 n66 n79 n41 n76 n117 n63 n42
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n110 : ¬ e110 x := fun p110 => c226 h p40 p110
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let p114 : e114 x := Classical.byContradiction fun n114 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  c951 h p102 p114

theorem c5443 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e309 x) → (¬ e123 x) → (¬ e43 x) → (¬ e119 x) → (¬ e151 x) → (¬ e63 x) → (¬ e42 x) → (¬ e64 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n309 n123 n43 n119 n151 n63 n42 n64 n308 p157 n79 n137 =>
  let n1 : ¬ e1 x := fun p1 => c5394 h p1
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c5431 h n77 n109 n151 n63 n42 n308 p157 n79 n137
  let n4 : ¬ e4 x := fun p4 => c2265 h p4 p77 p157
  let n3 : ¬ e3 x := fun p3 => c2262 h p3 p77 p157
  let n5 : ¬ e5 x := fun p5 => c2267 h p5 p77 p157
  let p2 : e2 x := Classical.byContradiction fun n2 => c1 h n1 n2 n3 n4 n5
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let p39 : e39 x := Classical.byContradiction fun n39 => c5442 h n39 n309 n123 n43 n119 n151 n63 n42 n64 n308 p157 n79 n137
  let n28 : ¬ e28 x := fun p28 => c118 h p28 p39
  let n46 : ¬ e46 x := fun p46 => c175 h p39 p46
  let n66 : ¬ e66 x := fun p66 => c181 h p39 p66
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n121 : ¬ e121 x := fun p121 => c190 h p39 p121
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let n189 : ¬ e189 x := fun p189 => c199 h p39 p189
  let n215 : ¬ e215 x := fun p215 => c202 h p39 p215
  let n315 : ¬ e315 x := fun p315 => c210 h p39 p315
  let n127 : ¬ e127 x := fun p127 => c4699 h p127 p39 n63
  let n216 : ¬ e216 x := fun p216 => c2258 h p2 p39 p216
  let n175 : ¬ e175 x := fun p175 => c4615 h p175 n43 n151 p39 n64 n135 n46 n28 n63
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n304 : ¬ e304 x := fun p304 => c4235 h p304 n123 p39 n307 n175 n309 n137 n135 n308
  let p114 : e114 x := Classical.byContradiction fun n114 => c5439 h n114 n316 n135 n304 n127 n315 n189 n173 n165 n125 n110 n66 n175 n118 n307 n109 n119 n151 n63 n303 n308 n120 n116 n115 n113 n78 n75 n72 n69
  let p111 : e111 x := Classical.byContradiction fun n111 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5444 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e118 x) → (¬ e119 x) → (¬ e93 x) → (¬ e42 x) → e157 x → False :=
  fun p309 n118 n119 n93 n42 p157 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n39 : ¬ e39 x := fun p39 => c209 h p39 p309
  let n94 : ¬ e94 x := fun p94 => c842 h p94 p309
  let n95 : ¬ e95 x := fun p95 => c879 h p95 p309
  let n96 : ¬ e96 x := fun p96 => c903 h p96 p309
  let n102 : ¬ e102 x := fun p102 => c965 h p102 p309
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c5445 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e39 x) → (¬ e208 x) → (¬ e96 x) → (¬ e95 x) → (¬ e43 x) → e77 x → (¬ e119 x) → (¬ e93 x) → (¬ e42 x) → e157 x → (¬ e79 x) → False :=
  fun n40 n39 n208 n96 n95 n43 p77 n119 n93 n42 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n207 : ¬ e207 x := fun p207 => c954 h p102 p207
  let n211 : ¬ e211 x := fun p211 => c955 h p102 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5446 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e123 x → (¬ e151 x) → (¬ e64 x) → (¬ e137 x) → False :=
  fun p40 p123 n151 n64 n137 =>
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  let n235 : ¬ e235 x := fun p235 => c239 h p40 p235
  c4464 h p40 p123 n64 n137 n235 n151 n46

theorem c5447 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e119 x) → (¬ e151 x) → (¬ e63 x) → (¬ e42 x) → (¬ e64 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n43 n119 n151 n63 n42 n64 n308 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n93 : ¬ e93 x := fun p93 => c5430 h p93 n63 n42 n64 n308 p157 n79 n137
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c5431 h n77 n109 n151 n63 n42 n308 p157 n79 n137
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n309 : ¬ e309 x := fun p309 => c5444 h p309 n118 n119 n93 n42 p157
  let p123 : e123 x := Classical.byContradiction fun n123 => c5443 h n309 n123 n43 n119 n151 n63 n42 n64 n308 p157 n79 n137
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n96 : ¬ e96 x := fun p96 => c883 h p96 p123
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  let n40 : ¬ e40 x := fun p40 => c5446 h p40 p123 n151 n64 n137
  let p39 : e39 x := Classical.byContradiction fun n39 => c5445 h n40 n39 n208 n96 n95 n43 p77 n119 n93 n42 p157 n79
  let n28 : ¬ e28 x := fun p28 => c118 h p28 p39
  let n85 : ¬ e85 x := fun p85 => c182 h p39 p85
  let n203 : ¬ e203 x := fun p203 => c200 h p39 p203
  let n207 : ¬ e207 x := fun p207 => c201 h p39 p207
  let n215 : ¬ e215 x := fun p215 => c202 h p39 p215
  c4702 h p123 n43 n215 n207 n203 n93 n85 n64 n40 n28 n109

theorem c5448 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e119 x) → (¬ e151 x) → (¬ e63 x) → (¬ e42 x) → (¬ e64 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n119 n151 n63 n42 n64 n308 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n93 : ¬ e93 x := fun p93 => c5430 h p93 n63 n42 n64 n308 p157 n79 n137
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c5431 h n77 n109 n151 n63 n42 n308 p157 n79 n137
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n309 : ¬ e309 x := fun p309 => c5444 h p309 n118 n119 n93 n42 p157
  let p43 : e43 x := Classical.byContradiction fun n43 => c5447 h n43 n119 n151 n63 n42 n64 n308 p157 n79 n137
  let n127 : ¬ e127 x := fun p127 => c311 h p43 p127
  let n173 : ¬ e173 x := fun p173 => c319 h p43 p173
  let n175 : ¬ e175 x := fun p175 => c320 h p43 p175
  let n315 : ¬ e315 x := fun p315 => c329 h p43 p315
  let n302 : ¬ e302 x := fun p302 => c4990 h p43 n127 p302 n175 n109 n151 n135 n308
  c5053 h p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308

theorem c5449 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e63 x) → (¬ e42 x) → (¬ e64 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n151 n63 n42 n64 n308 p157 n79 n137 =>
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let p119 : e119 x := Classical.byContradiction fun n119 => c5448 h n119 n151 n63 n42 n64 n308 p157 n79 n137
  let n309 : ¬ e309 x := fun p309 => c1166 h p119 p309
  let n315 : ¬ e315 x := fun p315 => c1167 h p119 p315
  c4795 h p119 n315 n151 n137 n135 n309 n308

theorem c5450 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → (¬ e43 x) → e193 x → e302 x → (¬ e304 x) → e151 x → (¬ e93 x) → (¬ e63 x) → (¬ e42 x) → (¬ e64 x) → e157 x → (¬ e79 x) → False :=
  fun n77 n43 p193 p302 n304 p151 n93 n63 n42 n64 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n41 : ¬ e41 x := fun p41 => c4195 h n109 n64 n113 n70 n69 n75 n220 n218 n216 n120 n119 n116 n115 n112 n111 n80 n78 n72 n79 p41 n76 n117 n63
  let n39 : ¬ e39 x := fun p39 => c4888 h p39 n113 n75 n70 n69 n109 n76 p151 n63 n79 n117
  let n68 : ¬ e68 x := fun p68 => c605 h p68 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let p44 : e44 x := Classical.byContradiction fun n44 => c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63
  let n11 : ¬ e11 x := fun p11 => c4923 h p11 n41 n109 n77 n53 n113 n104 n103 n101 n76 n75 n70 n69 n56 n55 n54 n52 n42 p302 p151 n63 n79 n117
  let n10 : ¬ e10 x := fun p10 => c4924 h p10 n77 p157 n42 p302 n304 p151 n63 n79 n117
  let n94 : ¬ e94 x := fun p94 => c336 h p44 p94
  let n95 : ¬ e95 x := fun p95 => c337 h p44 p95
  let n96 : ¬ e96 x := fun p96 => c338 h p44 p96
  let n215 : ¬ e215 x := fun p215 => c354 h p44 p215
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let n217 : ¬ e217 x := fun p217 => c2348 h p13 p193 p217
  let p219 : e219 x := Classical.byContradiction fun n219 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let n118 : ¬ e118 x := fun p118 => c1144 h p118 p219
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let p110 : e110 x := Classical.byContradiction fun n110 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  c950 h p102 p110

theorem c5451 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e118 x) → (¬ e119 x) → (¬ e112 x) → (¬ e111 x) → (¬ e66 x) → (¬ e63 x) → e157 x → False :=
  fun p102 n118 n119 n112 n111 n66 n63 p157 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n110 : ¬ e110 x := fun p110 => c950 h p102 p110
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c5452 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e95 x) → (¬ e102 x) → e77 x → (¬ e43 x) → (¬ e39 x) → (¬ e119 x) → (¬ e93 x) → (¬ e42 x) → e157 x → (¬ e79 x) → False :=
  fun n40 n95 n102 p77 n43 n39 n119 n93 n42 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  let n96 : ¬ e96 x := fun p96 => c5432 h p96 n95 n40 n43 p77 n119 n93 p157 n79
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c5453 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e102 x) → e77 x → (¬ e43 x) → (¬ e39 x) → (¬ e119 x) → (¬ e93 x) → (¬ e42 x) → e157 x → (¬ e79 x) → False :=
  fun n95 n102 p77 n43 n39 n119 n93 n42 p157 n79 =>
  let n1 : ¬ e1 x := fun p1 => c5394 h p1
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n4 : ¬ e4 x := fun p4 => c2265 h p4 p77 p157
  let n3 : ¬ e3 x := fun p3 => c2262 h p3 p77 p157
  let n5 : ¬ e5 x := fun p5 => c2267 h p5 p77 p157
  let p2 : e2 x := Classical.byContradiction fun n2 => c1 h n1 n2 n3 n4 n5
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let p40 : e40 x := Classical.byContradiction fun n40 => c5452 h n40 n95 n102 p77 n43 n39 n119 n93 n42 p157 n79
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n96 : ¬ e96 x := fun p96 => c2259 h p2 p40 p96
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c5454 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → e193 x → e302 x → (¬ e304 x) → e151 x → (¬ e93 x) → (¬ e63 x) → (¬ e42 x) → (¬ e64 x) → e157 x → (¬ e79 x) → False :=
  fun n43 p193 p302 n304 p151 n93 n63 n42 n64 p157 n79 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n39 : ¬ e39 x := fun p39 => c4888 h p39 n113 n75 n70 n69 n109 n76 p151 n63 n79 n117
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let p77 : e77 x := Classical.byContradiction fun n77 => c5450 h n77 n43 p193 p302 n304 p151 n93 n63 n42 n64 p157 n79
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n102 : ¬ e102 x := fun p102 => c5451 h p102 n118 n119 n112 n111 n66 n63 p157
  let p95 : e95 x := Classical.byContradiction fun n95 => c5453 h n95 n102 p77 n43 n39 n119 n93 n42 p157 n79
  let n110 : ¬ e110 x := fun p110 => c850 h p95 p110
  let n215 : ¬ e215 x := fun p215 => c871 h p95 p215
  let p114 : e114 x := Classical.byContradiction fun n114 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117

theorem c5455 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e42 x) → (¬ e64 x) → e157 x → (¬ e141 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n42 n64 p157 n141 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n308 : ¬ e308 x := fun p308 => c5427 h p308 p157 n141 n153 n135
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n147 : ¬ e147 x := fun p147 => c1621 h p147 p157
  let n145 : ¬ e145 x := fun p145 => c1597 h p145 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n63 : ¬ e63 x := fun p63 => c5428 h p63 n42 n64 p157 n141 n153 n79 n137
  let n93 : ¬ e93 x := fun p93 => c5430 h p93 n63 n42 n64 n308 p157 n79 n137
  let p151 : e151 x := Classical.byContradiction fun n151 => c5449 h n151 n63 n42 n64 n308 p157 n79 n137
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n307 : ¬ e307 x := fun p307 => c1685 h p151 p307
  let n309 : ¬ e309 x := fun p309 => c1686 h p151 p309
  let n317 : ¬ e317 x := fun p317 => c2694 h p151 p157 p317
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n39 : ¬ e39 x := fun p39 => c4888 h p39 n113 n75 n70 n69 n109 n76 p151 n63 n79 n117
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n183 : ¬ e183 x := fun p183 => c2712 h p157 p183 p302
  let n187 : ¬ e187 x := fun p187 => c2713 h p157 p187 p302
  let n292 : ¬ e292 x := fun p292 => c2718 h p157 p292 p302
  let n294 : ¬ e294 x := fun p294 => c2719 h p157 p294 p302
  let n300 : ¬ e300 x := fun p300 => c2720 h p157 p300 p302
  let n195 : ¬ e195 x := fun p195 => c2714 h p157 p195 p302
  let n199 : ¬ e199 x := fun p199 => c2715 h p157 p199 p302
  let n185 : ¬ e185 x := fun p185 => c4921 h p185 n195 n183 n317 n153 n145 n143 n141 n318 n314 n312 n306 n304 p151
  let p193 : e193 x := Classical.byContradiction fun n193 => c4918 h n193 n185 n195 n187 n183 n317 n153 n147 n145 n143 n141 n318 n314 n312 n306 n304 p151
  let p43 : e43 x := Classical.byContradiction fun n43 => c5454 h n43 p193 p302 n304 p151 n93 n63 n42 n64 p157 n79
  let n95 : ¬ e95 x := fun p95 => c306 h p43 p95
  let n4 : ¬ e4 x := fun p4 => c2263 h p4 p43 p151
  let n291 : ¬ e291 x := fun p291 => c2476 h p43 p157 p291
  let n13 : ¬ e13 x := fun p13 => c2317 h p13 p43 p302
  let n11 : ¬ e11 x := fun p11 => c2301 h p11 p43 p302
  let n15 : ¬ e15 x := fun p15 => c2351 h p15 p43 p302
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let p8 : e8 x := Classical.byContradiction fun n8 => c5 h n4 n8 n11 n13 n15
  let n83 : ¬ e83 x := fun p83 => c2272 h p10 p83 p302
  let n81 : ¬ e81 x := fun p81 => c2269 h p8 p81 p151
  c4920 h n185 n81 n291 n95 n93 n83 n39 n199 n195 n300 n294 n292 n187 n183 n317 n299 n198 n197 n153 n147 n145 n143 n141 n107 n105 n103 n101 n75 n54 n42 n318 n314 n312 n306 n282 n304 p151 n117

theorem c5456 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → e157 x → (¬ e141 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n64 p157 n141 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n308 : ¬ e308 x := fun p308 => c5427 h p308 p157 n141 n153 n135
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n272 : ¬ e272 x := fun p272 => c1758 h p157 p272
  let n232 : ¬ e232 x := fun p232 => c1756 h p157 p232
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n155 : ¬ e155 x := fun p155 => c1725 h p155 p157
  let n148 : ¬ e148 x := fun p148 => c1631 h p148 p157
  let n147 : ¬ e147 x := fun p147 => c1621 h p147 p157
  let n145 : ¬ e145 x := fun p145 => c1597 h p145 p157
  let n144 : ¬ e144 x := fun p144 => c1587 h p144 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let p42 : e42 x := Classical.byContradiction fun n42 => c5455 h n42 n64 p157 n141 n153 n79 n137
  let n21 : ¬ e21 x := fun p21 => c99 h p21 p42
  let n22 : ¬ e22 x := fun p22 => c103 h p22 p42
  let n23 : ¬ e23 x := fun p23 => c106 h p23 p42
  let n24 : ¬ e24 x := fun p24 => c107 h p24 p42
  let n25 : ¬ e25 x := fun p25 => c108 h p25 p42
  let n27 : ¬ e27 x := fun p27 => c112 h p27 p42
  let n28 : ¬ e28 x := fun p28 => c120 h p28 p42
  let n29 : ¬ e29 x := fun p29 => c129 h p29 p42
  let n30 : ¬ e30 x := fun p30 => c135 h p30 p42
  let n31 : ¬ e31 x := fun p31 => c145 h p31 p42
  let n85 : ¬ e85 x := fun p85 => c273 h p42 p85
  let n87 : ¬ e87 x := fun p87 => c274 h p42 p87
  let n93 : ¬ e93 x := fun p93 => c275 h p42 p93
  let n95 : ¬ e95 x := fun p95 => c276 h p42 p95
  let n97 : ¬ e97 x := fun p97 => c277 h p42 p97
  let n109 : ¬ e109 x := fun p109 => c278 h p42 p109
  let n121 : ¬ e121 x := fun p121 => c279 h p42 p121
  let n122 : ¬ e122 x := fun p122 => c280 h p42 p122
  let n123 : ¬ e123 x := fun p123 => c281 h p42 p123
  let n125 : ¬ e125 x := fun p125 => c282 h p42 p125
  let n127 : ¬ e127 x := fun p127 => c283 h p42 p127
  let n215 : ¬ e215 x := fun p215 => c294 h p42 p215
  let n223 : ¬ e223 x := fun p223 => c295 h p42 p223
  let n309 : ¬ e309 x := fun p309 => c300 h p42 p309
  let n142 : ¬ e142 x := fun p142 => c2467 h p42 p142 p157
  let n146 : ¬ e146 x := fun p146 => c2468 h p42 p146 p157
  let p151 : e151 x := Classical.byContradiction fun n151 => c4936 h p42 n151 n137 n135 n309 n308
  let p124 : e124 x := Classical.byContradiction fun n124 => c3027 h n21 n24 n148 n146 n123 n121 n122 n124 n54 n141 n142 n57 n143 n144 n60 n145 n147
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n126 : ¬ e126 x := fun p126 => c1272 h p126 p151
  let n156 : ¬ e156 x := fun p156 => c1645 h p151 p156
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n263 : ¬ e263 x := fun p263 => c1673 h p151 p263
  let n278 : ¬ e278 x := fun p278 => c1676 h p151 p278
  let n238 : ¬ e238 x := fun p238 => c1244 h p124 p238
  let n71 : ¬ e71 x := fun p71 => c4933 h p71 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let p32 : e32 x := Classical.byContradiction fun n32 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n26 : ¬ e26 x := fun p26 => c109 h p26 p32
  let n81 : ¬ e81 x := fun p81 => c153 h p32 p81
  let n83 : ¬ e83 x := fun p83 => c154 h p32 p83
  let p59 : e59 x := Classical.byContradiction fun n59 => c3018 h n21 n23 n60 n22 n62 n24 n25 n26 n52 n53 n54 n55 n56 n57 n58 n59 n61
  let n264 : ¬ e264 x := fun p264 => c4932 h p264 n81 n83 n97 n95 n93 p151 n137 n135
  let n154 : ¬ e154 x := fun p154 => c514 h p59 p154
  let n237 : ¬ e237 x := fun p237 => c516 h p59 p237
  let n277 : ¬ e277 x := fun p277 => c517 h p59 p277
  let p271 : e271 x := Classical.byContradiction fun n271 => c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278
  let p128 : e128 x := Classical.byContradiction fun n128 => c3029 h n128 n27 n155 n156 n30 n127 n154 n125 n126 n54 n141 n69 n153 n143 n72 n144 n142
  let n231 : ¬ e231 x := fun p231 => c2116 h p231 p271
  let n224 : ¬ e224 x := fun p224 => c1303 h p128 p224
  c44 h n28 n125 n223 n31 n127 n224 n52 n141 n231 n55 n143 n232 n70 n153 n237 n73 n155 n238

theorem c5457 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e119 x) → (¬ e118 x) → (¬ e114 x) → (¬ e110 x) → (¬ e109 x) → (¬ e66 x) → (¬ e63 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → False :=
  fun p93 n119 n118 n114 n110 n109 n66 n63 n120 n116 n115 n113 n78 n75 n72 n69 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n112 : ¬ e112 x := fun p112 => c797 h p93 p112
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c5458 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e123 x) → (¬ e93 x) → (¬ e119 x) → (¬ e151 x) → e77 x → (¬ e109 x) → (¬ e66 x) → (¬ e63 x) → (¬ e44 x) → (¬ e43 x) → (¬ e42 x) → (¬ e40 x) → (¬ e39 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n95 n123 n93 n119 n151 p77 n109 n66 n63 n44 n43 n42 n40 n39 n308 p157 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n309 : ¬ e309 x := fun p309 => c5444 h p309 n118 n119 n93 n42 p157
  let n121 : ¬ e121 x := fun p121 => c5441 h p121 n39 n43 p77 n119 n93 n42 p157 n79
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let p175 : e175 x := Classical.byContradiction fun n175 => c5435 h n95 n40 n121 n175 n39 n309 n123 n43 n119 n151 n93 n63 n42 n308 p157 n79 n137
  let n96 : ¬ e96 x := fun p96 => c5432 h p96 n95 n40 n43 p77 n119 n93 p157 n79
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n112 : ¬ e112 x := fun p112 => c1084 h p112 p175
  let n41 : ¬ e41 x := fun p41 => c4197 h n118 n39 n109 n96 n113 n104 n103 n101 n69 n54 n75 n95 n93 n120 n119 n116 n115 n112 n111 n78 n72 p41 n117 n63 n42
  c4052 h n39 n40 n96 n93 n113 n104 n103 n101 n69 n56 n55 n54 n52 n75 n43 n95 n44 n220 n159 n120 n119 n116 n115 n112 n111 n80 n78 n72 n66 n79 n41 n76 n117 n63 n42

theorem c5459 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e119 x) → (¬ e118 x) → (¬ e114 x) → (¬ e110 x) → (¬ e109 x) → (¬ e66 x) → (¬ e63 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → False :=
  fun p95 n119 n118 n114 n110 n109 n66 n63 n120 n116 n115 n113 n78 n75 n72 n69 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n111 : ¬ e111 x := fun p111 => c851 h p95 p111
  let n112 : ¬ e112 x := fun p112 => c852 h p95 p112
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c5460 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e119 x) → (¬ e151 x) → e77 x → (¬ e114 x) → (¬ e110 x) → (¬ e109 x) → (¬ e66 x) → (¬ e63 x) → (¬ e44 x) → (¬ e43 x) → (¬ e42 x) → (¬ e40 x) → (¬ e39 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n119 n151 p77 n114 n110 n109 n66 n63 n44 n43 n42 n40 n39 n308 p157 n79 n137 =>
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n93 : ¬ e93 x := fun p93 => c5457 h p93 n119 n118 n114 n110 n109 n66 n63 n120 n116 n115 n113 n78 n75 n72 n69
  let n95 : ¬ e95 x := fun p95 => c5459 h p95 n119 n118 n114 n110 n109 n66 n63 n120 n116 n115 n113 n78 n75 n72 n69
  let n96 : ¬ e96 x := fun p96 => c5432 h p96 n95 n40 n43 p77 n119 n93 p157 n79
  let p123 : e123 x := Classical.byContradiction fun n123 => c5458 h n95 n123 n93 n119 n151 p77 n109 n66 n63 n44 n43 n42 n40 n39 n308 p157 n79 n137
  let p208 : e208 x := Classical.byContradiction fun n208 => c5445 h n40 n39 n208 n96 n95 n43 p77 n119 n93 n42 p157 n79
  c1226 h p123 p208

theorem c5461 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → e77 x → (¬ e114 x) → (¬ e315 x) → (¬ e110 x) → (¬ e109 x) → (¬ e66 x) → (¬ e63 x) → (¬ e44 x) → (¬ e43 x) → (¬ e42 x) → (¬ e40 x) → (¬ e39 x) → (¬ e308 x) → e157 x → (¬ e79 x) → (¬ e137 x) → False :=
  fun n151 p77 n114 n315 n110 n109 n66 n63 n44 n43 n42 n40 n39 n308 p157 n79 n137 =>
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let p119 : e119 x := Classical.byContradiction fun n119 => c5460 h n119 n151 p77 n114 n110 n109 n66 n63 n44 n43 n42 n40 n39 n308 p157 n79 n137
  let n309 : ¬ e309 x := fun p309 => c1166 h p119 p309
  c4795 h p119 n315 n151 n137 n135 n309 n308

theorem c5462 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e141 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun p157 n141 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n308 : ¬ e308 x := fun p308 => c5427 h p308 p157 n141 n153 n135
  let p64 : e64 x := Classical.byContradiction fun n64 => c5456 h n64 p157 n141 n153 n79 n137
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n42 : ¬ e42 x := fun p42 => c272 h p42 p64
  let n43 : ¬ e43 x := fun p43 => c302 h p43 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n63 : ¬ e63 x := fun p63 => c544 h p63 p64
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n110 : ¬ e110 x := fun p110 => c558 h p64 p110
  let n315 : ¬ e315 x := fun p315 => c564 h p64 p315
  let n114 : ¬ e114 x := fun p114 => c2524 h p64 p114 p157
  let p77 : e77 x := Classical.byContradiction fun n77 => c4947 h p64 n77 p157 n42 n79
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let p151 : e151 x := Classical.byContradiction fun n151 => c5461 h n151 p77 n114 n315 n110 n109 n66 n63 n44 n43 n42 n40 n39 n308 p157 n79 n137
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c5464 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e308 x) → (¬ e151 x) → e63 x → (¬ e119 x) → (¬ e42 x) → (¬ e157 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n76 n308 n151 p63 n119 n42 n157 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n175 : ¬ e175 x := fun p175 => c5210 h n76 n153 p175 n157 n119 n159 n151 n64 n42 n39 n137 n135 n79 n117
  let p309 : e309 x := Classical.byContradiction fun n309 => c5208 h n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n46 : ¬ e46 x := fun p46 => c379 h p46 p309
  c4114 h p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42

theorem c5465 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e151 x) → e63 x → (¬ e119 x) → (¬ e42 x) → (¬ e157 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n308 n151 p63 n119 n42 n157 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5464 h n76 n308 n151 p63 n119 n42 n157 n153 n79 n137
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n309 : ¬ e309 x := fun p309 => c4666 h p309 p76 n42
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let p175 : e175 x := Classical.byContradiction fun n175 => c5208 h n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n115 : ¬ e115 x := fun p115 => c1126 h p115 p175
  let n155 : ¬ e155 x := fun p155 => c1729 h p155 p175
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n199 : ¬ e199 x := fun p199 => c1871 h p175 p199
  let n276 : ¬ e276 x := fun p276 => c1881 h p175 p276
  let n278 : ¬ e278 x := fun p278 => c1882 h p175 p278
  let n280 : ¬ e280 x := fun p280 => c1883 h p175 p280
  let n316 : ¬ e316 x := fun p316 => c1890 h p175 p316
  let n318 : ¬ e318 x := fun p318 => c1891 h p175 p318
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  c4848 h p113 n318 n199 n195 n191 n316 n155 n153 n319 n197 n157 n159 n151 n315 n189

theorem c5466 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → (¬ e119 x) → (¬ e157 x) → (¬ e153 x) → (¬ e135 x) → False :=
  fun p308 n119 n157 n153 n135 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let p93 : e93 x := Classical.byContradiction fun n93 => c5280 h n93 n135 p308
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n107 : ¬ e107 x := fun p107 => c793 h p93 p107
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n115 : ¬ e115 x := fun p115 => c798 h p93 p115
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let p183 : e183 x := Classical.byContradiction fun n183 => c5309 h n153 n183 p93 n157 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let p179 : e179 x := Classical.byContradiction fun n179 => c5300 h p183 n119 n179 n115 n111 n107 n99 n97 p308 n117
  c2345 h p13 p179 p308

theorem c5467 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → (¬ e119 x) → (¬ e42 x) → (¬ e141 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun p63 n119 n42 n141 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n157 : ¬ e157 x := fun p157 => c5462 h p157 n141 n153 n79 n137
  let n308 : ¬ e308 x := fun p308 => c5466 h p308 n119 n157 n153 n135
  let p151 : e151 x := Classical.byContradiction fun n151 => c5465 h n308 n151 p63 n119 n42 n157 n153 n79 n137
  let n309 : ¬ e309 x := fun p309 => c1686 h p151 p309
  let p76 : e76 x := Classical.byContradiction fun n76 => c5103 h n76 n157 p151 p63 n137 n135 n309 n308 n117
  c4913 h n141 p76 n157 p151 n137 n135 n309 n308 n117

theorem c5468 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e63 x) → (¬ e119 x) → (¬ e42 x) → (¬ e157 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n151 n63 n119 n42 n157 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n308 : ¬ e308 x := fun p308 => c5466 h p308 n119 n157 n153 n135
  let p309 : e309 x := Classical.byContradiction fun n309 => c5095 h n153 n157 n151 n63 n137 n135 n309 n308 n117
  let n46 : ¬ e46 x := fun p46 => c379 h p46 p309
  let n76 : ¬ e76 x := fun p76 => c4666 h p309 p76 n42
  c4114 h p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42

theorem c5469 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e119 x) → (¬ e42 x) → (¬ e141 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n119 n42 n141 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n157 : ¬ e157 x := fun p157 => c5462 h p157 n141 n153 n79 n137
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n308 : ¬ e308 x := fun p308 => c5466 h p308 n119 n157 n153 n135
  let n63 : ¬ e63 x := fun p63 => c5467 h p63 n119 n42 n141 n153 n79 n137
  let p151 : e151 x := Classical.byContradiction fun n151 => c5468 h n151 n63 n119 n42 n157 n153 n79 n137
  let n309 : ¬ e309 x := fun p309 => c1686 h p151 p309
  c4915 h n157 n42 p151 n63 n137 n135 n309 n308 n117

theorem c5470 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e309 x) → e119 x → (¬ e137 x) → (¬ e135 x) → (¬ e151 x) → False :=
  fun n309 p119 n137 n135 n151 =>
  let p308 : e308 x := Classical.byContradiction fun n308 => c5021 h p119 n151 n137 n135 n309 n308
  let p93 : e93 x := Classical.byContradiction fun n93 => c5280 h n93 n135 p308
  let n13 : ¬ e13 x := fun p13 => c2330 h p13 p119 p308
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  c2773 h n11 n10 n13

theorem c5471 {x : ℕ → ℤ} (h : OddEvenBad x) : e119 x → (¬ e137 x) → False :=
  fun p119 n137 =>
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n151 : ¬ e151 x := fun p151 => c1155 h p119 p151
  let n309 : ¬ e309 x := fun p309 => c1166 h p119 p309
  c5470 h n309 p119 n137 n135 n151

theorem c5472 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → (¬ e308 x) → (¬ e157 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → False :=
  fun p42 n308 n157 n137 n135 n309 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n151 : ¬ e151 x := fun p151 => c4930 h n157 p42 p151 n137 n135 n309 n308 n117
  c4936 h p42 n151 n137 n135 n309 n308

theorem c5473 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n141 n153 n79 n137 =>
  let n119 : ¬ e119 x := fun p119 => c5471 h p119 n137
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n157 : ¬ e157 x := fun p157 => c5462 h p157 n141 n153 n79 n137
  let n308 : ¬ e308 x := fun p308 => c5466 h p308 n119 n157 n153 n135
  let p42 : e42 x := Classical.byContradiction fun n42 => c5469 h n119 n42 n141 n153 n79 n137
  let n309 : ¬ e309 x := fun p309 => c300 h p42 p309
  c5472 h p42 n308 n157 n137 n135 n309

theorem c5474 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e42 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n151 n42 n153 n79 n137 =>
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n119 : ¬ e119 x := fun p119 => c5471 h p119 n137
  let p141 : e141 x := Classical.byContradiction fun n141 => c5473 h n141 n153 n79 n137
  let n157 : ¬ e157 x := fun p157 => c1517 h p141 p157
  let n308 : ¬ e308 x := fun p308 => c5466 h p308 n119 n157 n153 n135
  let p63 : e63 x := Classical.byContradiction fun n63 => c5468 h n151 n63 n119 n42 n157 n153 n79 n137
  c5465 h n308 n151 p63 n119 n42 n157 n153 n79 n137

theorem c5475 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e42 x) → (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n42 n153 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n119 : ¬ e119 x := fun p119 => c5471 h p119 n137
  let p141 : e141 x := Classical.byContradiction fun n141 => c5473 h n141 n153 n79 n137
  let n157 : ¬ e157 x := fun p157 => c1517 h p141 p157
  let n308 : ¬ e308 x := fun p308 => c5466 h p308 n119 n157 n153 n135
  let n319 : ¬ e319 x := fun p319 => c1554 h p141 p319
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  let n307 : ¬ e307 x := fun p307 => c1550 h p141 p307
  let n303 : ¬ e303 x := fun p303 => c1549 h p141 p303
  let n297 : ¬ e297 x := fun p297 => c1548 h p141 p297
  let n291 : ¬ e291 x := fun p291 => c1546 h p141 p291
  let n279 : ¬ e279 x := fun p279 => c1545 h p141 p279
  let n274 : ¬ e274 x := fun p274 => c1542 h p141 p274
  let n273 : ¬ e273 x := fun p273 => c1541 h p141 p273
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n197 : ¬ e197 x := fun p197 => c1531 h p141 p197
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n189 : ¬ e189 x := fun p189 => c1528 h p141 p189
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n182 : ¬ e182 x := fun p182 => c1526 h p141 p182
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n177 : ¬ e177 x := fun p177 => c1524 h p141 p177
  let n174 : ¬ e174 x := fun p174 => c1523 h p141 p174
  let n173 : ¬ e173 x := fun p173 => c1522 h p141 p173
  let n169 : ¬ e169 x := fun p169 => c1521 h p141 p169
  let n165 : ¬ e165 x := fun p165 => c1520 h p141 p165
  let n159 : ¬ e159 x := fun p159 => c1519 h p141 p159
  let n155 : ¬ e155 x := fun p155 => c1516 h p141 p155
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n125 : ¬ e125 x := fun p125 => c1249 h p125 p141
  let n121 : ¬ e121 x := fun p121 => c1195 h p121 p141
  let n107 : ¬ e107 x := fun p107 => c1033 h p107 p141
  let n103 : ¬ e103 x := fun p103 => c976 h p103 p141
  let n101 : ¬ e101 x := fun p101 => c928 h p101 p141
  let n55 : ¬ e55 x := fun p55 => c470 h p55 p141
  let n52 : ¬ e52 x := fun p52 => c424 h p52 p141
  let p151 : e151 x := Classical.byContradiction fun n151 => c5474 h n151 n42 n153 n79 n137
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n161 : ¬ e161 x := fun p161 => c1648 h p151 p161
  let n162 : ¬ e162 x := fun p162 => c1649 h p151 p162
  let n163 : ¬ e163 x := fun p163 => c1650 h p151 p163
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n178 : ¬ e178 x := fun p178 => c1659 h p151 p178
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n243 : ¬ e243 x := fun p243 => c1667 h p151 p243
  let n269 : ¬ e269 x := fun p269 => c1675 h p151 p269
  let n280 : ¬ e280 x := fun p280 => c1677 h p151 p280
  let n287 : ¬ e287 x := fun p287 => c1679 h p151 p287
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n309 : ¬ e309 x := fun p309 => c1686 h p151 p309
  let n17 : ¬ e17 x := fun p17 => c2371 h p17 p141 p151
  let n18 : ¬ e18 x := fun p18 => c2380 h p18 p141 p151
  let n20 : ¬ e20 x := fun p20 => c2399 h p20 p141 p151
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p63 : e63 x := Classical.byContradiction fun n63 => c4915 h n157 n42 p151 n63 n137 n135 n309 n308 n117
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n48 : ¬ e48 x := fun p48 => c380 h p48 p63
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let p76 : e76 x := Classical.byContradiction fun n76 => c5103 h n76 n157 p151 p63 n137 n135 n309 n308 n117
  let n164 : ¬ e164 x := fun p164 => c1795 h p164 p302
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n200 : ¬ e200 x := fun p200 => c2675 h p141 p200 p302
  let n300 : ¬ e300 x := fun p300 => c2678 h p141 p300 p302
  let n183 : ¬ e183 x := fun p183 => c2672 h p141 p183 p302
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n298 : ¬ e298 x := fun p298 => c2016 h p187 p298
  let n176 : ¬ e176 x := fun p176 => c2591 h p76 p176 p187
  let p184 : e184 x := Classical.byContradiction fun n184 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let n252 : ¬ e252 x := fun p252 => c1998 h p184 p252
  let n292 : ¬ e292 x := fun p292 => c1999 h p184 p292
  let n24 : ¬ e24 x := fun p24 => c2407 h p24 p184 p187
  let n10 : ¬ e10 x := fun p10 => c2284 h p10 p141 p184
  let n296 : ¬ e296 x := fun p296 => c5105 h p296 n292 p187 n199 n300 n183 n291 n274 n273 n181 n147 n145 n107 n103 n101 n299 n279 n197 n157 p151 n137 n117
  let n31 : ¬ e31 x := fun p31 => c3331 h p31 n10 p302
  let p113 : e113 x := Classical.byContradiction fun n113 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n270 : ¬ e270 x := fun p270 => c2644 h p113 p141 p270
  let n244 : ¬ e244 x := fun p244 => c2648 h p113 p184 p244
  let n95 : ¬ e95 x := fun p95 => c5104 h p95 n105 n274 n273 n147 n145 n107 n279 n157 p151 n137 n117
  let p28 : e28 x := Classical.byContradiction fun n28 => c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258
  let n19 : ¬ e19 x := fun p19 => c2384 h p19 p28 p76
  let p16 : e16 x := Classical.byContradiction fun n16 => c6 h n16 n17 n18 n19 n20
  let n21 : ¬ e21 x := fun p21 => c2352 h p16 p21 p63
  let p180 : e180 x := Classical.byContradiction fun n180 => c28 h n21 n161 n162 n24 n163 n164 n39 n173 n174 n42 n175 n176 n45 n177 n178 n48 n179 n180
  let p13 : e13 x := Classical.byContradiction fun n13 => c4905 h p180 n13 p151
  let n288 : ¬ e288 x := fun p288 => c2343 h p13 p151 p288
  let p93 : e93 x := Classical.byContradiction fun n93 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280

theorem c5476 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n153 n79 n137 =>
  let n119 : ¬ e119 x := fun p119 => c5471 h p119 n137
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let p141 : e141 x := Classical.byContradiction fun n141 => c5473 h n141 n153 n79 n137
  let n157 : ¬ e157 x := fun p157 => c1517 h p141 p157
  let n308 : ¬ e308 x := fun p308 => c5466 h p308 n119 n157 n153 n135
  let p42 : e42 x := Classical.byContradiction fun n42 => c5475 h n42 n153 n79 n137
  let n309 : ¬ e309 x := fun p309 => c300 h p42 p309
  c5472 h p42 n308 n157 n137 n135 n309

theorem c5477 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e309 x) → (¬ e308 x) → (¬ e42 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n309 n308 n42 n79 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5476 h n153 n79 n137
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n151 : ¬ e151 x := fun p151 => c4449 h p153 n141 p151 n135 n308 n157
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n119 : ¬ e119 x := fun p119 => c5471 h p119 n137
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n76 : ¬ e76 x := fun p76 => c5019 h p153 n119 p76 n135
  let n175 : ¬ e175 x := fun p175 => c4480 h p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n63 : ¬ e63 x := fun p63 => c5208 h n175 n157 n151 p63 n137 n135 n309 n308 n117
  let p109 : e109 x := Classical.byContradiction fun n109 => c5091 h n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let p75 : e75 x := Classical.byContradiction fun n75 => c4792 h p153 n75 n76 n157 n240 n78 n55 n54 n52 n46 n40 n39 n43 n159 n151 n63 n42 n137 n135 n117 n308
  c4524 h n64 n43 p153 p75 n137 n151 n135 n46 n308 n76 n157 n117

theorem c5478 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e42 x) → (¬ e79 x) → (¬ e137 x) → False :=
  fun n308 n42 n79 n137 =>
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n119 : ¬ e119 x := fun p119 => c5471 h p119 n137
  let p153 : e153 x := Classical.byContradiction fun n153 => c5476 h n153 n79 n137
  let n76 : ¬ e76 x := fun p76 => c5019 h p153 n119 p76 n135
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n159 : ¬ e159 x := fun p159 => c5371 h p159 n308
  let p309 : e309 x := Classical.byContradiction fun n309 => c5477 h n309 n308 n42 n79 n137
  let n46 : ¬ e46 x := fun p46 => c379 h p46 p309
  let n233 : ¬ e233 x := fun p233 => c2122 h p233 p309
  c4479 h p309 n137 n233 n159 n240 n239 n147 n145 n61 n58 n46 n79 n76 n157

theorem c5479 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e153 x → (¬ e137 x) → False :=
  fun p308 p153 n137 =>
  let n117 : ¬ e117 x := fun p117 => c5393 h p117
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n119 : ¬ e119 x := fun p119 => c5471 h p119 n137
  let n135 : ¬ e135 x := fun p135 => c5405 h p135 n137
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let p93 : e93 x := Classical.byContradiction fun n93 => c5280 h n93 n135 p308
  let n181 : ¬ e181 x := fun p181 => c2697 h p153 p181 p308
  let n185 : ¬ e185 x := fun p185 => c2700 h p153 p185 p308
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n311 : ¬ e311 x := fun p311 => c2709 h p153 p308 p311
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  let n183 : ¬ e183 x := fun p183 => c5300 h p183 n119 n179 n115 n111 n107 n99 n97 p308 n117
  let p293 : e293 x := Classical.byContradiction fun n293 => c3408 h n183 p13 n293 n121 n81 p308 p153
  let n195 : ¬ e195 x := fun p195 => c5295 h p195 n183 n141 n147 p13 n121 p308
  let n313 : ¬ e313 x := fun p313 => c2201 h p293 p313
  let p298 : e298 x := Classical.byContradiction fun n298 => c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298
  let p187 : e187 x := Classical.byContradiction fun n187 => c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141
  c2016 h p187 p298


end Erdos789.Ten
