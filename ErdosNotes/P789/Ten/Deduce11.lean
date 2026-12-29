import ErdosNotes.P789.Ten.Deduce10

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c5075 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e64 x) → (¬ e153 x) → (¬ e76 x) → e127 x → (¬ e119 x) → (¬ e157 x) → (¬ e159 x) → (¬ e151 x) → (¬ e137 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n239 n64 n153 n76 p127 n119 n157 n159 n151 n137 n79 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n238 : ¬ e238 x := fun p238 => c1294 h p127 p238
  let n236 : ¬ e236 x := fun p236 => c1293 h p127 p236
  let n155 : ¬ e155 x := fun p155 => c1283 h p127 p155
  let n115 : ¬ e115 x := fun p115 => c1114 h p115 p127
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n73 : ¬ e73 x := fun p73 => c659 h p73 p127
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  c4836 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n235 n76 n157 n119 n240 n159 n151 n64 n117 n79

theorem c5076 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e76 x) → (¬ e39 x) → (¬ e93 x) → e127 x → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e135 x) → (¬ e79 x) → False :=
  fun p239 n76 n39 n93 p127 n119 n157 n42 n159 n135 n79 =>
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  c5074 h p239 n75 n76 n39 n93 p127 n119 n157 n42 n159 n135 n79

theorem c5077 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e173 x) → (¬ e76 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n173 n76 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p127 : e127 x := Classical.byContradiction fun n127 => c5073 h n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n93 : ¬ e93 x := fun p93 => c4647 h p93 p127 n151 n137 n109
  let n39 : ¬ e39 x := fun p39 => c4699 h p127 p39 n63
  let n239 : ¬ e239 x := fun p239 => c5076 h p239 n76 n39 n93 p127 n119 n157 n42 n159 n135 n79
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n155 : ¬ e155 x := fun p155 => c1283 h p127 p155
  let n115 : ¬ e115 x := fun p115 => c1114 h p115 p127
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n55 : ¬ e55 x := fun p55 => c466 h p55 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let p64 : e64 x := Classical.byContradiction fun n64 => c5075 h n239 n64 n153 n76 p127 n119 n157 n159 n151 n137 n79 n117
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let p75 : e75 x := Classical.byContradiction fun n75 => c5045 h n75 n115 p64 n43 n39 n155 n173 n153 n240 n76 n111 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  c4349 h p127 n111 n115 n155 n277 n275 n109 n55 n52 n49 n43 n40 n159 n119 n137 p75 n151 n135 n79 n157 n76 n117 n153 n46

theorem c5078 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e76 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n173 n76 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let p127 : e127 x := Classical.byContradiction fun n127 => c5073 h n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n272 : ¬ e272 x := fun p272 => c1299 h p127 p272
  let n268 : ¬ e268 x := fun p268 => c1297 h p127 p268
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n232 : ¬ e232 x := fun p232 => c1292 h p127 p232
  let n228 : ¬ e228 x := fun p228 => c1290 h p127 p228
  let n220 : ¬ e220 x := fun p220 => c1288 h p127 p220
  let n143 : ¬ e143 x := fun p143 => c1279 h p127 p143
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n55 : ¬ e55 x := fun p55 => c466 h p55 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5077 h n153 n173 n76 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let p64 : e64 x := Classical.byContradiction fun n64 => c5060 h n64 n43 n173 p153 n240 n76 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p75 : e75 x := Classical.byContradiction fun n75 => c5025 h n75 p153 n173 p127 n307 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  c4520 h p127 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117

theorem c5079 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → e173 x → (¬ e239 x) → (¬ e76 x) → e127 x → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n153 p173 n239 n76 p127 n119 n157 n42 n159 n151 n63 n137 n135 n79 n117 =>
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n39 : ¬ e39 x := fun p39 => c4699 h p127 p39 n63
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n160 : ¬ e160 x := fun p160 => c1286 h p127 p160
  let n156 : ¬ e156 x := fun p156 => c1284 h p127 p156
  let n155 : ¬ e155 x := fun p155 => c1283 h p127 p155
  let n152 : ¬ e152 x := fun p152 => c1282 h p127 p152
  let n115 : ¬ e115 x := fun p115 => c1114 h p115 p127
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n66 : ¬ e66 x := fun p66 => c568 h p66 p127
  let n55 : ¬ e55 x := fun p55 => c466 h p55 p127
  let n44 : ¬ e44 x := fun p44 => c343 h p44 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let p64 : e64 x := Classical.byContradiction fun n64 => c5075 h n239 n64 n153 n76 p127 n119 n157 n159 n151 n137 n79 n117
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n154 : ¬ e154 x := fun p154 => c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153
  let n75 : ¬ e75 x := fun p75 => c4488 h p173 p75 n159 n55 n52 n119 n43 n135 n79 n76 n157 n117
  let n41 : ¬ e41 x := fun p41 => c3973 h n75 n154 n160 n156 n152 p64 n155 n159 n79 n151 n157 p41 n76 n153 n46 n63
  c4163 h n75 n154 n160 n159 n156 n155 n152 n150 n80 n78 n72 n69 n66 n56 n55 n54 n52 n44 n40 n39 n79 n151 n157 n41 n43 n76 n153 n63 n42

theorem c5080 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n76 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let p127 : e127 x := Classical.byContradiction fun n127 => c5073 h n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c4699 h p127 p39 n63
  let n93 : ¬ e93 x := fun p93 => c4647 h p93 p127 n151 n137 n109
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n55 : ¬ e55 x := fun p55 => c466 h p55 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n239 : ¬ e239 x := fun p239 => c5076 h p239 n76 n39 n93 p127 n119 n157 n42 n159 n135 n79
  let p173 : e173 x := Classical.byContradiction fun n173 => c5078 h n173 n76 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let p153 : e153 x := Classical.byContradiction fun n153 => c5079 h n153 p173 n239 n76 p127 n119 n157 n42 n159 n151 n63 n137 n135 n79 n117
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let p64 : e64 x := Classical.byContradiction fun n64 => c4603 h p173 p153 n64 n79 n76
  let n75 : ¬ e75 x := fun p75 => c4488 h p173 p75 n159 n55 n52 n119 n43 n135 n79 n76 n157 n117
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  c4792 h p153 n75 n76 n157 n240 n78 n55 n54 n52 n46 n40 n39 n43 n159 n151 n63 n42 n137 n135 n117 n308

theorem c5081 {x : ℕ → ℤ} (h : OddEvenBad x) : e76 x → (¬ e155 x) → (¬ e42 x) → (¬ e115 x) → (¬ e119 x) → (¬ e151 x) → (¬ e137 x) → (¬ e159 x) → e127 x → (¬ e135 x) → (¬ e109 x) → (¬ e39 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun p76 n155 n42 n115 n119 n151 n137 n159 p127 n135 n109 n39 n157 n117 n63 =>
  let p153 : e153 x := Classical.byContradiction fun n153 => c4648 h p127 n155 n115 n119 n159 n151 n137 n39 n153 n135 n109 p76 n157 n117 n63 n42
  c5019 h p153 n119 p76 n135

theorem c5082 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p127 : e127 x := Classical.byContradiction fun n127 => c5073 h n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n115 : ¬ e115 x := fun p115 => c1114 h p115 p127
  let n155 : ¬ e155 x := fun p155 => c1283 h p127 p155
  let n39 : ¬ e39 x := fun p39 => c4699 h p127 p39 n63
  let p76 : e76 x := Classical.byContradiction fun n76 => c5080 h n76 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  c5081 h p76 n155 n42 n115 n119 n151 n137 n159 p127 n135 n109 n39 n157 n117 n63

theorem c5083 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → e307 x → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n64 p307 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c4988 h p153 p307 n119 n157 n159 n135 n117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n76 : ¬ e76 x := fun p76 => c4657 h p307 n119 p76 n42
  let n120 : ¬ e120 x := fun p120 => c1188 h p120 p307
  let n93 : ¬ e93 x := fun p93 => c821 h p93 p307
  let n94 : ¬ e94 x := fun p94 => c841 h p94 p307
  let n104 : ¬ e104 x := fun p104 => c1015 h p104 p307
  let n39 : ¬ e39 x := fun p39 => c208 h p39 p307
  let n103 : ¬ e103 x := fun p103 => c990 h p103 p307
  let n96 : ¬ e96 x := fun p96 => c902 h p96 p307
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  let n101 : ¬ e101 x := fun p101 => c944 h p101 p307
  let n102 : ¬ e102 x := fun p102 => c964 h p102 p307
  let n239 : ¬ e239 x := fun p239 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n240 : ¬ e240 x := fun p240 => c2138 h p240 p307
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n189 : ¬ e189 x := fun p189 => c3810 h n235 n239 n157 p189 n151 n76 n117 n153
  let n43 : ¬ e43 x := fun p43 => c327 h p43 p307
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n318 : ¬ e318 x := fun p318 => c2238 h p307 p318
  let n316 : ¬ e316 x := fun p316 => c2237 h p307 p316
  let n155 : ¬ e155 x := fun p155 => c1738 h p155 p307
  let p177 : e177 x := Classical.byContradiction fun n177 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let p46 : e46 x := Classical.byContradiction fun n46 => c4110 h p307 n189 n240 n318 n316 n155 n315 n159 n137 n239 n119 n64 n151 n79 n157 n76 n117 n153 n46
  c376 h p46 p177

theorem c5084 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p307 : e307 x := Classical.byContradiction fun n307 => c5082 h n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c208 h p39 p307
  let n40 : ¬ e40 x := fun p40 => c244 h p40 p307
  let n43 : ¬ e43 x := fun p43 => c327 h p43 p307
  let n52 : ¬ e52 x := fun p52 => c432 h p52 p307
  let n55 : ¬ e55 x := fun p55 => c479 h p55 p307
  let n93 : ¬ e93 x := fun p93 => c821 h p93 p307
  let n94 : ¬ e94 x := fun p94 => c841 h p94 p307
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  let n96 : ¬ e96 x := fun p96 => c902 h p96 p307
  let n101 : ¬ e101 x := fun p101 => c944 h p101 p307
  let n102 : ¬ e102 x := fun p102 => c964 h p102 p307
  let n103 : ¬ e103 x := fun p103 => c990 h p103 p307
  let n104 : ¬ e104 x := fun p104 => c1015 h p104 p307
  let n120 : ¬ e120 x := fun p120 => c1188 h p120 p307
  let n141 : ¬ e141 x := fun p141 => c1550 h p141 p307
  let n143 : ¬ e143 x := fun p143 => c1579 h p143 p307
  let n155 : ¬ e155 x := fun p155 => c1738 h p155 p307
  let n181 : ¬ e181 x := fun p181 => c1952 h p181 p307
  let n183 : ¬ e183 x := fun p183 => c1989 h p183 p307
  let n191 : ¬ e191 x := fun p191 => c2048 h p191 p307
  let n195 : ¬ e195 x := fun p195 => c2069 h p195 p307
  let n199 : ¬ e199 x := fun p199 => c2082 h p199 p307
  let n240 : ¬ e240 x := fun p240 => c2138 h p240 p307
  let n267 : ¬ e267 x := fun p267 => c2158 h p267 p307
  let n268 : ¬ e268 x := fun p268 => c2160 h p268 p307
  let n271 : ¬ e271 x := fun p271 => c2164 h p271 p307
  let n272 : ¬ e272 x := fun p272 => c2166 h p272 p307
  let n288 : ¬ e288 x := fun p288 => c2188 h p288 p307
  let n291 : ¬ e291 x := fun p291 => c2194 h p291 p307
  let n300 : ¬ e300 x := fun p300 => c2206 h p300 p307
  let n316 : ¬ e316 x := fun p316 => c2237 h p307 p316
  let n318 : ¬ e318 x := fun p318 => c2238 h p307 p318
  let n76 : ¬ e76 x := fun p76 => c4657 h p307 n119 p76 n42
  let n153 : ¬ e153 x := fun p153 => c4988 h p153 p307 n119 n157 n159 n135 n117
  let n239 : ¬ e239 x := fun p239 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n189 : ¬ e189 x := fun p189 => c3810 h n235 n239 n157 p189 n151 n76 n117 n153
  let p64 : e64 x := Classical.byContradiction fun n64 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let p75 : e75 x := Classical.byContradiction fun n75 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n173 : ¬ e173 x := fun p173 => c4359 h p173 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  c3863 h p75 p64 n157 n189 n318 n316 n300 n291 n288 n272 n271 n268 n267 n199 n195 n191 n183 n181 n159 n155 n151 n143 n141 n119 n103 n101 n95 n93 n175 n173 n315 n135 n117 n153

theorem c5085 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e64 x) → (¬ e153 x) → (¬ e76 x) → e175 x → (¬ e119 x) → (¬ e157 x) → (¬ e159 x) → (¬ e151 x) → (¬ e137 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n239 n64 n153 n76 p175 n119 n157 n159 n151 n137 n79 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1883 h p175 p280
  let n278 : ¬ e278 x := fun p278 => c1882 h p175 p278
  let n276 : ¬ e276 x := fun p276 => c1881 h p175 p276
  let n240 : ¬ e240 x := fun p240 => c1877 h p175 p240
  let n238 : ¬ e238 x := fun p238 => c1876 h p175 p238
  let n236 : ¬ e236 x := fun p236 => c1875 h p175 p236
  let n155 : ¬ e155 x := fun p155 => c1729 h p155 p175
  let n115 : ¬ e115 x := fun p115 => c1126 h p115 p175
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n73 : ¬ e73 x := fun p73 => c670 h p73 p175
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  c4836 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n235 n76 n157 n119 n240 n159 n151 n64 n117 n79

theorem c5086 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e39 x) → (¬ e76 x) → e175 x → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e135 x) → (¬ e79 x) → False :=
  fun p239 n39 n76 p175 n119 n157 n42 n159 n135 n79 =>
  let n54 : ¬ e54 x := fun p54 => c455 h p54 p175
  let n43 : ¬ e43 x := fun p43 => c320 h p43 p175
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  c4826 h p239 p175 n75 n76 n157 n119 n43 n159 n54 n39 n42 n135 n79

theorem c5087 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → (¬ e153 x) → (¬ e76 x) → e175 x → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p64 n153 n76 p175 n119 n157 n42 n159 n151 n63 n79 n117 =>
  let n155 : ¬ e155 x := fun p155 => c1729 h p155 p175
  let n115 : ¬ e115 x := fun p115 => c1126 h p115 p175
  let n43 : ¬ e43 x := fun p43 => c320 h p43 p175
  let p75 : e75 x := Classical.byContradiction fun n75 => c4793 h p175 n153 n75 n76 n157 p64 n43 n159 n151 n63 n42 n117 n79
  c4160 h p175 n115 p75 n155 n159 p64 n119 n151 n157 n117 n153

theorem c5088 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e76 x) → e175 x → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n153 n76 p175 n119 n157 n42 n159 n151 n63 n137 n135 n79 n117 =>
  let n43 : ¬ e43 x := fun p43 => c320 h p43 p175
  let n64 : ¬ e64 x := fun p64 => c5087 h p64 n153 n76 p175 n119 n157 n42 n159 n151 n63 n79 n117
  let p239 : e239 x := Classical.byContradiction fun n239 => c5085 h n239 n64 n153 n76 p175 n119 n157 n159 n151 n137 n79 n117
  let p39 : e39 x := Classical.byContradiction fun n39 => c5086 h p239 n39 n76 p175 n119 n157 n42 n159 n135 n79
  let n28 : ¬ e28 x := fun p28 => c118 h p28 p39
  let n46 : ¬ e46 x := fun p46 => c175 h p39 p46
  c4615 h p175 n43 n151 p39 n64 n135 n46 n28 n63

theorem c5089 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → e175 x → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n76 p175 n119 n157 n42 n159 n151 n63 n137 n135 n79 n117 =>
  let n115 : ¬ e115 x := fun p115 => c1126 h p115 p175
  let n73 : ¬ e73 x := fun p73 => c670 h p73 p175
  let p153 : e153 x := Classical.byContradiction fun n153 => c5088 h n153 n76 p175 n119 n157 n42 n159 n151 n63 n137 n135 n79 n117
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  c4480 h p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117

theorem c5090 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e113 x) → (¬ e153 x) → e76 x → (¬ e280 x) → (¬ e278 x) → (¬ e276 x) → (¬ e155 x) → (¬ e115 x) → (¬ e111 x) → (¬ e109 x) → (¬ e119 x) → (¬ e157 x) → (¬ e159 x) → (¬ e151 x) → (¬ e117 x) → False :=
  fun p93 n113 n153 p76 n280 n278 n276 n155 n115 n111 n109 n119 n157 n159 n151 n117 =>
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n275 : ¬ e275 x := fun p275 => c818 h p93 p275
  let n277 : ¬ e277 x := fun p277 => c2562 h p76 p93 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c5091 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p175 : e175 x := Classical.byContradiction fun n175 => c5084 h n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n43 : ¬ e43 x := fun p43 => c320 h p43 p175
  let n54 : ¬ e54 x := fun p54 => c455 h p54 p175
  let n66 : ¬ e66 x := fun p66 => c578 h p66 p175
  let n95 : ¬ e95 x := fun p95 => c865 h p95 p175
  let n96 : ¬ e96 x := fun p96 => c893 h p96 p175
  let n103 : ¬ e103 x := fun p103 => c983 h p103 p175
  let n104 : ¬ e104 x := fun p104 => c1011 h p104 p175
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n115 : ¬ e115 x := fun p115 => c1126 h p115 p175
  let n120 : ¬ e120 x := fun p120 => c1182 h p120 p175
  let n152 : ¬ e152 x := fun p152 => c1690 h p152 p175
  let n155 : ¬ e155 x := fun p155 => c1729 h p155 p175
  let n156 : ¬ e156 x := fun p156 => c1745 h p156 p175
  let n160 : ¬ e160 x := fun p160 => c1777 h p160 p175
  let n276 : ¬ e276 x := fun p276 => c1881 h p175 p276
  let n278 : ¬ e278 x := fun p278 => c1882 h p175 p278
  let n280 : ¬ e280 x := fun p280 => c1883 h p175 p280
  let p76 : e76 x := Classical.byContradiction fun n76 => c5089 h n76 p175 n119 n157 n42 n159 n151 n63 n137 n135 n79 n117
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n113 : ¬ e113 x := fun p113 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n94 : ¬ e94 x := fun p94 => c4651 h p94 n160 n156 n152 n111 n66 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n158 n78 n75 n72 n69 n157 n117 n63
  let n101 : ¬ e101 x := fun p101 => c4659 h p101 n113 n280 n278 n276 n155 n115 n111 n119 n159 n151 n153 n109 n279 n157 n117
  let n102 : ¬ e102 x := fun p102 => c4650 h p102 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117
  let n93 : ¬ e93 x := fun p93 => c5090 h p93 n113 n153 p76 n280 n278 n276 n155 n115 n111 n109 n119 n157 n159 n151 n117
  let p39 : e39 x := Classical.byContradiction fun n39 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n28 : ¬ e28 x := fun p28 => c118 h p28 p39
  let n46 : ¬ e46 x := fun p46 => c175 h p39 p46
  let n64 : ¬ e64 x := fun p64 => c179 h p39 p64
  c4615 h p175 n43 n151 p39 n64 n135 n46 n28 n63

theorem c5092 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e173 x) → (¬ e155 x) → (¬ e153 x) → (¬ e175 x) → (¬ e315 x) → (¬ e76 x) → (¬ e70 x) → (¬ e64 x) → (¬ e46 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n239 n173 n155 n153 n175 n315 n76 n70 n64 n46 n157 n151 n137 n135 n309 n308 n117 =>
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n123 : ¬ e123 x := fun p123 => c4334 h p123 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46
  let p303 : e303 x := Classical.byContradiction fun n303 => c4333 h n123 n303 n46 n153 n173 n117 n315 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76
  let n73 : ¬ e73 x := fun p73 => c675 h p73 p303
  let n236 : ¬ e236 x := fun p236 => c2125 h p236 p303
  let n238 : ¬ e238 x := fun p238 => c2134 h p238 p303
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c5093 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e155 x) → (¬ e75 x) → (¬ e153 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n173 n155 n75 n153 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p109 : e109 x := Classical.byContradiction fun n109 => c5091 h n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n76 : ¬ e76 x := fun p76 => c3622 h p76 n119 p109 n117
  let n175 : ¬ e175 x := fun p175 => c5089 h n76 p175 n119 n157 n42 n159 n151 n63 n137 n135 n79 n117
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n80 : ¬ e80 x := fun p80 => c745 h p80 p109
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let n44 : ¬ e44 x := fun p44 => c339 h p44 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let p239 : e239 x := Classical.byContradiction fun n239 => c5092 h n239 n173 n155 n153 n175 n315 n76 n70 n64 n46 n157 n151 n137 n135 n309 n308 n117
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let p41 : e41 x := Classical.byContradiction fun n41 => c4101 h n39 p239 n120 n104 n103 n96 n80 n55 n54 n44 n95 n75 n43 n119 n79 n41 n76 n42
  c4376 h n173 p239 n64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42

theorem c5094 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e153 x) → (¬ e240 x) → (¬ e76 x) → (¬ e64 x) → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p173 n153 n240 n76 n64 n119 n157 n42 n159 n151 n137 n135 n79 n117 =>
  let n111 : ¬ e111 x := fun p111 => c1063 h p111 p173
  c5056 h n64 p173 n153 n240 n76 n111 n119 n157 n42 n159 n151 n137 n135 n79 n117

theorem c5095 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let p109 : e109 x := Classical.byContradiction fun n109 => c5091 h n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n76 : ¬ e76 x := fun p76 => c3622 h p76 n119 p109 n117
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n175 : ¬ e175 x := fun p175 => c5089 h n76 p175 n119 n157 n42 n159 n151 n63 n137 n135 n79 n117
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let n173 : ¬ e173 x := fun p173 => c5094 h p173 n153 n240 n76 n64 n119 n157 n42 n159 n151 n137 n135 n79 n117
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let p239 : e239 x := Classical.byContradiction fun n239 => c5092 h n239 n173 n155 n153 n175 n315 n76 n70 n64 n46 n157 n151 n137 n135 n309 n308 n117
  let p75 : e75 x := Classical.byContradiction fun n75 => c5093 h n173 n155 n75 n153 n157 n151 n63 n137 n135 n309 n308 n117
  c689 h p75 p239

theorem c5096 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun n63 n137 n135 n309 n308 n117 p1 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n151 : ¬ e151 x := fun p151 => c4934 h p151 n63 n137 n135 n309 n308 n117 p1
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n157 : ¬ e157 x := fun p157 => c4954 h p157 n63 n137 n135 n309 n308 n117 p1
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p109 : e109 x := Classical.byContradiction fun n109 => c5091 h n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n76 : ¬ e76 x := fun p76 => c3622 h p76 n119 p109 n117
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5095 h n153 n157 n151 n63 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let p75 : e75 x := Classical.byContradiction fun n75 => c4792 h p153 n75 n76 n157 n240 n78 n55 n54 n52 n46 n40 n39 n43 n159 n151 n63 n42 n137 n135 n117 n308
  c4524 h n64 n43 p153 p75 n137 n151 n135 n46 n308 n76 n157 n117

theorem c5097 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → e193 x → (¬ e102 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e76 x) → (¬ e75 x) → (¬ e70 x) → (¬ e69 x) → e302 x → e151 x → e63 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun p44 p193 n102 n113 n104 n103 n101 n76 n75 n70 n69 p302 p151 p63 n79 n117 =>
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n220 : ¬ e220 x := fun p220 => c1666 h p151 p220
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n218 : ¬ e218 x := fun p218 => c1665 h p151 p218
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n85 : ¬ e85 x := fun p85 => c331 h p44 p85
  let n86 : ¬ e86 x := fun p86 => c332 h p44 p86
  let n87 : ¬ e87 x := fun p87 => c333 h p44 p87
  let n88 : ¬ e88 x := fun p88 => c334 h p44 p88
  let n93 : ¬ e93 x := fun p93 => c335 h p44 p93
  let n94 : ¬ e94 x := fun p94 => c336 h p44 p94
  let n95 : ¬ e95 x := fun p95 => c337 h p44 p95
  let n96 : ¬ e96 x := fun p96 => c338 h p44 p96
  let n27 : ¬ e27 x := fun p27 => c2409 h p27 p44 p151
  let p30 : e30 x := Classical.byContradiction fun n30 => c3025 h n88 n114 n27 n30 n86 n116 n85 n87 n54 n101 n102 n69 n103 n104 n72 n113 n115
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n11 : ¬ e11 x := fun p11 => c2296 h p11 p30 p302
  let n10 : ¬ e10 x := fun p10 => c2271 h p10 p30 p302
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let p217 : e217 x := Classical.byContradiction fun n217 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  c2348 h p13 p193 p217

theorem c5098 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e193 x → (¬ e199 x) → (¬ e183 x) → (¬ e198 x) → (¬ e197 x) → (¬ e75 x) → e151 x → e63 x → False :=
  fun p28 p193 n199 n183 n198 n197 n75 p151 p63 =>
  let n200 : ¬ e200 x := fun p200 => c2057 h p193 p200
  let n184 : ¬ e184 x := fun p184 => c1996 h p184 p193
  let n181 : ¬ e181 x := fun p181 => c1939 h p181 p193
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n174 : ¬ e174 x := fun p174 => c1656 h p151 p174
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n176 : ¬ e176 x := fun p176 => c2419 h p28 p151 p176
  let n182 : ¬ e182 x := fun p182 => c2423 h p28 p182 p193
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c5099 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e28 x) → (¬ e71 x) → (¬ e53 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e52 x) → e151 x → e63 x → False :=
  fun p41 n28 n71 n53 n70 n69 n56 n55 n52 p151 p63 =>
  let n74 : ¬ e74 x := fun p74 => c681 h p74 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n29 : ¬ e29 x := fun p29 => c128 h p29 p41
  let n32 : ¬ e32 x := fun p32 => c2438 h p32 p41 p63
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let n31 : ¬ e31 x := fun p31 => c2434 h p31 p41 p63
  c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73

theorem c5100 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e41 x) → (¬ e44 x) → (¬ e59 x) → (¬ e77 x) → (¬ e53 x) → (¬ e76 x) → (¬ e75 x) → (¬ e62 x) → (¬ e61 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e56 x) → (¬ e55 x) → (¬ e52 x) → e151 x → e63 x → (¬ e79 x) → False :=
  fun n43 n41 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 p151 p63 n79 =>
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let p46 : e46 x := Classical.byContradiction fun n46 => c4803 h n46 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n43 n80 n78 p63 n42 n79
  let p40 : e40 x := Classical.byContradiction fun n40 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  c212 h p40 p46

theorem c5101 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e302 x → (¬ e304 x) → e151 x → e63 x → (¬ e79 x) → (¬ e117 x) → e1 x → False :=
  fun p157 p302 n304 p151 p63 n79 n117 p1 =>
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n145 : ¬ e145 x := fun p145 => c1597 h p145 p157
  let n147 : ¬ e147 x := fun p147 => c1621 h p147 p157
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n77 : ¬ e77 x := fun p77 => c2257 h p1 p77 p157
  let n317 : ¬ e317 x := fun p317 => c2694 h p151 p157 p317
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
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
  let p43 : e43 x := Classical.byContradiction fun n43 => c5100 h n43 n41 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 p151 p63 n79
  let n93 : ¬ e93 x := fun p93 => c305 h p43 p93
  let n95 : ¬ e95 x := fun p95 => c306 h p43 p95
  let n4 : ¬ e4 x := fun p4 => c2263 h p4 p43 p151
  let n13 : ¬ e13 x := fun p13 => c2317 h p13 p43 p302
  let n11 : ¬ e11 x := fun p11 => c2301 h p11 p43 p302
  let n15 : ¬ e15 x := fun p15 => c2351 h p15 p43 p302
  let n291 : ¬ e291 x := fun p291 => c2476 h p43 p157 p291
  let p8 : e8 x := Classical.byContradiction fun n8 => c5 h n4 n8 n11 n13 n15
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let n81 : ¬ e81 x := fun p81 => c2269 h p8 p81 p151
  let n83 : ¬ e83 x := fun p83 => c2272 h p10 p83 p302
  c4920 h n185 n81 n291 n95 n93 n83 n39 n199 n195 n300 n294 n292 n187 n183 n317 n299 n198 n197 n153 n147 n145 n143 n141 n107 n105 n103 n101 n75 n54 n42 n318 n314 n312 n306 n282 n304 p151 n117

theorem c5102 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → (¬ e141 x) → (¬ e153 x) → (¬ e143 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e304 x) → e151 x → e63 x → False :=
  fun p197 n141 n153 n143 n318 n314 n312 n306 n304 p151 p63 =>
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n145 : ¬ e145 x := fun p145 => c1601 h p145 p197
  let n181 : ¬ e181 x := fun p181 => c1941 h p181 p197
  let n183 : ¬ e183 x := fun p183 => c1973 h p183 p197
  let n193 : ¬ e193 x := fun p193 => c2055 h p193 p197
  let n195 : ¬ e195 x := fun p195 => c2065 h p195 p197
  let n317 : ¬ e317 x := fun p317 => c2519 h p63 p197 p317
  c4047 h n317 n195 n193 n181 n145 n183 n318 n314 n312 n306 n304 n143 n141 p151 n303 n153

theorem c5103 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e157 x) → e151 x → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n76 n157 p151 p63 n137 n135 n309 n308 n117 =>
  let n153 : ¬ e153 x := fun p153 => c4887 h p153 n157 p151 n135 n308
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n143 : ¬ e143 x := fun p143 => c3787 h p151 p143 n135 n157 n159 n308
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n307 : ¬ e307 x := fun p307 => c1685 h p151 p307
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n141 : ¬ e141 x := fun p141 => c4927 h p141 n153 n157 n76 n109 n64 p302 p151 n137 n309 n79 n117
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  let n197 : ¬ e197 x := fun p197 => c5102 h p197 n141 n153 n143 n318 n314 n312 n306 n304 p151 p63
  let p70 : e70 x := Classical.byContradiction fun n70 => c4928 h n197 n70 n157 n76 n109 n64 p151 n137 n135 n309 n308 n117
  let p183 : e183 x := Classical.byContradiction fun n183 => c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n193 : ¬ e193 x := fun p193 => c628 h p70 p193
  let n299 : ¬ e299 x := fun p299 => c633 h p70 p299
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n296 : ¬ e296 x := fun p296 => c2534 h p70 p183 p296
  c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300

theorem c5104 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e105 x) → (¬ e274 x) → (¬ e273 x) → (¬ e147 x) → (¬ e145 x) → (¬ e107 x) → (¬ e279 x) → (¬ e157 x) → e151 x → (¬ e137 x) → (¬ e117 x) → False :=
  fun p95 n105 n274 n273 n147 n145 n107 n279 n157 p151 n137 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1677 h p151 p280
  let n269 : ¬ e269 x := fun p269 => c1675 h p151 p269
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n99 : ¬ e99 x := fun p99 => c846 h p95 p99
  let n270 : ¬ e270 x := fun p270 => c2624 h p95 p151 p270
  c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280

theorem c5105 {x : ℕ → ℤ} (h : OddEvenBad x) : e296 x → (¬ e292 x) → e187 x → (¬ e199 x) → (¬ e300 x) → (¬ e183 x) → (¬ e291 x) → (¬ e274 x) → (¬ e273 x) → (¬ e181 x) → (¬ e147 x) → (¬ e145 x) → (¬ e107 x) → (¬ e103 x) → (¬ e101 x) → (¬ e299 x) → (¬ e279 x) → (¬ e197 x) → (¬ e157 x) → e151 x → (¬ e137 x) → (¬ e117 x) → False :=
  fun p296 n292 p187 n199 n300 n183 n291 n274 n273 n181 n147 n145 n107 n103 n101 n299 n279 n197 n157 p151 n137 n117 =>
  let n287 : ¬ e287 x := fun p287 => c1679 h p151 p287
  let n280 : ¬ e280 x := fun p280 => c1677 h p151 p280
  let n269 : ¬ e269 x := fun p269 => c1675 h p151 p269
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n288 : ¬ e288 x := fun p288 => c2186 h p288 p296
  let n105 : ¬ e105 x := fun p105 => c2642 h p105 p187 p296
  let n95 : ¬ e95 x := fun p95 => c5104 h p95 n105 n274 n273 n147 n145 n107 n279 n157 p151 n137 n117
  let p93 : e93 x := Classical.byContradiction fun n93 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n270 : ¬ e270 x := fun p270 => c2612 h p93 p151 p270
  c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280

theorem c5106 {x : ℕ → ℤ} (h : OddEvenBad x) : e151 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun p151 n137 n135 n309 n308 n117 p1 =>
  let p63 : e63 x := Classical.byContradiction fun n63 => c5096 h n63 n137 n135 n309 n308 n117 p1
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n48 : ¬ e48 x := fun p48 => c380 h p48 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n161 : ¬ e161 x := fun p161 => c1648 h p151 p161
  let n162 : ¬ e162 x := fun p162 => c1649 h p151 p162
  let n163 : ¬ e163 x := fun p163 => c1650 h p151 p163
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n174 : ¬ e174 x := fun p174 => c1656 h p151 p174
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n178 : ¬ e178 x := fun p178 => c1659 h p151 p178
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n243 : ¬ e243 x := fun p243 => c1667 h p151 p243
  let n269 : ¬ e269 x := fun p269 => c1675 h p151 p269
  let n280 : ¬ e280 x := fun p280 => c1677 h p151 p280
  let n287 : ¬ e287 x := fun p287 => c1679 h p151 p287
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n307 : ¬ e307 x := fun p307 => c1685 h p151 p307
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n164 : ¬ e164 x := fun p164 => c1795 h p164 p302
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n157 : ¬ e157 x := fun p157 => c5101 h p157 p302 n304 p151 p63 n79 n117 p1
  let n153 : ¬ e153 x := fun p153 => c4887 h p153 n157 p151 n135 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5103 h n76 n157 p151 p63 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c419 h p52 p76
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let p141 : e141 x := Classical.byContradiction fun n141 => c4913 h n141 p76 n157 p151 n137 n135 n309 n308 n117
  let n55 : ¬ e55 x := fun p55 => c470 h p55 p141
  let n101 : ¬ e101 x := fun p101 => c928 h p101 p141
  let n103 : ¬ e103 x := fun p103 => c976 h p103 p141
  let n107 : ¬ e107 x := fun p107 => c1033 h p107 p141
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n182 : ¬ e182 x := fun p182 => c1526 h p141 p182
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n273 : ¬ e273 x := fun p273 => c1541 h p141 p273
  let n274 : ¬ e274 x := fun p274 => c1542 h p141 p274
  let n291 : ¬ e291 x := fun p291 => c1546 h p141 p291
  let n297 : ¬ e297 x := fun p297 => c1548 h p141 p297
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  let n17 : ¬ e17 x := fun p17 => c2371 h p17 p141 p151
  let n18 : ¬ e18 x := fun p18 => c2380 h p18 p141 p151
  let n20 : ¬ e20 x := fun p20 => c2399 h p20 p141 p151
  let n183 : ¬ e183 x := fun p183 => c2672 h p141 p183 p302
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n200 : ¬ e200 x := fun p200 => c2675 h p141 p200 p302
  let n300 : ¬ e300 x := fun p300 => c2678 h p141 p300 p302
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
  let n31 : ¬ e31 x := fun p31 => c3331 h p31 n10 p302
  let n296 : ¬ e296 x := fun p296 => c5105 h p296 n292 p187 n199 n300 n183 n291 n274 n273 n181 n147 n145 n107 n103 n101 n299 n279 n197 n157 p151 n137 n117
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

theorem c5107 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e46 x) → (¬ e123 x) → (¬ e127 x) → (¬ e43 x) → (¬ e175 x) → (¬ e307 x) → (¬ e303 x) → (¬ e59 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e62 x) → (¬ e61 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e56 x) → (¬ e55 x) → (¬ e52 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun n46 n123 n127 n43 n175 n307 n303 n59 n77 n53 n80 n78 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n151 p63 n137 n135 n309 n308 =>
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n48 : ¬ e48 x := fun p48 => c380 h p48 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n41 : ¬ e41 x := fun p41 => c4802 h p41 n46 n59 n77 n76 n75 n62 n61 n60 n58 n57 n80 n78 p63 n79
  let p40 : e40 x := Classical.byContradiction fun n40 => c4805 h n41 n127 n80 n77 n56 n53 n303 n52 n55 n40 n307 n78 n175 n123 n75 n76 n43 n151 n315 n189 n64 n54 n39 n42 n137 n135 n309 n308
  let n47 : ¬ e47 x := fun p47 => c213 h p40 p47
  let n49 : ¬ e49 x := fun p49 => c214 h p40 p49
  let n50 : ¬ e50 x := fun p50 => c215 h p40 p50
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c5108 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e125 x) → (¬ e95 x) → (¬ e93 x) → e28 x → e41 x → (¬ e40 x) → (¬ e127 x) → (¬ e43 x) → (¬ e102 x) → (¬ e220 x) → (¬ e212 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e151 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p191 n125 n95 n93 p28 p41 n40 n127 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n151 n109 n54 n42 n39 n135 n79 n117 =>
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n96 : ¬ e96 x := fun p96 => c4632 h p96 n93 n95 p191 n125 n127 n151 n135 n109
  let n208 : ¬ e208 x := fun p208 => c2425 h p28 p191 p208
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n211 : ¬ e211 x := fun p211 => c2461 h p41 p118 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5109 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e95 x) → (¬ e93 x) → e41 x → (¬ e40 x) → (¬ e43 x) → (¬ e102 x) → (¬ e220 x) → (¬ e212 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p167 n95 n93 p41 n40 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117 =>
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n96 : ¬ e96 x := fun p96 => c891 h p96 p167
  let n208 : ¬ e208 x := fun p208 => c1816 h p167 p208
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n211 : ¬ e211 x := fun p211 => c2461 h p41 p118 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5110 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e125 x) → (¬ e95 x) → (¬ e93 x) → e28 x → (¬ e165 x) → e41 x → (¬ e40 x) → e302 x → (¬ e127 x) → (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → (¬ e303 x) → (¬ e102 x) → (¬ e220 x) → (¬ e212 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n125 n95 n93 p28 n165 p41 n40 p302 n127 n43 n173 n175 n303 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n151 n315 n189 n109 n54 n42 n39 n135 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n167 : ¬ e167 x := fun p167 => c5109 h p167 n95 n93 p41 n40 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n191 : ¬ e191 x := fun p191 => c5108 h p191 n125 n95 n93 p28 p41 n40 n127 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n151 n109 n54 n42 n39 n135 n79 n117
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5111 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e93 x) → e28 x → (¬ e165 x) → e41 x → (¬ e40 x) → e302 x → (¬ e127 x) → (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → (¬ e303 x) → (¬ e102 x) → (¬ e220 x) → (¬ e212 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n95 n93 p28 n165 p41 n40 p302 n127 n43 n173 n175 n303 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n151 n315 n189 n109 n54 n42 n39 n135 n308 n117 =>
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p125 : e125 x := Classical.byContradiction fun n125 => c5110 h n125 n95 n93 p28 n165 p41 n40 p302 n127 n43 n173 n175 n303 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n151 n315 n189 n109 n54 n42 n39 n135 n308 n117
  let n96 : ¬ e96 x := fun p96 => c884 h p96 p125
  let n208 : ¬ e208 x := fun p208 => c1257 h p125 p208
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n211 : ¬ e211 x := fun p211 => c2461 h p41 p118 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5112 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → e193 x → e28 x → (¬ e165 x) → (¬ e199 x) → (¬ e183 x) → (¬ e316 x) → (¬ e304 x) → (¬ e127 x) → (¬ e173 x) → (¬ e175 x) → (¬ e307 x) → (¬ e303 x) → (¬ e198 x) → (¬ e197 x) → (¬ e78 x) → (¬ e75 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p95 p193 p28 n165 n199 n183 n316 n304 n127 n173 n175 n307 n303 n198 n197 n78 n75 n151 n315 n189 n54 n42 n39 n135 n308 =>
  let n182 : ¬ e182 x := fun p182 => c2423 h p28 p182 p193
  let n200 : ¬ e200 x := fun p200 => c2057 h p193 p200
  let n184 : ¬ e184 x := fun p184 => c1996 h p184 p193
  let n181 : ¬ e181 x := fun p181 => c1939 h p181 p193
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n174 : ¬ e174 x := fun p174 => c864 h p95 p174
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let p176 : e176 x := Classical.byContradiction fun n176 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  c2422 h p28 p176 p191

theorem c5113 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e93 x → (¬ e185 x) → (¬ e177 x) → (¬ e289 x) → (¬ e97 x) → e302 x → e157 x → (¬ e119 x) → (¬ e117 x) → False :=
  fun p191 p93 n185 n177 n289 n97 p302 p157 n119 n117 =>
  let n293 : ¬ e293 x := fun p293 => c2614 h p93 p157 p293
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n199 : ¬ e199 x := fun p199 => c2715 h p157 p199 p302
  let n300 : ¬ e300 x := fun p300 => c2720 h p157 p300 p302
  let n294 : ¬ e294 x := fun p294 => c2719 h p157 p294 p302
  let n187 : ¬ e187 x := fun p187 => c2713 h p157 p187 p302
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n290 : ¬ e290 x := fun p290 => c2618 h p93 p191 p290
  c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300

theorem c5114 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e177 x) → e41 x → (¬ e97 x) → (¬ e89 x) → (¬ e40 x) → e302 x → (¬ e127 x) → (¬ e111 x) → (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → e157 x → (¬ e119 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p193 n177 p41 n97 n89 n40 p302 n127 n111 n43 n173 n175 p157 n119 n151 p63 n137 n135 n308 n117 =>
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n29 : ¬ e29 x := fun p29 => c128 h p29 p41
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n31 : ¬ e31 x := fun p31 => c2434 h p31 p41 p63
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n32 : ¬ e32 x := fun p32 => c2438 h p32 p41 p63
  let p28 : e28 x := Classical.byContradiction fun n28 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n85 : ¬ e85 x := fun p85 => c123 h p28 p85
  let n165 : ¬ e165 x := fun p165 => c2459 h p41 p63 p165
  let n289 : ¬ e289 x := fun p289 => c266 h p41 p289
  let n86 : ¬ e86 x := fun p86 => c257 h p41 p86
  let n199 : ¬ e199 x := fun p199 => c2715 h p157 p199 p302
  let n183 : ¬ e183 x := fun p183 => c2712 h p157 p183 p302
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n95 : ¬ e95 x := fun p95 => c5112 h p95 p193 p28 n165 n199 n183 n316 n304 n127 n173 n175 n307 n303 n198 n197 n78 n75 n151 n315 n189 n54 n42 n39 n135 n308
  let p93 : e93 x := Classical.byContradiction fun n93 => c5111 h n95 n93 p28 n165 p41 n40 p302 n127 n43 n173 n175 n303 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n151 n315 n189 n109 n54 n42 n39 n135 n308 n117
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n129 : ¬ e129 x := fun p129 => c801 h p93 p129
  let n216 : ¬ e216 x := fun p216 => c812 h p93 p216
  let n265 : ¬ e265 x := fun p265 => c816 h p93 p265
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  let n88 : ¬ e88 x := fun p88 => c2507 h p63 p88 p93
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let p87 : e87 x := Classical.byContradiction fun n87 => c3025 h n88 n114 n27 n30 n86 n116 n85 n87 n54 n101 n102 n69 n103 n104 n72 n113 n115
  let n91 : ¬ e91 x := fun p91 => c772 h p87 p91
  let n191 : ¬ e191 x := fun p191 => c5113 h p191 p93 n185 n177 n289 n97 p302 p157 n119 n117
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n131 : ¬ e131 x := fun p131 => c1312 h p131 p167
  let n266 : ¬ e266 x := fun p266 => c1824 h p167 p266
  let n270 : ¬ e270 x := fun p270 => c1826 h p167 p270
  let n276 : ¬ e276 x := fun p276 => c1827 h p167 p276
  c3633 h n265 n270 n269 n111 n99 n266 n276 n137 n131 n97 n89 n129 n109 n91 n151 n275

theorem c5115 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e193 x) → (¬ e177 x) → e28 x → (¬ e165 x) → (¬ e289 x) → (¬ e97 x) → e302 x → (¬ e127 x) → (¬ e173 x) → (¬ e175 x) → e157 x → (¬ e119 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p95 n193 n177 p28 n165 n289 n97 p302 n127 n173 n175 p157 n119 n151 n315 n189 n54 n42 n39 n135 n308 n117 =>
  let n199 : ¬ e199 x := fun p199 => c2715 h p157 p199 p302
  let n195 : ¬ e195 x := fun p195 => c2714 h p157 p195 p302
  let n300 : ¬ e300 x := fun p300 => c2720 h p157 p300 p302
  let n294 : ¬ e294 x := fun p294 => c2719 h p157 p294 p302
  let n187 : ¬ e187 x := fun p187 => c2713 h p157 p187 p302
  let n183 : ¬ e183 x := fun p183 => c2712 h p157 p183 p302
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n155 : ¬ e155 x := fun p155 => c1725 h p155 p157
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n99 : ¬ e99 x := fun p99 => c846 h p95 p99
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n174 : ¬ e174 x := fun p174 => c864 h p95 p174
  let n293 : ¬ e293 x := fun p293 => c2626 h p95 p157 p293
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n176 : ¬ e176 x := fun p176 => c2422 h p28 p176 p191
  let n290 : ¬ e290 x := fun p290 => c2630 h p95 p191 p290
  let p185 : e185 x := Classical.byContradiction fun n185 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  let n181 : ¬ e181 x := fun p181 => c1935 h p181 p185
  let n184 : ¬ e184 x := fun p184 => c1994 h p184 p185
  let n317 : ¬ e317 x := fun p317 => c2008 h p185 p317
  let p182 : e182 x := Classical.byContradiction fun n182 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let p311 : e311 x := Classical.byContradiction fun n311 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  c1964 h p182 p311

theorem c5116 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e167 x) → e93 x → (¬ e193 x) → (¬ e177 x) → (¬ e165 x) → (¬ e289 x) → (¬ e97 x) → e302 x → (¬ e127 x) → (¬ e173 x) → (¬ e175 x) → (¬ e307 x) → (¬ e303 x) → e157 x → (¬ e119 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n167 p93 n193 n177 n165 n289 n97 p302 n127 n173 n175 n307 n303 p157 n119 n151 n315 n189 n135 n308 n117 =>
  let n317 : ¬ e317 x := fun p317 => c2616 h p93 p157 p317
  let n311 : ¬ e311 x := fun p311 => c2615 h p93 p157 p311
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n195 : ¬ e195 x := fun p195 => c2714 h p157 p195 p302
  let n183 : ¬ e183 x := fun p183 => c2712 h p157 p183 p302
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n155 : ¬ e155 x := fun p155 => c1725 h p155 p157
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let p181 : e181 x := Classical.byContradiction fun n181 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let p185 : e185 x := Classical.byContradiction fun n185 => c5113 h p191 p93 n185 n177 n289 n97 p302 p157 n119 n117
  c1935 h p181 p185

theorem c5117 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e177 x) → e41 x → (¬ e97 x) → (¬ e89 x) → (¬ e40 x) → e302 x → (¬ e127 x) → (¬ e111 x) → (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → e157 x → (¬ e119 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n177 p41 n97 n89 n40 p302 n127 n111 n43 n173 n175 p157 n119 n151 p63 n137 n135 n308 n117 =>
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n29 : ¬ e29 x := fun p29 => c128 h p29 p41
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n31 : ¬ e31 x := fun p31 => c2434 h p31 p41 p63
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n32 : ¬ e32 x := fun p32 => c2438 h p32 p41 p63
  let p28 : e28 x := Classical.byContradiction fun n28 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n165 : ¬ e165 x := fun p165 => c2459 h p41 p63 p165
  let n289 : ¬ e289 x := fun p289 => c266 h p41 p289
  let n255 : ¬ e255 x := fun p255 => c265 h p41 p255
  let n199 : ¬ e199 x := fun p199 => c2715 h p157 p199 p302
  let n195 : ¬ e195 x := fun p195 => c2714 h p157 p195 p302
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n257 : ¬ e257 x := fun p257 => c2518 h p63 p157 p257
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n259 : ¬ e259 x := fun p259 => c1757 h p157 p259
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n193 : ¬ e193 x := fun p193 => c5114 h p193 n177 p41 n97 n89 n40 p302 n127 n111 n43 n173 n175 p157 n119 n151 p63 n137 n135 n308 n117
  let n95 : ¬ e95 x := fun p95 => c5115 h p95 n193 n177 p28 n165 n289 n97 p302 n127 n173 n175 p157 n119 n151 n315 n189 n54 n42 n39 n135 n308 n117
  let p93 : e93 x := Classical.byContradiction fun n93 => c5111 h n95 n93 p28 n165 p41 n40 p302 n127 n43 n173 n175 n303 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n151 n315 n189 n109 n54 n42 n39 n135 n308 n117
  let p167 : e167 x := Classical.byContradiction fun n167 => c5116 h n167 p93 n193 n177 n165 n289 n97 p302 n127 n173 n175 n307 n303 p157 n119 n151 n315 n189 n135 n308 n117
  let n191 : ¬ e191 x := fun p191 => c1813 h p167 p191
  let n256 : ¬ e256 x := fun p256 => c1821 h p167 p256
  let n258 : ¬ e258 x := fun p258 => c1822 h p167 p258
  let n260 : ¬ e260 x := fun p260 => c1823 h p167 p260
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c5118 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → e302 x → (¬ e127 x) → (¬ e111 x) → (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → (¬ e77 x) → e157 x → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n123 p302 n127 n111 n43 n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let p46 : e46 x := Classical.byContradiction fun n46 => c5107 h n46 n123 n127 n43 n175 n307 n303 n59 n77 n53 n80 n78 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n151 p63 n137 n135 n309 n308
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let n89 : ¬ e89 x := fun p89 => c372 h p46 p89
  let n97 : ¬ e97 x := fun p97 => c373 h p46 p97
  let p41 : e41 x := Classical.byContradiction fun n41 => c4805 h n41 n127 n80 n77 n56 n53 n303 n52 n55 n40 n307 n78 n175 n123 n75 n76 n43 n151 n315 n189 n64 n54 n39 n42 n137 n135 n309 n308
  let p177 : e177 x := Classical.byContradiction fun n177 => c5117 h n177 p41 n97 n89 n40 p302 n127 n111 n43 n173 n175 p157 n119 n151 p63 n137 n135 n308 n117
  c376 h p46 p177

theorem c5119 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → (¬ e127 x) → (¬ e111 x) → (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → (¬ e77 x) → e157 x → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p302 n127 n111 n43 n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let p123 : e123 x := Classical.byContradiction fun n123 => c5118 h n123 p302 n127 n111 n43 n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117
  let n44 : ¬ e44 x := fun p44 => c341 h p44 p123
  let p46 : e46 x := Classical.byContradiction fun n46 => c4803 h n46 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n43 n80 n78 p63 n42 n79
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let n89 : ¬ e89 x := fun p89 => c372 h p46 p89
  let n97 : ¬ e97 x := fun p97 => c373 h p46 p97
  let n177 : ¬ e177 x := fun p177 => c376 h p46 p177
  let p41 : e41 x := Classical.byContradiction fun n41 => c4706 h n53 n41 n127 n189 n304 n316 n173 n77 n175 n40 n307 n303 n64 n315 n43 n151 n39 n135 n80 n78 n76 n75 n56 n55 n54 n52 n42 n308
  c5117 h n177 p41 n97 n89 n40 p302 n127 n111 n43 n173 n175 p157 n119 n151 p63 n137 n135 n308 n117

theorem c5120 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e93 x) → (¬ e304 x) → (¬ e316 x) → (¬ e191 x) → e41 x → (¬ e40 x) → (¬ e127 x) → (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → (¬ e303 x) → (¬ e102 x) → (¬ e220 x) → (¬ e212 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n95 n93 n304 n316 n191 p41 n40 n127 n43 n173 n175 n303 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n151 n315 n189 n54 n42 n39 n135 n308 n117 =>
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n167 : ¬ e167 x := fun p167 => c5109 h p167 n95 n93 p41 n40 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  let n208 : ¬ e208 x := fun p208 => c4365 h p208 n127 n191 n304 n167 n316 n173 n175 n189 n315 n307 n303 n151 n135 n308
  let p118 : e118 x := Classical.byContradiction fun n118 => c4429 h n304 n316 n42 n191 n173 n127 n95 n93 n167 n175 n119 n118 n102 n315 n307 n303 n94 n151 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n211 : ¬ e211 x := fun p211 => c2461 h p41 p118 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5121 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e304 x) → (¬ e316 x) → (¬ e191 x) → (¬ e165 x) → (¬ e127 x) → (¬ e173 x) → (¬ e175 x) → (¬ e307 x) → (¬ e303 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p95 n304 n316 n191 n165 n127 n173 n175 n307 n303 n151 n315 n189 n135 n308 =>
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5122 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e316 x) → (¬ e191 x) → e41 x → (¬ e97 x) → (¬ e89 x) → (¬ e40 x) → (¬ e127 x) → (¬ e111 x) → (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → e157 x → (¬ e119 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n304 n316 n191 p41 n97 n89 n40 n127 n111 n43 n173 n175 p157 n119 n151 p63 n137 n135 n308 n117 =>
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n29 : ¬ e29 x := fun p29 => c128 h p29 p41
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n31 : ¬ e31 x := fun p31 => c2434 h p31 p41 p63
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n32 : ¬ e32 x := fun p32 => c2438 h p32 p41 p63
  let p28 : e28 x := Classical.byContradiction fun n28 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n85 : ¬ e85 x := fun p85 => c123 h p28 p85
  let n165 : ¬ e165 x := fun p165 => c2459 h p41 p63 p165
  let n86 : ¬ e86 x := fun p86 => c257 h p41 p86
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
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
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n95 : ¬ e95 x := fun p95 => c5121 h p95 n304 n316 n191 n165 n127 n173 n175 n307 n303 n151 n315 n189 n135 n308
  let p93 : e93 x := Classical.byContradiction fun n93 => c5120 h n95 n93 n304 n316 n191 p41 n40 n127 n43 n173 n175 n303 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n151 n315 n189 n54 n42 n39 n135 n308 n117
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n129 : ¬ e129 x := fun p129 => c801 h p93 p129
  let n216 : ¬ e216 x := fun p216 => c812 h p93 p216
  let n265 : ¬ e265 x := fun p265 => c816 h p93 p265
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  let n88 : ¬ e88 x := fun p88 => c2507 h p63 p88 p93
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let n131 : ¬ e131 x := fun p131 => c1312 h p131 p167
  let n266 : ¬ e266 x := fun p266 => c1824 h p167 p266
  let n270 : ¬ e270 x := fun p270 => c1826 h p167 p270
  let n276 : ¬ e276 x := fun p276 => c1827 h p167 p276
  let p87 : e87 x := Classical.byContradiction fun n87 => c3025 h n88 n114 n27 n30 n86 n116 n85 n87 n54 n101 n102 n69 n103 n104 n72 n113 n115
  let p91 : e91 x := Classical.byContradiction fun n91 => c3633 h n265 n270 n269 n111 n99 n266 n276 n137 n131 n97 n89 n129 n109 n91 n151 n275
  c772 h p87 p91

theorem c5123 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e127 x) → (¬ e111 x) → (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → (¬ e77 x) → e157 x → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n123 n127 n111 n43 n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117 =>
  let n302 : ¬ e302 x := fun p302 => c5119 h p302 n127 n111 n43 n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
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
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let p46 : e46 x := Classical.byContradiction fun n46 => c5107 h n46 n123 n127 n43 n175 n307 n303 n59 n77 n53 n80 n78 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n151 p63 n137 n135 n309 n308
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let n89 : ¬ e89 x := fun p89 => c372 h p46 p89
  let n97 : ¬ e97 x := fun p97 => c373 h p46 p97
  let n177 : ¬ e177 x := fun p177 => c376 h p46 p177
  let p41 : e41 x := Classical.byContradiction fun n41 => c4805 h n41 n127 n80 n77 n56 n53 n303 n52 n55 n40 n307 n78 n175 n123 n75 n76 n43 n151 n315 n189 n64 n54 n39 n42 n137 n135 n309 n308
  let n29 : ¬ e29 x := fun p29 => c128 h p29 p41
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let n32 : ¬ e32 x := fun p32 => c2438 h p32 p41 p63
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let n31 : ¬ e31 x := fun p31 => c2434 h p31 p41 p63
  let p28 : e28 x := Classical.byContradiction fun n28 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n121 : ¬ e121 x := fun p121 => c124 h p28 p121
  let n191 : ¬ e191 x := fun p191 => c4154 h p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c5122 h n304 n316 n191 p41 n97 n89 n40 n127 n111 n43 n173 n175 p157 n119 n151 p63 n137 n135 n308 n117
  let n208 : ¬ e208 x := fun p208 => c3604 h p304 n309 n307 p208 n123 n308
  let n93 : ¬ e93 x := fun p93 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n95 : ¬ e95 x := fun p95 => c2627 h p95 p179 p304
  let p118 : e118 x := Classical.byContradiction fun n118 => c4427 h p304 n173 n123 n121 n95 n93 n175 n119 n137 n118 n102 n309 n307 n94 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n211 : ¬ e211 x := fun p211 => c2461 h p41 p118 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5124 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e111 x) → (¬ e43 x) → (¬ e71 x) → (¬ e59 x) → (¬ e77 x) → (¬ e102 x) → (¬ e53 x) → (¬ e220 x) → (¬ e218 x) → (¬ e212 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e62 x) → (¬ e61 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e56 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → e63 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun p123 n111 n43 n71 n59 n77 n102 n53 n220 n218 n212 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n62 n61 n60 n58 n57 n56 n55 n52 n119 p63 n79 n117 =>
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n30 : ¬ e30 x := fun p30 => c139 h p30 p123
  let n31 : ¬ e31 x := fun p31 => c151 h p31 p123
  let n44 : ¬ e44 x := fun p44 => c341 h p44 p123
  let n87 : ¬ e87 x := fun p87 => c778 h p87 p123
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n96 : ¬ e96 x := fun p96 => c883 h p96 p123
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  let n216 : ¬ e216 x := fun p216 => c1228 h p123 p216
  let p46 : e46 x := Classical.byContradiction fun n46 => c4803 h n46 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n43 n80 n78 p63 n42 n79
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n29 : ¬ e29 x := fun p29 => c128 h p29 p41
  let n86 : ¬ e86 x := fun p86 => c257 h p41 p86
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let n32 : ¬ e32 x := fun p32 => c2438 h p32 p41 p63
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let p28 : e28 x := Classical.byContradiction fun n28 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n85 : ¬ e85 x := fun p85 => c123 h p28 p85
  let p88 : e88 x := Classical.byContradiction fun n88 => c3025 h n88 n114 n27 n30 n86 n116 n85 n87 n54 n101 n102 n69 n103 n104 n72 n113 n115
  let n93 : ¬ e93 x := fun p93 => c2507 h p63 p88 p93
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n211 : ¬ e211 x := fun p211 => c2461 h p41 p118 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5125 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e43 x) → (¬ e59 x) → (¬ e77 x) → (¬ e102 x) → (¬ e53 x) → (¬ e220 x) → (¬ e212 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e62 x) → (¬ e61 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e56 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p127 n43 n59 n77 n102 n53 n220 n212 n120 n104 n103 n101 n80 n78 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n119 n151 p63 n137 n79 n117 =>
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n44 : ¬ e44 x := fun p44 => c343 h p44 p127
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n96 : ¬ e96 x := fun p96 => c885 h p96 p127
  let n208 : ¬ e208 x := fun p208 => c1287 h p127 p208
  let n93 : ¬ e93 x := fun p93 => c4647 h p93 p127 n151 n137 n109
  let p46 : e46 x := Classical.byContradiction fun n46 => c4803 h n46 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n43 n80 n78 p63 n42 n79
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n211 : ¬ e211 x := fun p211 => c2461 h p41 p118 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5126 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → (¬ e77 x) → e157 x → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n123 n43 n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n127 : ¬ e127 x := fun p127 => c5125 h p127 n43 n59 n77 n102 n53 n220 n212 n120 n104 n103 n101 n80 n78 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n119 n151 p63 n137 n79 n117
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let p111 : e111 x := Classical.byContradiction fun n111 => c5123 h n123 n127 n111 n43 n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117
  let n121 : ¬ e121 x := fun p121 => c1046 h p111 p121
  let n125 : ¬ e125 x := fun p125 => c1048 h p111 p125
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n177 : ¬ e177 x := fun p177 => c1065 h p111 p177
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c5127 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e173 x) → (¬ e175 x) → (¬ e77 x) → e157 x → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n43 n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117 =>
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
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
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p123 : e123 x := Classical.byContradiction fun n123 => c5126 h n123 n43 n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  c5124 h p123 n111 n43 n71 n59 n77 n102 n53 n220 n218 n212 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n62 n61 n60 n58 n57 n56 n55 n52 n119 p63 n79 n117

theorem c5128 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e175 x) → (¬ e77 x) → e157 x → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let p43 : e43 x := Classical.byContradiction fun n43 => c5127 h n43 n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117
  let n127 : ¬ e127 x := fun p127 => c311 h p43 p127
  let n302 : ¬ e302 x := fun p302 => c4990 h p43 n127 p302 n175 n109 n151 n135 n308
  c5053 h p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308

theorem c5129 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e77 x) → (¬ e102 x) → (¬ e53 x) → (¬ e220 x) → (¬ e212 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p173 n77 n102 n53 n220 n212 n120 n104 n103 n101 n80 n78 n76 n75 n56 n55 n52 n119 n54 n42 n39 n79 n117 =>
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n43 : ¬ e43 x := fun p43 => c319 h p43 p173
  let n93 : ¬ e93 x := fun p93 => c807 h p93 p173
  let n95 : ¬ e95 x := fun p95 => c863 h p95 p173
  let n96 : ¬ e96 x := fun p96 => c892 h p96 p173
  let n208 : ¬ e208 x := fun p208 => c1848 h p173 p208
  let p41 : e41 x := Classical.byContradiction fun n41 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n211 : ¬ e211 x := fun p211 => c2461 h p41 p118 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5130 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → e41 x → (¬ e40 x) → (¬ e208 x) → (¬ e96 x) → (¬ e95 x) → (¬ e43 x) → (¬ e102 x) → (¬ e220 x) → (¬ e212 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117 =>
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n211 : ¬ e211 x := fun p211 => c2461 h p41 p118 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5131 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun p157 n137 n135 n309 n308 n117 p1 =>
  let n151 : ¬ e151 x := fun p151 => c5106 h p151 n137 n135 n309 n308 n117 p1
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p63 : e63 x := Classical.byContradiction fun n63 => c5096 h n63 n137 n135 n309 n308 n117 p1
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n259 : ¬ e259 x := fun p259 => c1757 h p157 p259
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n77 : ¬ e77 x := fun p77 => c2257 h p1 p77 p157
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n257 : ¬ e257 x := fun p257 => c2518 h p63 p157 p257
  let n173 : ¬ e173 x := fun p173 => c5129 h p173 n77 n102 n53 n220 n212 n120 n104 n103 n101 n80 n78 n76 n75 n56 n55 n52 n119 n54 n42 n39 n79 n117
  let p175 : e175 x := Classical.byContradiction fun n175 => c5128 h n173 n175 n77 p157 n151 p63 n137 n135 n309 n308 n117
  let n43 : ¬ e43 x := fun p43 => c320 h p43 p175
  let n44 : ¬ e44 x := fun p44 => c351 h p44 p175
  let n95 : ¬ e95 x := fun p95 => c865 h p95 p175
  let n96 : ¬ e96 x := fun p96 => c893 h p96 p175
  let n179 : ¬ e179 x := fun p179 => c1867 h p175 p179
  let n187 : ¬ e187 x := fun p187 => c1868 h p175 p187
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n199 : ¬ e199 x := fun p199 => c1871 h p175 p199
  let n208 : ¬ e208 x := fun p208 => c1872 h p175 p208
  let n256 : ¬ e256 x := fun p256 => c1878 h p175 p256
  let n258 : ¬ e258 x := fun p258 => c1879 h p175 p258
  let n260 : ¬ e260 x := fun p260 => c1880 h p175 p260
  let n290 : ¬ e290 x := fun p290 => c1884 h p175 p290
  let n300 : ¬ e300 x := fun p300 => c1888 h p175 p300
  let p46 : e46 x := Classical.byContradiction fun n46 => c4803 h n46 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n43 n80 n78 p63 n42 n79
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let n97 : ¬ e97 x := fun p97 => c373 h p46 p97
  let n177 : ¬ e177 x := fun p177 => c376 h p46 p177
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n255 : ¬ e255 x := fun p255 => c265 h p41 p255
  let n289 : ¬ e289 x := fun p289 => c266 h p41 p289
  let p193 : e193 x := Classical.byContradiction fun n193 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n294 : ¬ e294 x := fun p294 => c2059 h p193 p294
  let p93 : e93 x := Classical.byContradiction fun n93 => c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n293 : ¬ e293 x := fun p293 => c2614 h p93 p157 p293
  c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300

theorem c5132 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e41 x) → (¬ e80 x) → (¬ e40 x) → (¬ e53 x) → (¬ e127 x) → (¬ e56 x) → (¬ e52 x) → (¬ e77 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n41 n80 n40 n53 n127 n56 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p44 : e44 x := Classical.byContradiction fun n44 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n123 : ¬ e123 x := fun p123 => c341 h p44 p123
  let n177 : ¬ e177 x := fun p177 => c352 h p44 p177
  let n235 : ¬ e235 x := fun p235 => c357 h p44 p235
  let n153 : ¬ e153 x := fun p153 => c4823 h n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let p303 : e303 x := Classical.byContradiction fun n303 => c4805 h n41 n127 n80 n77 n56 n53 n303 n52 n55 n40 n307 n78 n175 n123 n75 n76 n43 n151 n315 n189 n64 n54 n39 n42 n137 n135 n309 n308
  let p239 : e239 x := Classical.byContradiction fun n239 => c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  c4270 h p239 p303

theorem c5134 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e304 x) → (¬ e167 x) → (¬ e46 x) → (¬ e95 x) → (¬ e123 x) → (¬ e165 x) → (¬ e303 x) → (¬ e94 x) → (¬ e73 x) → (¬ e127 x) → (¬ e173 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n304 n167 n46 n95 n123 n165 n303 n94 n73 n127 n173 n76 n175 n157 n151 n315 n215 n189 n109 n64 n42 n39 n137 n135 n309 n308 n117 =>
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p239 : e239 x := Classical.byContradiction fun n239 => c4332 h n155 n123 n46 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153
  let p316 : e316 x := Classical.byContradiction fun n316 => c4833 h n95 n304 n167 n316 n165 n94 n73 n115 n307 n127 p239 n173 n153 n175 n76 n157 n119 n159 n151 n315 n215 n189 n109 n64 n39 n42 n135 n117 n308
  c4375 h p316 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n42

theorem c5135 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e167 x) → (¬ e46 x) → (¬ e95 x) → (¬ e123 x) → (¬ e165 x) → (¬ e303 x) → (¬ e227 x) → (¬ e134 x) → (¬ e94 x) → (¬ e73 x) → (¬ e40 x) → (¬ e127 x) → (¬ e101 x) → (¬ e103 x) → (¬ e52 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n304 n167 n46 n95 n123 n165 n303 n227 n134 n94 n73 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5134 h n153 n304 n167 n46 n95 n123 n165 n303 n94 n73 n127 n173 n76 n175 n157 n151 n315 n215 n189 n109 n64 n42 n39 n137 n135 n309 n308 n117
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let p121 : e121 x := Classical.byContradiction fun n121 => c4515 h n123 n304 n121 n40 n39 n173 n307 n303 n227 n134 n43 n309 n175 p153 n75 n137 n151 n135 n308 n76 n157 n42
  c4499 h p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42

theorem c5136 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e212 x) → (¬ e220 x) → (¬ e46 x) → (¬ e120 x) → (¬ e95 x) → (¬ e102 x) → (¬ e93 x) → (¬ e104 x) → (¬ e123 x) → (¬ e165 x) → e41 x → (¬ e40 x) → (¬ e127 x) → (¬ e101 x) → (¬ e103 x) → (¬ e52 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n212 n220 n46 n120 n95 n102 n93 n104 n123 n165 p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n227 : ¬ e227 x := fun p227 => c264 h p41 p227
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n73 : ¬ e73 x := fun p73 => c255 h p41 p73
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n167 : ¬ e167 x := fun p167 => c5109 h p167 n95 n93 p41 n40 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  let p304 : e304 x := Classical.byContradiction fun n304 => c5135 h n304 n167 n46 n95 n123 n165 n303 n227 n134 n94 n73 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n208 : ¬ e208 x := fun p208 => c3604 h p304 n309 n307 p208 n123 n308
  let n239 : ¬ e239 x := fun p239 => c4372 h n95 p304 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n117 n42
  let p96 : e96 x := Classical.byContradiction fun n96 => c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5036 h n239 n303 n155 n64 n153 n315 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n177 : ¬ e177 x := fun p177 => c894 h p96 p177
  c4823 h n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308

theorem c5137 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e46 x) → (¬ e95 x) → (¬ e123 x) → (¬ e165 x) → (¬ e303 x) → (¬ e134 x) → (¬ e94 x) → (¬ e73 x) → (¬ e127 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n46 n95 n123 n165 n303 n134 n94 n73 n127 n78 n75 n173 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p239 : e239 x := Classical.byContradiction fun n239 => c4332 h n155 n123 n46 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153
  let n141 : ¬ e141 x := fun p141 => c1536 h p141 p239
  let n142 : ¬ e142 x := fun p142 => c1558 h p142 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  let n316 : ¬ e316 x := fun p316 => c4375 h p316 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n42
  let n304 : ¬ e304 x := fun p304 => c4372 h n95 p304 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n117 n42
  let n167 : ¬ e167 x := fun p167 => c4807 h p167 n134 n158 n142 n141 n78 n75 n157 n159 n54 n39 n42 n135
  c4833 h n95 n304 n167 n316 n165 n94 n73 n115 n307 n127 p239 n173 n153 n175 n76 n157 n119 n159 n151 n315 n215 n189 n109 n64 n39 n42 n135 n117 n308

theorem c5138 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e46 x) → (¬ e120 x) → (¬ e95 x) → (¬ e102 x) → (¬ e93 x) → (¬ e104 x) → (¬ e123 x) → (¬ e165 x) → e41 x → (¬ e40 x) → (¬ e127 x) → (¬ e101 x) → (¬ e103 x) → (¬ e52 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n46 n120 n95 n102 n93 n104 n123 n165 p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n73 : ¬ e73 x := fun p73 => c255 h p41 p73
  let p153 : e153 x := Classical.byContradiction fun n153 => c5137 h n153 n46 n95 n123 n165 n303 n134 n94 n73 n127 n78 n75 n173 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n220 : ¬ e220 x := fun p220 => c1704 h p153 p220
  c5136 h n212 n220 n46 n120 n95 n102 n93 n104 n123 n165 p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117

theorem c5139 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → (¬ e95 x) → (¬ e123 x) → (¬ e115 x) → (¬ e165 x) → (¬ e134 x) → (¬ e94 x) → (¬ e73 x) → (¬ e40 x) → (¬ e127 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p46 n95 n123 n115 n165 n134 n94 n73 n40 n127 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n177 : ¬ e177 x := fun p177 => c376 h p46 p177
  let n235 : ¬ e235 x := fun p235 => c377 h p46 p235
  let n153 : ¬ e153 x := fun p153 => c4823 h n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let p239 : e239 x := Classical.byContradiction fun n239 => c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n141 : ¬ e141 x := fun p141 => c1536 h p141 p239
  let n142 : ¬ e142 x := fun p142 => c1558 h p142 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  let n316 : ¬ e316 x := fun p316 => c4375 h p316 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n42
  let n304 : ¬ e304 x := fun p304 => c4372 h n95 p304 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n117 n42
  let n167 : ¬ e167 x := fun p167 => c4807 h p167 n134 n158 n142 n141 n78 n75 n157 n159 n54 n39 n42 n135
  c4833 h n95 n304 n167 n316 n165 n94 n73 n115 n307 n127 p239 n173 n153 n175 n76 n157 n119 n159 n151 n315 n215 n189 n109 n64 n39 n42 n135 n117 n308

theorem c5140 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e102 x) → (¬ e93 x) → (¬ e104 x) → (¬ e123 x) → (¬ e165 x) → e41 x → (¬ e40 x) → (¬ e127 x) → (¬ e101 x) → (¬ e103 x) → (¬ e52 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n95 n102 n93 n104 n123 n165 p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n73 : ¬ e73 x := fun p73 => c255 h p41 p73
  let n46 : ¬ e46 x := fun p46 => c5139 h p46 n95 n123 n115 n165 n134 n94 n73 n40 n127 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5137 h n153 n46 n95 n123 n165 n303 n134 n94 n73 n127 n78 n75 n173 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let p120 : e120 x := Classical.byContradiction fun n120 => c5138 h n46 n120 n95 n102 n93 n104 n123 n165 p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  c1177 h p120 p153

theorem c5141 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e123 x) → (¬ e165 x) → (¬ e303 x) → (¬ e73 x) → (¬ e40 x) → (¬ e127 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p95 n123 n165 n303 n73 n40 n127 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n111 : ¬ e111 x := fun p111 => c851 h p95 p111
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n218 : ¬ e218 x := fun p218 => c872 h p95 p218
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n153 : ¬ e153 x := fun p153 => c4823 h n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let p239 : e239 x := Classical.byContradiction fun n239 => c5036 h n239 n303 n155 n64 n153 n315 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n113 : ¬ e113 x := fun p113 => c1101 h p113 p239
  let n217 : ¬ e217 x := fun p217 => c2100 h p217 p239
  let n219 : ¬ e219 x := fun p219 => c2101 h p219 p239
  let n220 : ¬ e220 x := fun p220 => c2103 h p220 p239
  let n304 : ¬ e304 x := fun p304 => c4541 h n307 p239 p304 n173 n123 n175 n137 n75 n119 n151 n43 n121 n135 n309 n39 n308 n76 n117 n42
  let p191 : e191 x := Classical.byContradiction fun n191 => c5121 h p95 n304 n316 n191 n165 n127 n173 n175 n307 n303 n151 n315 n189 n135 n308
  let n216 : ¬ e216 x := fun p216 => c2034 h p191 p216
  let n70 : ¬ e70 x := fun p70 => c4266 h p191 p70 n159 n115 n111 n119 n151 n157 n117 n153
  c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220

theorem c5142 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e165 x) → e41 x → (¬ e40 x) → (¬ e127 x) → (¬ e101 x) → (¬ e103 x) → (¬ e52 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n123 n165 p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n73 : ¬ e73 x := fun p73 => c255 h p41 p73
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n95 : ¬ e95 x := fun p95 => c5141 h p95 n123 n165 n303 n73 n40 n127 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n46 : ¬ e46 x := fun p46 => c5139 h p46 n95 n123 n115 n165 n134 n94 n73 n40 n127 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5137 h n153 n46 n95 n123 n165 n303 n134 n94 n73 n127 n78 n75 n173 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let p177 : e177 x := Classical.byContradiction fun n177 => c4823 h n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let n93 : ¬ e93 x := fun p93 => c808 h p93 p177
  let n102 : ¬ e102 x := fun p102 => c4663 h p102 p177 n135 n279 n157 n117
  let p104 : e104 x := Classical.byContradiction fun n104 => c5140 h n95 n102 n93 n104 n123 n165 p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  c1007 h p104 p153

theorem c5143 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e268 x) → (¬ e220 x) → (¬ e212 x) → (¬ e208 x) → (¬ e120 x) → (¬ e104 x) → (¬ e96 x) → (¬ e95 x) → e41 x → (¬ e40 x) → (¬ e101 x) → (¬ e103 x) → (¬ e52 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n93 n268 n220 n212 n208 n120 n104 n96 n95 p41 n40 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p102 : e102 x := Classical.byContradiction fun n102 => c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n153 : ¬ e153 x := fun p153 => c3688 h p153 n268 n159 n135 n119 n93 n95 n117 p102
  c5036 h n239 n303 n155 n64 n153 n315 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117

theorem c5144 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e40 x) → (¬ e127 x) → (¬ e101 x) → (¬ e103 x) → (¬ e52 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n165 : ¬ e165 x := fun p165 => c2459 h p41 p63 p165
  let p123 : e123 x := Classical.byContradiction fun n123 => c5142 h n123 n165 p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n91 : ¬ e91 x := fun p91 => c784 h p91 p123
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n96 : ¬ e96 x := fun p96 => c883 h p96 p123
  let n99 : ¬ e99 x := fun p99 => c912 h p99 p123
  let n104 : ¬ e104 x := fun p104 => c995 h p104 p123
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  let n120 : ¬ e120 x := fun p120 => c1169 h p120 p123
  let n131 : ¬ e131 x := fun p131 => c1213 h p123 p131
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  let n212 : ¬ e212 x := fun p212 => c1227 h p123 p212
  let n220 : ¬ e220 x := fun p220 => c1229 h p123 p220
  let n266 : ¬ e266 x := fun p266 => c1237 h p123 p266
  let n268 : ¬ e268 x := fun p268 => c1238 h p123 p268
  let n270 : ¬ e270 x := fun p270 => c1239 h p123 p270
  let n276 : ¬ e276 x := fun p276 => c1241 h p123 p276
  let p93 : e93 x := Classical.byContradiction fun n93 => c5143 h n93 n268 n220 n212 n208 n120 n104 n96 n95 p41 n40 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n89 : ¬ e89 x := fun p89 => c780 h p89 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n129 : ¬ e129 x := fun p129 => c801 h p93 p129
  let n265 : ¬ e265 x := fun p265 => c816 h p93 p265
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  c3633 h n265 n270 n269 n111 n99 n266 n276 n137 n131 n97 n89 n129 n109 n91 n151 n275

theorem c5145 {x : ℕ → ℤ} (h : OddEvenBad x) : e80 x → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p80 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n123 : ¬ e123 x := fun p123 => c747 h p80 p123
  let n153 : ¬ e153 x := fun p153 => c751 h p80 p153
  let n239 : ¬ e239 x := fun p239 => c755 h p80 p239
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let p177 : e177 x := Classical.byContradiction fun n177 => c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n46 : ¬ e46 x := fun p46 => c376 h p46 p177
  c4813 h p177 n78 n153 n46 n75 n76 n157 n119 n240 n159 n151 n64 n54 n39 n42 n137 n135 n117 n79

theorem c5146 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e239 x) → (¬ e123 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n239 n123 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p177 : e177 x := Classical.byContradiction fun n177 => c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n46 : ¬ e46 x := fun p46 => c376 h p46 p177
  c4813 h p177 n78 n153 n46 n75 n76 n157 n119 n240 n159 n151 n64 n54 n39 n42 n137 n135 n117 n79

theorem c5147 {x : ℕ → ℤ} (h : OddEvenBad x) : e53 x → (¬ e123 x) → (¬ e40 x) → (¬ e52 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p53 n123 n40 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n227 : ¬ e227 x := fun p227 => c438 h p53 p227
  let n231 : ¬ e231 x := fun p231 => c439 h p53 p231
  let n239 : ¬ e239 x := fun p239 => c441 h p53 p239
  let p153 : e153 x := Classical.byContradiction fun n153 => c5146 h n153 n239 n123 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let p177 : e177 x := Classical.byContradiction fun n177 => c4823 h n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let p228 : e228 x := Classical.byContradiction fun n228 => c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227
  c1901 h p177 p228

theorem c5148 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e41 x) → (¬ e40 x) → (¬ e127 x) → (¬ e52 x) → (¬ e77 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n123 n41 n40 n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n80 : ¬ e80 x := fun p80 => c5145 h p80 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n53 : ¬ e53 x := fun p53 => c5147 h p53 n123 n40 n52 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let p56 : e56 x := Classical.byContradiction fun n56 => c5132 h n41 n80 n40 n53 n127 n56 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n153 : ¬ e153 x := fun p153 => c487 h p56 p153
  let n239 : ¬ e239 x := fun p239 => c491 h p56 p239
  c5146 h n153 n239 n123 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117

theorem c5149 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e41 x) → (¬ e40 x) → (¬ e127 x) → (¬ e52 x) → (¬ e77 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n239 n41 n40 n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let p123 : e123 x := Classical.byContradiction fun n123 => c5148 h n123 n41 n40 n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n232 : ¬ e232 x := fun p232 => c1233 h p123 p232
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n143 : ¬ e143 x := fun p143 => c1217 h p123 p143
  let n80 : ¬ e80 x := fun p80 => c5145 h p80 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let p153 : e153 x := Classical.byContradiction fun n153 => c4556 h p123 n240 n159 n239 n119 n151 n153 n235 n64 n79 n76 n157 n117
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let p53 : e53 x := Classical.byContradiction fun n53 => c5132 h n41 n80 n40 n53 n127 n56 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  c4308 h p53 n232 n240 n228 n143 n141 n159 n239 n55 n52 n43 n40 n135 n79 n157 n76

theorem c5150 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e41 x) → (¬ e40 x) → (¬ e127 x) → (¬ e52 x) → (¬ e77 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n41 n40 n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n80 : ¬ e80 x := fun p80 => c5145 h p80 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p123 : e123 x := Classical.byContradiction fun n123 => c5148 h n123 n41 n40 n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n44 : ¬ e44 x := fun p44 => c341 h p44 p123
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n96 : ¬ e96 x := fun p96 => c883 h p96 p123
  let n104 : ¬ e104 x := fun p104 => c995 h p104 p123
  let n120 : ¬ e120 x := fun p120 => c1169 h p120 p123
  let p239 : e239 x := Classical.byContradiction fun n239 => c5149 h n239 n41 n40 n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n103 : ¬ e103 x := fun p103 => c970 h p103 p123
  c4101 h n39 p239 n120 n104 n103 n96 n80 n55 n54 n44 n95 n75 n43 n119 n79 n41 n76 n42

theorem c5151 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e41 x → (¬ e40 x) → (¬ e127 x) → (¬ e52 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p153 p41 n40 n127 n52 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  c5144 h p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117

theorem c5152 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e127 x) → (¬ e52 x) → (¬ e77 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n40 n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let p41 : e41 x := Classical.byContradiction fun n41 => c5150 h n41 n40 n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n153 : ¬ e153 x := fun p153 => c5151 h p153 p41 n40 n127 n52 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let p239 : e239 x := Classical.byContradiction fun n239 => c5036 h n239 n303 n155 n64 n153 n315 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  c5144 h p41 n40 n127 n101 n103 n52 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117

theorem c5153 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e52 x) → (¬ e77 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p40 : e40 x := Classical.byContradiction fun n40 => c5152 h n40 n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  let n93 : ¬ e93 x := fun p93 => c223 h p40 p93
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n121 : ¬ e121 x := fun p121 => c227 h p40 p121
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let n165 : ¬ e165 x := fun p165 => c233 h p40 p165
  let n177 : ¬ e177 x := fun p177 => c235 h p40 p177
  let n235 : ¬ e235 x := fun p235 => c239 h p40 p235
  let n303 : ¬ e303 x := fun p303 => c243 h p40 p303
  let n123 : ¬ e123 x := fun p123 => c4464 h p40 p123 n64 n137 n235 n151 n46
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n153 : ¬ e153 x := fun p153 => c4824 h n177 p153 n175 n123 n46 n75 n76 n157 n43 n151 n315 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let p239 : e239 x := Classical.byContradiction fun n239 => c5036 h n239 n303 n155 n64 n153 n315 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n113 : ¬ e113 x := fun p113 => c1101 h p113 p239
  let n217 : ¬ e217 x := fun p217 => c2100 h p217 p239
  let n219 : ¬ e219 x := fun p219 => c2101 h p219 p239
  let n220 : ¬ e220 x := fun p220 => c2103 h p220 p239
  let n304 : ¬ e304 x := fun p304 => c4541 h n307 p239 p304 n173 n123 n175 n137 n75 n119 n151 n43 n121 n135 n309 n39 n308 n76 n117 n42
  let p95 : e95 x := Classical.byContradiction fun n95 => c4816 h n95 n316 n304 n127 n173 n165 n125 n94 n93 p239 n307 n175 n119 n151 n315 n189 n109 n39 n42 n135 n308
  let n111 : ¬ e111 x := fun p111 => c851 h p95 p111
  let n218 : ¬ e218 x := fun p218 => c872 h p95 p218
  let p191 : e191 x := Classical.byContradiction fun n191 => c5121 h p95 n304 n316 n191 n165 n127 n173 n175 n307 n303 n151 n315 n189 n135 n308
  let n73 : ¬ e73 x := fun p73 => c674 h p73 p191
  let n216 : ¬ e216 x := fun p216 => c2034 h p191 p216
  let n70 : ¬ e70 x := fun p70 => c4266 h p191 p70 n159 n115 n111 n119 n151 n157 n117 n153
  c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220

theorem c5154 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e52 x) → (¬ e77 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n80 : ¬ e80 x := fun p80 => c5145 h p80 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p127 : e127 x := Classical.byContradiction fun n127 => c5153 h n127 n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n44 : ¬ e44 x := fun p44 => c343 h p44 p127
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n96 : ¬ e96 x := fun p96 => c885 h p96 p127
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n104 : ¬ e104 x := fun p104 => c997 h p104 p127
  let n120 : ¬ e120 x := fun p120 => c1171 h p120 p127
  let n220 : ¬ e220 x := fun p220 => c1288 h p127 p220
  let n268 : ¬ e268 x := fun p268 => c1297 h p127 p268
  let n93 : ¬ e93 x := fun p93 => c4647 h p93 p127 n151 n137 n109
  let n239 : ¬ e239 x := fun p239 => c5076 h p239 n76 n39 n93 p127 n119 n157 n42 n159 n135 n79
  let p153 : e153 x := Classical.byContradiction fun n153 => c5075 h n239 n64 n153 n76 p127 n119 n157 n159 n151 n137 n79 n117
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  let n62 : ¬ e62 x := fun p62 => c541 h p62 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n102 : ¬ e102 x := fun p102 => c3688 h p153 n268 n159 n135 n119 n93 n95 n117 p102
  let n53 : ¬ e53 x := fun p53 => c4048 h p53 n96 n104 n103 n101 n93 n75 n54 n39 n95 n120 n119 n78 n117 n42
  let p59 : e59 x := Classical.byContradiction fun n59 => c5125 h p127 n43 n59 n77 n102 n53 n220 n212 n120 n104 n103 n101 n80 n78 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n119 n151 p63 n137 n79 n117
  let n118 : ¬ e118 x := fun p118 => c513 h p59 p118
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n40 : ¬ e40 x := fun p40 => c224 h p40 p94
  let n41 : ¬ e41 x := fun p41 => c258 h p41 p94
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c5155 {x : ℕ → ℤ} (h : OddEvenBad x) : e52 x → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p52 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n153 : ¬ e153 x := fun p153 => c426 h p52 p153
  let n235 : ¬ e235 x := fun p235 => c429 h p52 p235
  let n239 : ¬ e239 x := fun p239 => c431 h p52 p239
  let p123 : e123 x := Classical.byContradiction fun n123 => c5146 h n153 n239 n123 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  c4556 h p123 n240 n159 n239 n119 n151 n153 n235 n64 n79 n76 n157 n117

theorem c5156 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e123 x) → (¬ e39 x) → (¬ e308 x) → (¬ e175 x) → (¬ e75 x) → (¬ e40 x) → (¬ e41 x) → (¬ e157 x) → (¬ e119 x) → (¬ e76 x) → (¬ e43 x) → (¬ e151 x) → (¬ e109 x) → (¬ e240 x) → (¬ e54 x) → (¬ e64 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → False :=
  fun p153 n123 n39 n308 n175 n75 n40 n41 n157 n119 n76 n43 n151 n109 n240 n54 n64 n42 n137 n135 n309 n117 =>
  let p177 : e177 x := Classical.byContradiction fun n177 => c4822 h n41 n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let p95 : e95 x := Classical.byContradiction fun n95 => c4821 h n95 n41 n40 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  c866 h p95 p177

theorem c5157 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e41 x) → (¬ e40 x) → (¬ e239 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n123 n41 n40 n239 n78 n75 n173 n43 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5146 h n153 n239 n123 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  c5156 h p153 n123 n39 n308 n175 n75 n40 n41 n157 n119 n76 n43 n151 n109 n240 n54 n64 n42 n137 n135 n309 n117

theorem c5158 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e40 x) → (¬ e235 x) → e77 x → (¬ e52 x) → (¬ e78 x) → (¬ e75 x) → (¬ e55 x) → (¬ e43 x) → (¬ e76 x) → (¬ e157 x) → (¬ e240 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p123 n40 n235 p77 n52 n78 n75 n55 n43 n76 n157 n240 n119 n159 n151 n64 n54 n42 n39 n135 n79 n117 =>
  let n239 : ¬ e239 x := fun p239 => c707 h p77 p239
  let n158 : ¬ e158 x := fun p158 => c705 h p77 p158
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n143 : ¬ e143 x := fun p143 => c1217 h p123 p143
  let n160 : ¬ e160 x := fun p160 => c1224 h p123 p160
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n232 : ¬ e232 x := fun p232 => c1233 h p123 p232
  let p153 : e153 x := Classical.byContradiction fun n153 => c4556 h p123 n240 n159 n239 n119 n151 n153 n235 n64 n79 n76 n157 n117
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let p134 : e134 x := Classical.byContradiction fun n134 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  c2606 h p77 p134 p231

theorem c5159 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e127 x) → (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n40 n127 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n52 : ¬ e52 x := fun p52 => c5155 h p52 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c5154 h n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n239 : ¬ e239 x := fun p239 => c707 h p77 p239
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n123 : ¬ e123 x := fun p123 => c5158 h p123 n40 n235 p77 n52 n78 n75 n55 n43 n76 n157 n240 n119 n159 n151 n64 n54 n42 n39 n135 n79 n117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5146 h n153 n239 n123 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let p41 : e41 x := Classical.byContradiction fun n41 => c5157 h n123 n41 n40 n239 n78 n75 n173 n43 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  c5151 h p153 p41 n40 n127 n52 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117

theorem c5160 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → (¬ e239 x) → (¬ e75 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p40 n239 n75 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  let n177 : ¬ e177 x := fun p177 => c235 h p40 p177
  let n123 : ¬ e123 x := fun p123 => c4464 h p40 p123 n64 n137 n235 n151 n46
  let n153 : ¬ e153 x := fun p153 => c4824 h n177 p153 n175 n123 n46 n75 n76 n157 n43 n151 n315 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  c4815 h n239 n177 n153 n175 n123 n46 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308

theorem c5161 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e78 x) → (¬ e75 x) → (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n52 : ¬ e52 x := fun p52 => c5155 h p52 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c5154 h n52 n77 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n239 : ¬ e239 x := fun p239 => c707 h p77 p239
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n40 : ¬ e40 x := fun p40 => c5160 h p40 n239 n75 n43 n76 n175 n157 n151 n315 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n123 : ¬ e123 x := fun p123 => c5158 h p123 n40 n235 p77 n52 n78 n75 n55 n43 n76 n157 n240 n119 n159 n151 n64 n54 n42 n39 n135 n79 n117
  let p127 : e127 x := Classical.byContradiction fun n127 => c5159 h n40 n127 n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5146 h n153 n239 n123 n78 n75 n173 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let p41 : e41 x := Classical.byContradiction fun n41 => c5157 h n123 n41 n40 n239 n78 n75 n173 n43 n76 n175 n157 n151 n315 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n96 : ¬ e96 x := fun p96 => c885 h p96 p127
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n104 : ¬ e104 x := fun p104 => c997 h p104 p127
  let n120 : ¬ e120 x := fun p120 => c1171 h p120 p127
  let n208 : ¬ e208 x := fun p208 => c1287 h p127 p208
  let n220 : ¬ e220 x := fun p220 => c1288 h p127 p220
  let n268 : ¬ e268 x := fun p268 => c1297 h p127 p268
  let n93 : ¬ e93 x := fun p93 => c4647 h p93 p127 n151 n137 n109
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n102 : ¬ e102 x := fun p102 => c3688 h p153 n268 n159 n135 n119 n93 n95 n117 p102
  c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117

theorem c5162 {x : ℕ → ℤ} (h : OddEvenBad x) : e78 x → (¬ e173 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e109 x) → (¬ e64 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p78 n173 n76 n175 n157 n151 n315 n109 n64 n137 n135 n309 n308 n117 =>
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n123 : ¬ e123 x := fun p123 => c709 h p78 p123
  let n153 : ¬ e153 x := fun p153 => c716 h p78 p153
  let n235 : ¬ e235 x := fun p235 => c719 h p78 p235
  let n239 : ¬ e239 x := fun p239 => c721 h p78 p239
  let p303 : e303 x := Classical.byContradiction fun n303 => c5036 h n239 n303 n155 n64 n153 n315 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let p177 : e177 x := Classical.byContradiction fun n177 => c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n73 : ¬ e73 x := fun p73 => c675 h p73 p303
  let n236 : ¬ e236 x := fun p236 => c2125 h p236 p303
  let n238 : ¬ e238 x := fun p238 => c2134 h p238 p303
  let n46 : ¬ e46 x := fun p46 => c376 h p46 p177
  let n111 : ¬ e111 x := fun p111 => c1065 h p111 p177
  let n115 : ¬ e115 x := fun p115 => c1127 h p115 p177
  let n276 : ¬ e276 x := fun p276 => c1908 h p177 p276
  let n70 : ¬ e70 x := fun p70 => c3883 h p177 n111 n276 p70 n115 n119 n155 n159 n151 n157 n117 n153
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c5163 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e43 x) → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n78 : ¬ e78 x := fun p78 => c5162 h p78 n173 n76 n175 n157 n151 n315 n109 n64 n137 n135 n309 n308 n117
  let p75 : e75 x := Classical.byContradiction fun n75 => c5161 h n78 n75 n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5036 h n239 n303 n155 n64 n153 n315 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n220 : ¬ e220 x := fun p220 => c1704 h p153 p220
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let p46 : e46 x := Classical.byContradiction fun n46 => c4524 h n64 n43 p153 p75 n137 n151 n135 n46 n308 n76 n157 n117
  let n228 : ¬ e228 x := fun p228 => c2556 h p75 p153 p228
  let n268 : ¬ e268 x := fun p268 => c2557 h p75 p153 p268
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let p123 : e123 x := Classical.byContradiction fun n123 => c4523 h n40 n123 n64 n43 n309 p153 p75 n137 n151 n135 n308 n76 n157 n117
  c4527 h p123 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117

theorem c5164 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e76 x) → (¬ e157 x) → (¬ e240 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e64 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p173 n76 n157 n240 n119 n159 n151 n64 n42 n137 n135 n79 n117 =>
  let n153 : ¬ e153 x := fun p153 => c4603 h p173 p153 n64 n79 n76
  c5094 h p173 n153 n240 n76 n64 n119 n157 n42 n159 n151 n137 n135 n79 n117

theorem c5165 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n76 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n173 : ¬ e173 x := fun p173 => c5164 h p173 n76 n157 n240 n119 n159 n151 n64 n42 n137 n135 n79 n117
  let p43 : e43 x := Classical.byContradiction fun n43 => c5163 h n173 n43 n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n127 : ¬ e127 x := fun p127 => c311 h p43 p127
  let n302 : ¬ e302 x := fun p302 => c4990 h p43 n127 p302 n175 n109 n151 n135 n308
  c5053 h p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308

theorem c5166 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e94 x) → (¬ e102 x) → (¬ e120 x) → (¬ e93 x) → (¬ e104 x) → (¬ e95 x) → (¬ e103 x) → (¬ e101 x) → (¬ e127 x) → (¬ e123 x) → (¬ e303 x) → (¬ e173 x) → (¬ e121 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e151 x) → (¬ e315 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n94 n102 n120 n93 n104 n95 n103 n101 n127 n123 n303 n173 n121 p76 n175 n307 n151 n315 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n125 : ¬ e125 x := fun p125 => c4844 h p125 n120 n104 n94 n101 n103 n95 p76 n119 n39 n42 n117
  let p96 : e96 x := Classical.byContradiction fun n96 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n304 : ¬ e304 x := fun p304 => c4427 h p304 n173 n123 n121 n95 n93 n175 n119 n137 n118 n102 n309 n307 n94 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42
  let n167 : ¬ e167 x := fun p167 => c891 h p96 p167
  let n191 : ¬ e191 x := fun p191 => c4632 h p96 n93 n95 p191 n125 n127 n151 n135 n109
  c4429 h n304 n316 n42 n191 n173 n127 n95 n93 n167 n175 n119 n118 n102 n315 n307 n303 n94 n151 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117

theorem c5167 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e141 x) → (¬ e111 x) → (¬ e87 x) → (¬ e31 x) → (¬ e28 x) → (¬ e204 x) → (¬ e267 x) → (¬ e208 x) → (¬ e207 x) → (¬ e203 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e101 x) → (¬ e40 x) → (¬ e280 x) → (¬ e123 x) → (¬ e115 x) → (¬ e155 x) → (¬ e173 x) → (¬ e43 x) → (¬ e121 x) → (¬ e277 x) → (¬ e177 x) → e76 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e275 x) → (¬ e215 x) → (¬ e109 x) → (¬ e64 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p191 n141 n111 n87 n31 n28 n204 n267 n208 n207 n203 n93 n95 n103 n101 n40 n280 n123 n115 n155 n173 n43 n121 n277 n177 p76 n175 n157 n151 n275 n215 n109 n64 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n216 : ¬ e216 x := fun p216 => c2034 h p191 p216
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n313 : ¬ e313 x := fun p313 => c2601 h p76 p191 p313
  let n311 : ¬ e311 x := fun p311 => c2600 h p76 p191 p311
  let p302 : e302 x := Classical.byContradiction fun n302 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let n143 : ¬ e143 x := fun p143 => c4998 h p143 n199 n179 n319 n197 n177 p302 n157 n159 n137 n309
  let p85 : e85 x := Classical.byContradiction fun n85 => c3035 h n204 n215 n28 n216 n85 n31 n40 n93 n208 n43 n95 n87 n64 n109 n203 n111 n207
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let p183 : e183 x := Classical.byContradiction fun n183 => c4997 h n143 n141 n183 n199 n179 n311 n319 n197 n177 n173 n307 p302 n175 n157 n159 n137 n135 n309 n308
  let n271 : ¬ e271 x := fun p271 => c2610 h p85 p113 p271
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n272 : ¬ e272 x := fun p272 => c3784 h p183 n314 n310 n309 n179 p272 n157 n137 n159
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let p268 : e268 x := Classical.byContradiction fun n268 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c2586 h p76 p145 p268

theorem c5168 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e111 x) → (¬ e304 x) → (¬ e165 x) → (¬ e87 x) → (¬ e31 x) → (¬ e28 x) → (¬ e204 x) → (¬ e125 x) → (¬ e267 x) → (¬ e208 x) → (¬ e207 x) → (¬ e203 x) → (¬ e134 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e40 x) → (¬ e123 x) → (¬ e173 x) → (¬ e43 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n141 n111 n304 n165 n87 n31 n28 n204 n125 n267 n208 n207 n203 n134 n93 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n101 : ¬ e101 x := fun p101 => c4866 h n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n191 : ¬ e191 x := fun p191 => c5167 h p191 n141 n111 n87 n31 n28 n204 n267 n208 n207 n203 n93 n95 n103 n101 n40 n280 n123 n115 n155 n173 n43 n121 n277 n177 p76 n175 n157 n151 n275 n215 n109 n64 n137 n135 n309 n308 n117
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n143 : ¬ e143 x := fun p143 => c1570 h p143 p167
  let n147 : ¬ e147 x := fun p147 => c1622 h p147 p167
  let n179 : ¬ e179 x := fun p179 => c1812 h p167 p179
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n268 : ¬ e268 x := fun p268 => c1825 h p167 p268
  let n276 : ¬ e276 x := fun p276 => c1827 h p167 p276
  let n310 : ¬ e310 x := fun p310 => c1832 h p167 p310
  let n314 : ¬ e314 x := fun p314 => c1833 h p167 p314
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let p142 : e142 x := Classical.byContradiction fun n142 => c4807 h p167 n134 n158 n142 n141 n78 n75 n157 n159 n54 n39 n42 n135
  let n113 : ¬ e113 x := fun p113 => c4848 h p113 n318 n199 n195 n191 n316 n155 n153 n319 n197 n157 n159 n151 n315 n189
  let n271 : ¬ e271 x := fun p271 => c1559 h p142 p271
  let p278 : e278 x := Classical.byContradiction fun n278 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let p272 : e272 x := Classical.byContradiction fun n272 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  let n181 : ¬ e181 x := fun p181 => c1947 h p181 p278
  let n183 : ¬ e183 x := fun p183 => c1981 h p183 p278
  let n311 : ¬ e311 x := fun p311 => c2172 h p278 p311
  let n145 : ¬ e145 x := fun p145 => c1609 h p145 p272
  let p312 : e312 x := Classical.byContradiction fun n312 => c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199
  let n193 : ¬ e193 x := fun p193 => c2060 h p193 p312
  let p317 : e317 x := Classical.byContradiction fun n317 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  let n313 : ¬ e313 x := fun p313 => c2252 h p313 p317
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c5169 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e167 x) → e141 x → (¬ e111 x) → (¬ e304 x) → (¬ e165 x) → (¬ e73 x) → (¬ e31 x) → (¬ e28 x) → (¬ e125 x) → (¬ e55 x) → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n167 p141 n111 n304 n165 n73 n31 n28 n125 n55 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  let n278 : ¬ e278 x := fun p278 => c1544 h p141 p278
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n182 : ¬ e182 x := fun p182 => c1526 h p141 p182
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n174 : ¬ e174 x := fun p174 => c1523 h p141 p174
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n52 : ¬ e52 x := fun p52 => c419 h p52 p76
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n195 : ¬ e195 x := fun p195 => c2030 h p191 p195
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n243 : ¬ e243 x := fun p243 => c2038 h p191 p243
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let p302 : e302 x := Classical.byContradiction fun n302 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n183 : ¬ e183 x := fun p183 => c2672 h p141 p183 p302
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n176 : ¬ e176 x := fun p176 => c2591 h p76 p176 p187
  let p184 : e184 x := Classical.byContradiction fun n184 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let n252 : ¬ e252 x := fun p252 => c1998 h p184 p252
  let n244 : ¬ e244 x := fun p244 => c2648 h p113 p184 p244
  c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258

theorem c5170 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e304 x) → (¬ e165 x) → (¬ e73 x) → (¬ e87 x) → (¬ e31 x) → (¬ e28 x) → (¬ e204 x) → (¬ e125 x) → (¬ e267 x) → (¬ e208 x) → (¬ e207 x) → (¬ e203 x) → (¬ e134 x) → (¬ e93 x) → (¬ e55 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e40 x) → (¬ e123 x) → (¬ e173 x) → (¬ e43 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n111 n304 n165 n73 n87 n31 n28 n204 n125 n267 n208 n207 n203 n134 n93 n55 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let p141 : e141 x := Classical.byContradiction fun n141 => c5168 h n141 n111 n304 n165 n87 n31 n28 n204 n125 n267 n208 n207 n203 n134 n93 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n317 : ¬ e317 x := fun p317 => c1553 h p141 p317
  let p167 : e167 x := Classical.byContradiction fun n167 => c5169 h n167 p141 n111 n304 n165 n73 n31 n28 n125 n55 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n191 : ¬ e191 x := fun p191 => c1813 h p167 p191
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c5171 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e165 x) → (¬ e73 x) → (¬ e87 x) → (¬ e31 x) → (¬ e28 x) → (¬ e204 x) → (¬ e125 x) → (¬ e267 x) → (¬ e208 x) → (¬ e207 x) → (¬ e203 x) → (¬ e134 x) → (¬ e93 x) → (¬ e55 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e40 x) → (¬ e123 x) → (¬ e173 x) → (¬ e43 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n304 n165 n73 n87 n31 n28 n204 n125 n267 n208 n207 n203 n134 n93 n55 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let p111 : e111 x := Classical.byContradiction fun n111 => c5170 h n111 n304 n165 n73 n87 n31 n28 n204 n125 n267 n208 n207 n203 n134 n93 n55 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5172 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e123 x) → (¬ e173 x) → (¬ e121 x) → (¬ e153 x) → (¬ e277 x) → (¬ e177 x) → (¬ e319 x) → (¬ e279 x) → (¬ e197 x) → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p111 : e111 x := Classical.byContradiction fun n111 => c4857 h p304 n111 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  c1066 h p111 p179

theorem c5173 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e143 x) → e302 x → (¬ e311 x) → (¬ e313 x) → (¬ e310 x) → (¬ e199 x) → (¬ e179 x) → e102 x → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e101 x) → (¬ e280 x) → (¬ e173 x) → (¬ e177 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n141 n143 p302 n311 n313 n310 n199 n179 p102 n93 n95 n103 n101 n280 n173 n177 p76 n175 n307 n157 n119 n159 n137 n135 n309 n308 n117 =>
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let p183 : e183 x := Classical.byContradiction fun n183 => c4997 h n143 n141 n183 n199 n179 n311 n319 n197 n177 n173 n307 p302 n175 n157 n159 n137 n135 n309 n308
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n272 : ¬ e272 x := fun p272 => c3784 h p183 n314 n310 n309 n179 p272 n157 n137 n159
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let p268 : e268 x := Classical.byContradiction fun n268 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c2586 h p76 p145 p268

theorem c5174 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e167 x) → (¬ e73 x) → (¬ e111 x) → e102 x → (¬ e125 x) → (¬ e165 x) → (¬ e55 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n167 n73 n111 p102 n125 n165 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n101 : ¬ e101 x := fun p101 => c4866 h n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n287 : ¬ e287 x := fun p287 => c2044 h p191 p287
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n313 : ¬ e313 x := fun p313 => c2601 h p76 p191 p313
  let n311 : ¬ e311 x := fun p311 => c2600 h p76 p191 p311
  let p302 : e302 x := Classical.byContradiction fun n302 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let n143 : ¬ e143 x := fun p143 => c3730 h p143 p191 n173 n175 n177 n121 n135 p102 n159 n157 n308
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let p141 : e141 x := Classical.byContradiction fun n141 => c5173 h n141 n143 p302 n311 n313 n310 n199 n179 p102 n93 n95 n103 n101 n280 n173 n177 p76 n175 n307 n157 n119 n159 n137 n135 n309 n308 n117
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n174 : ¬ e174 x := fun p174 => c1523 h p141 p174
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n182 : ¬ e182 x := fun p182 => c1526 h p141 p182
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n291 : ¬ e291 x := fun p291 => c1546 h p141 p291
  let n183 : ¬ e183 x := fun p183 => c2672 h p141 p183 p302
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n176 : ¬ e176 x := fun p176 => c2591 h p76 p176 p187
  let p184 : e184 x := Classical.byContradiction fun n184 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let n292 : ¬ e292 x := fun p292 => c1999 h p184 p292
  let n10 : ¬ e10 x := fun p10 => c2284 h p10 p141 p184
  let p288 : e288 x := Classical.byContradiction fun n288 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n31 : ¬ e31 x := fun p31 => c3331 h p31 n10 p302
  let n28 : ¬ e28 x := fun p28 => c2426 h p28 p191 p288
  c5169 h n167 p141 n111 n304 n165 n73 n31 n28 n125 n55 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117

theorem c5175 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e111 x) → e102 x → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e101 x) → (¬ e280 x) → (¬ e316 x) → (¬ e173 x) → (¬ e153 x) → (¬ e277 x) → (¬ e177 x) → (¬ e319 x) → (¬ e279 x) → (¬ e197 x) → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p167 n111 p102 n93 n95 n103 n101 n280 n316 n173 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117 =>
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n143 : ¬ e143 x := fun p143 => c1570 h p143 p167
  let n147 : ¬ e147 x := fun p147 => c1622 h p147 p167
  let n179 : ¬ e179 x := fun p179 => c1812 h p167 p179
  let n191 : ¬ e191 x := fun p191 => c1813 h p167 p191
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n268 : ¬ e268 x := fun p268 => c1825 h p167 p268
  let n276 : ¬ e276 x := fun p276 => c1827 h p167 p276
  let n310 : ¬ e310 x := fun p310 => c1832 h p167 p310
  let n314 : ¬ e314 x := fun p314 => c1833 h p167 p314
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let n113 : ¬ e113 x := fun p113 => c4848 h p113 n318 n199 n195 n191 n316 n155 n153 n319 n197 n157 n159 n151 n315 n189
  let p278 : e278 x := Classical.byContradiction fun n278 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n141 : ¬ e141 x := fun p141 => c1544 h p141 p278
  let n181 : ¬ e181 x := fun p181 => c1947 h p181 p278
  let n183 : ¬ e183 x := fun p183 => c1981 h p183 p278
  let n311 : ¬ e311 x := fun p311 => c2172 h p278 p311
  let p272 : e272 x := Classical.byContradiction fun n272 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  let p312 : e312 x := Classical.byContradiction fun n312 => c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199
  let n145 : ¬ e145 x := fun p145 => c1609 h p145 p272
  let n193 : ¬ e193 x := fun p193 => c2060 h p193 p312
  let p317 : e317 x := Classical.byContradiction fun n317 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  let n313 : ¬ e313 x := fun p313 => c2252 h p313 p317
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c5176 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → e102 x → (¬ e125 x) → (¬ e165 x) → (¬ e55 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n111 p102 n125 n165 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n101 : ¬ e101 x := fun p101 => c4866 h n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n167 : ¬ e167 x := fun p167 => c5175 h p167 n111 p102 n93 n95 n103 n101 n280 n316 n173 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let p73 : e73 x := Classical.byContradiction fun n73 => c5174 h n167 n73 n111 p102 n125 n165 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  c674 h p73 p191

theorem c5177 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e104 x) → (¬ e165 x) → (¬ e94 x) → (¬ e55 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n104 n165 n94 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n120 : ¬ e120 x := fun p120 => c4846 h p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n101 : ¬ e101 x := fun p101 => c4866 h n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n125 : ¬ e125 x := fun p125 => c4844 h p125 n120 n104 n94 n101 n103 n95 p76 n119 n39 n42 n117
  let p102 : e102 x := Classical.byContradiction fun n102 => c5166 h n94 n102 n120 n93 n104 n95 n103 n101 n127 n123 n303 n173 n121 p76 n175 n307 n151 n315 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let p111 : e111 x := Classical.byContradiction fun n111 => c5176 h n111 p102 n125 n165 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5178 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e165 x) → (¬ e94 x) → (¬ e55 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n165 n94 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let p104 : e104 x := Classical.byContradiction fun n104 => c5177 h n104 n165 n94 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n125 : ¬ e125 x := fun p125 => c996 h p104 p125
  let n141 : ¬ e141 x := fun p141 => c1003 h p104 p141
  let n167 : ¬ e167 x := fun p167 => c4618 h p104 n141 p167 n159 n39 n135 n158 n78 n75 n54 n157 n42
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let p302 : e302 x := Classical.byContradiction fun n302 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let p143 : e143 x := Classical.byContradiction fun n143 => c4654 h p104 n143 n160 n159 n39 n135 n158 n78 n75 n54 n157 n42
  c4998 h p143 n199 n179 n319 n197 n177 p302 n157 n159 n137 n309

theorem c5179 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e94 x) → (¬ e55 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n94 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n120 : ¬ e120 x := fun p120 => c4846 h p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n101 : ¬ e101 x := fun p101 => c4866 h n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let p165 : e165 x := Classical.byContradiction fun n165 => c5178 h n165 n94 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n96 : ¬ e96 x := fun p96 => c890 h p96 p165
  let n104 : ¬ e104 x := fun p104 => c1009 h p104 p165
  let n102 : ¬ e102 x := fun p102 => c4963 h p102 p165 n119 n157 n159 n135 n117
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c5180 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e165 x) → (¬ e87 x) → (¬ e31 x) → (¬ e28 x) → (¬ e204 x) → (¬ e125 x) → (¬ e55 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e40 x) → (¬ e123 x) → (¬ e173 x) → (¬ e43 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n165 n87 n31 n28 n204 n125 n55 n93 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c5179 h n94 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let n208 : ¬ e208 x := fun p208 => c833 h p94 p208
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n203 : ¬ e203 x := fun p203 => c831 h p94 p203
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let p73 : e73 x := Classical.byContradiction fun n73 => c5171 h n304 n165 n73 n87 n31 n28 n204 n125 n267 n208 n207 n203 n134 n93 n55 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n167 : ¬ e167 x := fun p167 => c668 h p73 p167
  let n191 : ¬ e191 x := fun p191 => c674 h p73 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5181 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e55 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e40 x) → (¬ e123 x) → (¬ e173 x) → (¬ e43 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n55 n93 n95 n103 n127 n40 n123 n173 n43 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let p76 : e76 x := Classical.byContradiction fun n76 => c5165 h n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n101 : ¬ e101 x := fun p101 => c4866 h n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let p94 : e94 x := Classical.byContradiction fun n94 => c5179 h n94 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let n125 : ¬ e125 x := fun p125 => c2508 h p63 p94 p125
  let n204 : ¬ e204 x := fun p204 => c2509 h p63 p94 p204
  let n28 : ¬ e28 x := fun p28 => c2418 h p28 p63 p94
  let n31 : ¬ e31 x := fun p31 => c2435 h p31 p63 p94
  let n87 : ¬ e87 x := fun p87 => c2506 h p63 p87 p94
  let p165 : e165 x := Classical.byContradiction fun n165 => c5180 h n165 n87 n31 n28 n204 n125 n55 n93 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n141 : ¬ e141 x := fun p141 => c1520 h p141 p165
  let n143 : ¬ e143 x := fun p143 => c1569 h p143 p165
  let n268 : ¬ e268 x := fun p268 => c1804 h p165 p268
  let n272 : ¬ e272 x := fun p272 => c1805 h p165 p272
  let p142 : e142 x := Classical.byContradiction fun n142 => c4852 h p165 n142 n134 n143 n141 n158 n78 n75 n157 n159 n54 n39 n42 n135
  let p271 : e271 x := Classical.byContradiction fun n271 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c1559 h p142 p271

theorem c5182 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e102 x → (¬ e141 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e101 x) → (¬ e280 x) → (¬ e123 x) → (¬ e173 x) → (¬ e121 x) → (¬ e177 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p191 p102 n141 n93 n95 n103 n101 n280 n123 n173 n121 n177 p76 n175 n307 n157 n119 n159 n137 n135 n309 n308 n117 =>
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n313 : ¬ e313 x := fun p313 => c2601 h p76 p191 p313
  let n311 : ¬ e311 x := fun p311 => c2600 h p76 p191 p311
  let p302 : e302 x := Classical.byContradiction fun n302 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let n143 : ¬ e143 x := fun p143 => c3730 h p143 p191 n173 n175 n177 n121 n135 p102 n159 n157 n308
  c5173 h n141 n143 p302 n311 n313 n310 n199 n179 p102 n93 n95 n103 n101 n280 n173 n177 p76 n175 n307 n157 n119 n159 n137 n135 n309 n308 n117

theorem c5183 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e165 x) → (¬ e141 x) → (¬ e125 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e121 x) → (¬ e277 x) → (¬ e177 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p102 n165 n141 n125 n93 n95 n103 n127 n123 n173 n121 n277 n177 p76 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117 =>
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n101 : ¬ e101 x := fun p101 => c4866 h n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n191 : ¬ e191 x := fun p191 => c5182 h p191 p102 n141 n93 n95 n103 n101 n280 n123 n173 n121 n177 p76 n175 n307 n157 n119 n159 n137 n135 n309 n308 n117
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n111 : ¬ e111 x := fun p111 => c1061 h p111 p167
  c5175 h p167 n111 p102 n93 n95 n103 n101 n280 n316 n173 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117

theorem c5184 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e165 x) → (¬ e94 x) → (¬ e141 x) → (¬ e125 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n165 n94 n141 n125 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n120 : ¬ e120 x := fun p120 => c4846 h p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n101 : ¬ e101 x := fun p101 => c4866 h n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n102 : ¬ e102 x := fun p102 => c5183 h p102 n165 n141 n125 n93 n95 n103 n127 n123 n173 n121 n277 n177 p76 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let p104 : e104 x := Classical.byContradiction fun n104 => c5166 h n94 n102 n120 n93 n104 n95 n103 n101 n127 n123 n303 n173 n121 p76 n175 n307 n151 n315 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n167 : ¬ e167 x := fun p167 => c4618 h p104 n141 p167 n159 n39 n135 n158 n78 n75 n54 n157 n42
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let p302 : e302 x := Classical.byContradiction fun n302 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let p143 : e143 x := Classical.byContradiction fun n143 => c4654 h p104 n143 n160 n159 n39 n135 n158 n78 n75 n54 n157 n42
  c4998 h p143 n199 n179 n319 n197 n177 p302 n157 n159 n137 n309

theorem c5185 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e94 x) → (¬ e141 x) → (¬ e125 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n94 n141 n125 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n120 : ¬ e120 x := fun p120 => c4846 h p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n101 : ¬ e101 x := fun p101 => c4866 h n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let p165 : e165 x := Classical.byContradiction fun n165 => c5184 h n165 n94 n141 n125 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n96 : ¬ e96 x := fun p96 => c890 h p96 p165
  let n104 : ¬ e104 x := fun p104 => c1009 h p104 p165
  let n102 : ¬ e102 x := fun p102 => c4963 h p102 p165 n119 n157 n159 n135 n117
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c5186 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e165 x) → (¬ e87 x) → (¬ e31 x) → (¬ e28 x) → (¬ e204 x) → (¬ e141 x) → (¬ e125 x) → (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e40 x) → (¬ e123 x) → (¬ e173 x) → (¬ e43 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n165 n87 n31 n28 n204 n141 n125 n93 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c5185 h n94 n141 n125 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let n208 : ¬ e208 x := fun p208 => c833 h p94 p208
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n203 : ¬ e203 x := fun p203 => c831 h p94 p203
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let p111 : e111 x := Classical.byContradiction fun n111 => c5168 h n141 n111 n304 n165 n87 n31 n28 n204 n125 n267 n208 n207 n203 n134 n93 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5187 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e95 x) → (¬ e103 x) → (¬ e127 x) → (¬ e40 x) → (¬ e123 x) → (¬ e173 x) → (¬ e43 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n93 n95 n103 n127 n40 n123 n173 n43 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let p76 : e76 x := Classical.byContradiction fun n76 => c5165 h n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n101 : ¬ e101 x := fun p101 => c4866 h n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let p55 : e55 x := Classical.byContradiction fun n55 => c5181 h n55 n93 n95 n103 n127 n40 n123 n173 n43 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n125 : ¬ e125 x := fun p125 => c465 h p55 p125
  let n141 : ¬ e141 x := fun p141 => c470 h p55 p141
  let p94 : e94 x := Classical.byContradiction fun n94 => c5185 h n94 n141 n125 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let n204 : ¬ e204 x := fun p204 => c2509 h p63 p94 p204
  let n28 : ¬ e28 x := fun p28 => c2418 h p28 p63 p94
  let n31 : ¬ e31 x := fun p31 => c2435 h p31 p63 p94
  let n87 : ¬ e87 x := fun p87 => c2506 h p63 p87 p94
  let p165 : e165 x := Classical.byContradiction fun n165 => c5186 h n165 n87 n31 n28 n204 n141 n125 n93 n95 n103 n127 n40 n123 n173 n43 n277 p76 n175 n157 n151 n315 n275 n215 n189 n109 n64 n54 n42 n39 n137 n135 n309 n308 n117
  let n143 : ¬ e143 x := fun p143 => c1569 h p143 p165
  let n268 : ¬ e268 x := fun p268 => c1804 h p165 p268
  let n272 : ¬ e272 x := fun p272 => c1805 h p165 p272
  let p142 : e142 x := Classical.byContradiction fun n142 => c4852 h p165 n142 n134 n143 n141 n158 n78 n75 n157 n159 n54 n39 n42 n135
  let p271 : e271 x := Classical.byContradiction fun n271 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c1559 h p142 p271

theorem c5188 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e141 x) → e93 x → (¬ e280 x) → (¬ e123 x) → (¬ e115 x) → (¬ e155 x) → (¬ e173 x) → (¬ e121 x) → (¬ e277 x) → (¬ e177 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e275 x) → (¬ e109 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p191 n141 p93 n280 n123 n115 n155 n173 n121 n277 n177 p76 n175 n307 n157 n151 n275 n109 n137 n135 n309 n308 n117 =>
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let n293 : ¬ e293 x := fun p293 => c2563 h p76 p93 p293
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  let n289 : ¬ e289 x := fun p289 => c2045 h p191 p289
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let p302 : e302 x := Classical.byContradiction fun n302 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let n290 : ¬ e290 x := fun p290 => c2618 h p93 p191 p290
  let n294 : ¬ e294 x := fun p294 => c2619 h p93 p191 p294
  let n143 : ¬ e143 x := fun p143 => c4998 h p143 n199 n179 n319 n197 n177 p302 n157 n159 n137 n309
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let p183 : e183 x := Classical.byContradiction fun n183 => c4997 h n143 n141 n183 n199 n179 n311 n319 n197 n177 n173 n307 p302 n175 n157 n159 n137 n135 n309 n308
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  c4636 h p93 n105 n290 n294 n187 n293 n185 n300 n289 n199 n179 n119 n177 p76 n117

theorem c5189 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → e93 x → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e121 x) → (¬ e277 x) → (¬ e177 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n141 p93 n127 n123 n173 n121 n277 n177 p76 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117 =>
  let n317 : ¬ e317 x := fun p317 => c2565 h p76 p93 p317
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let n165 : ¬ e165 x := fun p165 => c806 h p93 p165
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n191 : ¬ e191 x := fun p191 => c5188 h p191 n141 p93 n280 n123 n115 n155 n173 n121 n277 n177 p76 n175 n307 n157 n151 n275 n109 n137 n135 n309 n308 n117
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n143 : ¬ e143 x := fun p143 => c1570 h p143 p167
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let p193 : e193 x := Classical.byContradiction fun n193 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let n181 : ¬ e181 x := fun p181 => c1939 h p181 p193
  let n183 : ¬ e183 x := fun p183 => c1971 h p183 p193
  let n312 : ¬ e312 x := fun p312 => c2060 h p193 p312
  c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199

theorem c5190 {x : ℕ → ℤ} (h : OddEvenBad x) : e113 x → e141 x → (¬ e273 x) → (¬ e269 x) → (¬ e107 x) → (¬ e99 x) → (¬ e97 x) → (¬ e280 x) → (¬ e279 x) → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e137 x) → (¬ e117 x) → False :=
  fun p113 p141 n273 n269 n107 n99 n97 n280 n279 n157 n119 n159 n137 n117 =>
  let n274 : ¬ e274 x := fun p274 => c1542 h p141 p274
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n270 : ¬ e270 x := fun p270 => c2644 h p113 p141 p270
  c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280

theorem c5191 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e121 x) → (¬ e277 x) → (¬ e177 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p93 n127 n123 n173 n121 n277 n177 p76 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117 =>
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n107 : ¬ e107 x := fun p107 => c793 h p93 p107
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n165 : ¬ e165 x := fun p165 => c806 h p93 p165
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  let n273 : ¬ e273 x := fun p273 => c2561 h p76 p93 p273
  let p141 : e141 x := Classical.byContradiction fun n141 => c5189 h n141 p93 n127 n123 n173 n121 n277 n177 p76 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n278 : ¬ e278 x := fun p278 => c1544 h p141 p278
  let n113 : ¬ e113 x := fun p113 => c5190 h p113 p141 n273 n269 n107 n99 n97 n280 n279 n157 n119 n159 n137 n117
  let p276 : e276 x := Classical.byContradiction fun n276 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n167 : ¬ e167 x := fun p167 => c1827 h p167 p276
  let n191 : ¬ e191 x := fun p191 => c2041 h p191 p276
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5192 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e105 x) → (¬ e294 x) → (¬ e290 x) → (¬ e300 x) → (¬ e289 x) → (¬ e199 x) → (¬ e179 x) → (¬ e107 x) → (¬ e99 x) → (¬ e97 x) → (¬ e177 x) → (¬ e299 x) → (¬ e197 x) → (¬ e119 x) → (¬ e117 x) → False :=
  fun p183 n105 n294 n290 n300 n289 n199 n179 n107 n99 n97 n177 n299 n197 n119 n117 =>
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  c3899 h p183 n294 n290 n99 n97 n107 n105 n299 n197 n185 n300 n289 n199 n179 n177 n119 n117

theorem c5193 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p95 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n52 : ¬ e52 x := fun p52 => c419 h p52 p76
  let n81 : ¬ e81 x := fun p81 => c760 h p81 p95
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  let n87 : ¬ e87 x := fun p87 => c773 h p87 p95
  let n89 : ¬ e89 x := fun p89 => c781 h p89 p95
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n99 : ¬ e99 x := fun p99 => c846 h p95 p99
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n111 : ¬ e111 x := fun p111 => c851 h p95 p111
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n174 : ¬ e174 x := fun p174 => c864 h p95 p174
  let n281 : ¬ e281 x := fun p281 => c874 h p95 p281
  let n283 : ¬ e283 x := fun p283 => c875 h p95 p283
  let n285 : ¬ e285 x := fun p285 => c876 h p95 p285
  let p191 : e191 x := Classical.byContradiction fun n191 => c5121 h p95 n304 n316 n191 n165 n127 n173 n175 n307 n303 n151 n315 n189 n135 n308
  let n73 : ¬ e73 x := fun p73 => c674 h p73 p191
  let n161 : ¬ e161 x := fun p161 => c1785 h p161 p191
  let n163 : ¬ e163 x := fun p163 => c1790 h p163 p191
  let n171 : ¬ e171 x := fun p171 => c1842 h p171 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n195 : ¬ e195 x := fun p195 => c2030 h p191 p195
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n243 : ¬ e243 x := fun p243 => c2038 h p191 p243
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  let n289 : ¬ e289 x := fun p289 => c2045 h p191 p289
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n313 : ¬ e313 x := fun p313 => c2601 h p76 p191 p313
  let n311 : ¬ e311 x := fun p311 => c2600 h p76 p191 p311
  let p302 : e302 x := Classical.byContradiction fun n302 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let n290 : ¬ e290 x := fun p290 => c2630 h p95 p191 p290
  let n284 : ¬ e284 x := fun p284 => c2628 h p95 p191 p284
  let n286 : ¬ e286 x := fun p286 => c2629 h p95 p191 p286
  let n294 : ¬ e294 x := fun p294 => c2631 h p95 p191 p294
  let n143 : ¬ e143 x := fun p143 => c4998 h p143 n199 n179 n319 n197 n177 p302 n157 n159 n137 n309
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n257 : ¬ e257 x := fun p257 => c1102 h p113 p257
  let n17 : ¬ e17 x := fun p17 => c2364 h p17 p95 p113
  let n18 : ¬ e18 x := fun p18 => c2375 h p18 p95 p113
  let n20 : ¬ e20 x := fun p20 => c2393 h p20 p95 p113
  let n183 : ¬ e183 x := fun p183 => c5192 h p183 n105 n294 n290 n300 n289 n199 n179 n107 n99 n97 n177 n299 n197 n119 n117
  let p141 : e141 x := Classical.byContradiction fun n141 => c4997 h n143 n141 n183 n199 n179 n311 n319 n197 n177 n173 n307 p302 n175 n157 n159 n137 n135 n309 n308
  let n55 : ¬ e55 x := fun p55 => c470 h p55 p141
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n169 : ¬ e169 x := fun p169 => c1521 h p141 p169
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n182 : ¬ e182 x := fun p182 => c1526 h p141 p182
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n19 : ¬ e19 x := fun p19 => c2392 h p19 p141 p191
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let p16 : e16 x := Classical.byContradiction fun n16 => c6 h n16 n17 n18 n19 n20
  let n176 : ¬ e176 x := fun p176 => c2591 h p76 p176 p187
  let n91 : ¬ e91 x := fun p91 => c2358 h p16 p91 p95
  let p184 : e184 x := Classical.byContradiction fun n184 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let p85 : e85 x := Classical.byContradiction fun n85 => c66 h n81 n161 n281 n83 n163 n282 n85 n165 n283 n87 n167 n284 n89 n169 n285 n91 n171 n286
  let n252 : ¬ e252 x := fun p252 => c1998 h p184 p252
  let n10 : ¬ e10 x := fun p10 => c2284 h p10 p141 p184
  let n244 : ¬ e244 x := fun p244 => c2648 h p113 p184 p244
  let n28 : ¬ e28 x := fun p28 => c123 h p28 p85
  let n31 : ¬ e31 x := fun p31 => c3331 h p31 n10 p302
  c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258

theorem c5194 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → e103 x → (¬ e127 x) → (¬ e304 x) → (¬ e280 x) → (¬ e316 x) → (¬ e173 x) → (¬ e153 x) → (¬ e177 x) → (¬ e319 x) → (¬ e279 x) → (¬ e197 x) → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n191 p103 n127 n304 n280 n316 n173 n153 n177 n319 n279 n197 n175 n307 n157 n151 n315 n189 n109 n137 n135 n309 n308 n117 =>
  let n165 : ¬ e165 x := fun p165 => c981 h p103 p165
  let n145 : ¬ e145 x := fun p145 => c977 h p103 p145
  let n141 : ¬ e141 x := fun p141 => c976 h p103 p141
  let n125 : ¬ e125 x := fun p125 => c971 h p103 p125
  let n113 : ¬ e113 x := fun p113 => c968 h p103 p113
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n111 : ¬ e111 x := fun p111 => c1061 h p111 p167
  let n143 : ¬ e143 x := fun p143 => c1570 h p143 p167
  let n147 : ¬ e147 x := fun p147 => c1622 h p147 p167
  let n179 : ¬ e179 x := fun p179 => c1812 h p167 p179
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n276 : ¬ e276 x := fun p276 => c1827 h p167 p276
  let n310 : ¬ e310 x := fun p310 => c1832 h p167 p310
  let n314 : ¬ e314 x := fun p314 => c1833 h p167 p314
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let p278 : e278 x := Classical.byContradiction fun n278 => c4653 h p103 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117
  let n181 : ¬ e181 x := fun p181 => c1947 h p181 p278
  let n183 : ¬ e183 x := fun p183 => c1981 h p183 p278
  let n311 : ¬ e311 x := fun p311 => c2172 h p278 p311
  let p312 : e312 x := Classical.byContradiction fun n312 => c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199
  let n193 : ¬ e193 x := fun p193 => c2060 h p193 p312
  let p317 : e317 x := Classical.byContradiction fun n317 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  let n313 : ¬ e313 x := fun p313 => c2252 h p313 p317
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c5195 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e40 x) → (¬ e123 x) → (¬ e173 x) → (¬ e43 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n127 n40 n123 n173 n43 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let p76 : e76 x := Classical.byContradiction fun n76 => c5165 h n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n93 : ¬ e93 x := fun p93 => c5191 h p93 n127 n123 n173 n121 n277 n177 p76 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n95 : ¬ e95 x := fun p95 => c5193 h p95 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let p103 : e103 x := Classical.byContradiction fun n103 => c5187 h n93 n95 n103 n127 n40 n123 n173 n43 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n113 : ¬ e113 x := fun p113 => c968 h p103 p113
  let p191 : e191 x := Classical.byContradiction fun n191 => c5194 h n191 p103 n127 n304 n280 n316 n173 n153 n177 n319 n279 n197 n175 n307 n157 n151 n315 n189 n109 n137 n135 n309 n308 n117
  let n111 : ¬ e111 x := fun p111 => c1067 h p111 p191
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  c4653 h p103 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117

theorem c5196 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e280 x) → (¬ e115 x) → (¬ e155 x) → (¬ e277 x) → e76 x → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e275 x) → (¬ e109 x) → (¬ e48 x) → (¬ e45 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e117 x) → False :=
  fun p127 n280 n115 n155 n277 p76 n157 n119 n159 n151 n275 n109 n48 n45 n42 n39 n137 n135 n117 =>
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n60 : ¬ e60 x := fun p60 => c520 h p60 p76
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n140 : ¬ e140 x := fun p140 => c1278 h p127 p140
  let n160 : ¬ e160 x := fun p160 => c1286 h p127 p160
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n101 : ¬ e101 x := fun p101 => c922 h p101 p113
  let p141 : e141 x := Classical.byContradiction fun n141 => c4862 h p127 n101 n141 p76 n157 n119 n159 n151 n109 n39 n42 n137 n135 n117
  let n138 : ¬ e138 x := fun p138 => c1466 h p138 p141
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n146 : ¬ e146 x := fun p146 => c1510 h p141 p146
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n148 : ¬ e148 x := fun p148 => c1512 h p141 p148
  c3625 h n146 n138 n147 n158 n140 n60 n137 n48 n57 n145 n148 n75 n157 n45 n78 n159 n160

theorem c5197 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e103 x) → (¬ e125 x) → (¬ e94 x) → (¬ e127 x) → (¬ e123 x) → (¬ e173 x) → (¬ e277 x) → e76 x → (¬ e175 x) → (¬ e307 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n103 n125 n94 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117 =>
  let n95 : ¬ e95 x := fun p95 => c5193 h p95 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n93 : ¬ e93 x := fun p93 => c5191 h p93 n127 n123 n173 n121 n277 n177 p76 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let p55 : e55 x := Classical.byContradiction fun n55 => c5179 h n94 n55 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let p141 : e141 x := Classical.byContradiction fun n141 => c5185 h n94 n141 n125 n93 n95 n103 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  c470 h p55 p141

theorem c5198 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e173 x) → (¬ e43 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n123 n173 n43 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5165 h n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n48 : ¬ e48 x := fun p48 => c380 h p48 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n304 : ¬ e304 x := fun p304 => c5172 h p304 n123 n173 n121 n153 n277 n177 n319 n279 n197 n175 n307 n157 n151 n315 n275 n189 n109 n137 n135 n309 n308 n117
  let n127 : ¬ e127 x := fun p127 => c5196 h p127 n280 n115 n155 n277 p76 n157 n119 n159 n151 n275 n109 n48 n45 n42 n39 n137 n135 n117
  let p40 : e40 x := Classical.byContradiction fun n40 => c5195 h n127 n40 n123 n173 n43 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let p103 : e103 x := Classical.byContradiction fun n103 => c5197 h n103 n125 n94 n127 n123 n173 n277 p76 n175 n307 n157 n151 n315 n275 n189 n109 n54 n42 n39 n137 n135 n309 n308 n117
  let n113 : ¬ e113 x := fun p113 => c968 h p103 p113
  let p191 : e191 x := Classical.byContradiction fun n191 => c5194 h n191 p103 n127 n304 n280 n316 n173 n153 n177 n319 n279 n197 n175 n307 n157 n151 n315 n189 n109 n137 n135 n309 n308 n117
  let n111 : ¬ e111 x := fun p111 => c1067 h p111 p191
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  c4653 h p103 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117

theorem c5200 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e141 x) → (¬ e93 x) → (¬ e101 x) → (¬ e280 x) → (¬ e272 x) → (¬ e268 x) → (¬ e143 x) → (¬ e103 x) → (¬ e95 x) → (¬ e279 x) → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e135 x) → (¬ e117 x) → False :=
  fun p102 n141 n93 n101 n280 n272 n268 n143 n103 n95 n279 n157 n119 n159 n135 n117 =>
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c5201 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e40 x) → (¬ e93 x) → e113 x → e123 x → (¬ e43 x) → e76 x → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → e63 x → (¬ e135 x) → (¬ e117 x) → False :=
  fun n141 n40 n93 p113 p123 n43 p76 n157 n119 n159 p63 n135 n117 =>
  let n101 : ¬ e101 x := fun p101 => c922 h p101 p113
  let n280 : ¬ e280 x := fun p280 => c1243 h p123 p280
  let n272 : ¬ e272 x := fun p272 => c1240 h p123 p272
  let n268 : ¬ e268 x := fun p268 => c1238 h p123 p268
  let n143 : ¬ e143 x := fun p143 => c1217 h p123 p143
  let n120 : ¬ e120 x := fun p120 => c1169 h p120 p123
  let n104 : ¬ e104 x := fun p104 => c995 h p104 p123
  let n103 : ¬ e103 x := fun p103 => c970 h p103 p123
  let n96 : ¬ e96 x := fun p96 => c883 h p96 p123
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n102 : ¬ e102 x := fun p102 => c5200 h p102 n141 n93 n101 n280 n272 n268 n143 n103 n95 n279 n157 n119 n159 n135 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n203 : ¬ e203 x := fun p203 => c831 h p94 p203
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let n28 : ¬ e28 x := fun p28 => c2418 h p28 p63 p94
  let p85 : e85 x := Classical.byContradiction fun n85 => c4702 h p123 n43 n215 n207 n203 n93 n85 n64 n40 n28 n109
  let p271 : e271 x := Classical.byContradiction fun n271 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c2610 h p85 p113 p271

theorem c5202 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → e141 x → e113 x → (¬ e280 x) → (¬ e99 x) → e76 x → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e137 x) → (¬ e117 x) → False :=
  fun p102 p141 p113 n280 n99 p76 n157 n119 n159 n137 n117 =>
  let n273 : ¬ e273 x := fun p273 => c1541 h p141 p273
  let n107 : ¬ e107 x := fun p107 => c1029 h p107 p113
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n269 : ¬ e269 x := fun p269 => c958 h p102 p269
  let n97 : ¬ e97 x := fun p97 => c2566 h p76 p97 p102
  c5190 h p113 p141 n273 n269 n107 n99 n97 n280 n279 n157 n119 n159 n137 n117

theorem c5203 {x : ℕ → ℤ} (h : OddEvenBad x) : e97 x → (¬ e17 x) → e113 x → (¬ e16 x) → (¬ e18 x) → False :=
  fun p97 n17 p113 n16 n18 =>
  let n19 : ¬ e19 x := fun p19 => c2386 h p19 p97 p113
  let n20 : ¬ e20 x := fun p20 => c2394 h p20 p97 p113
  c6 h n16 n17 n18 n19 n20

theorem c5204 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → (¬ e93 x) → (¬ e97 x) → e113 x → (¬ e280 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e99 x) → (¬ e96 x) → (¬ e95 x) → e76 x → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e117 x) → False :=
  fun p141 n93 n97 p113 n280 n120 n104 n103 n99 n96 n95 p76 n157 n119 n159 n42 n39 n137 n117 =>
  let n107 : ¬ e107 x := fun p107 => c1029 h p107 p113
  let n101 : ¬ e101 x := fun p101 => c922 h p101 p113
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n273 : ¬ e273 x := fun p273 => c1541 h p141 p273
  let n102 : ¬ e102 x := fun p102 => c5202 h p102 p141 p113 n280 n99 p76 n157 n119 n159 n137 n117
  let p269 : e269 x := Classical.byContradiction fun n269 => c5190 h p113 p141 n273 n269 n107 n99 n97 n280 n279 n157 n119 n159 n137 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  c837 h p94 p269


end Erdos789.Ten
