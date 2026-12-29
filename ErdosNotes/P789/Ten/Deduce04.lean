import ErdosNotes.P789.Ten.Deduce03

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c3470 {x : ℕ → ℤ} (h : OddEvenBad x) : e77 x → (¬ e220 x) → (¬ e212 x) → (¬ e117 x) → (¬ e75 x) → (¬ e102 x) → (¬ e76 x) → e133 x → False :=
  fun p77 n220 n212 n117 n75 n102 n76 p133 =>
  let n208 : ¬ e208 x := fun p208 => c1341 h p133 p208
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n211 : ¬ e211 x := fun p211 => c2604 h p77 p94 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3472 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → (¬ e97 x) → (¬ e273 x) → (¬ e105 x) → (¬ e145 x) → e133 x → False :=
  fun p75 n97 n273 n105 n145 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n274 : ¬ e274 x := fun p274 => c1362 h p133 p274
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280

theorem c3475 {x : ℕ → ℤ} (h : OddEvenBad x) : e275 x → (¬ e75 x) → (¬ e102 x) → e146 x → (¬ e76 x) → (¬ e58 x) → (¬ e57 x) → (¬ e60 x) → (¬ e45 x) → (¬ e145 x) → e133 x → False :=
  fun p275 n75 n102 p146 n76 n58 n57 n60 n45 n145 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n239 : ¬ e239 x := fun p239 => c1616 h p146 p239
  let n233 : ¬ e233 x := fun p233 => c1615 h p146 p233
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n80 : ¬ e80 x := fun p80 => c748 h p80 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n56 : ¬ e56 x := fun p56 => c484 h p56 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let n44 : ¬ e44 x := fun p44 => c344 h p44 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n46 : ¬ e46 x := fun p46 => c378 h p46 p275
  let n94 : ¬ e94 x := fun p94 => c838 h p94 p275
  let p157 : e157 x := Classical.byContradiction fun n157 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n77 : ¬ e77 x := fun p77 => c3470 h p77 n220 n212 n117 n75 n102 n76 p133
  let n59 : ¬ e59 x := fun p59 => c513 h p59 p118
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c3479 {x : ℕ → ℤ} (h : OddEvenBad x) : e97 x → (¬ e57 x) → (¬ e60 x) → (¬ e58 x) → (¬ e145 x) → e102 x → (¬ e75 x) → (¬ e76 x) → e133 x → False :=
  fun p97 n57 n60 n58 n145 p102 n75 n76 p133 =>
  let n117 : ¬ e117 x := fun p117 => c2639 h p102 p117 p133
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n158 : ¬ e158 x := fun p158 => c953 h p102 p158
  let n118 : ¬ e118 x := fun p118 => c952 h p102 p118
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  let n110 : ¬ e110 x := fun p110 => c950 h p102 p110
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n112 : ¬ e112 x := fun p112 => c1078 h p112 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let p157 : e157 x := Classical.byContradiction fun n157 => c3453 h p97 n76 n239 n158 n157 n145 n60 n58 n57 p133
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n63 : ¬ e63 x := fun p63 => c2510 h p63 p102 p157
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c3480 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e105 x) → (¬ e97 x) → (¬ e57 x) → (¬ e60 x) → (¬ e45 x) → (¬ e273 x) → (¬ e145 x) → e102 x → (¬ e75 x) → e133 x → False :=
  fun n105 n97 n57 n60 n45 n273 n145 p102 n75 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n117 : ¬ e117 x := fun p117 => c2639 h p102 p117 p133
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  let n118 : ¬ e118 x := fun p118 => c952 h p102 p118
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  let n110 : ¬ e110 x := fun p110 => c950 h p102 p110
  let n106 : ¬ e106 x := fun p106 => c949 h p102 p106
  let n98 : ¬ e98 x := fun p98 => c909 h p98 p102
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n274 : ¬ e274 x := fun p274 => c1362 h p133 p274
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n112 : ¬ e112 x := fun p112 => c1078 h p112 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n108 : ¬ e108 x := fun p108 => c1039 h p108 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let p100 : e100 x := Classical.byContradiction fun n100 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  let p157 : e157 x := Classical.byContradiction fun n157 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let n109 : ¬ e109 x := fun p109 => c918 h p100 p109
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n63 : ¬ e63 x := fun p63 => c2510 h p63 p102 p157
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c3481 {x : ℕ → ℤ} (h : OddEvenBad x) : e105 x → (¬ e153 x) → e102 x → e133 x → False :=
  fun p105 n153 p102 p133 =>
  let n117 : ¬ e117 x := fun p117 => c2639 h p102 p117 p133
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  let n277 : ¬ e277 x := fun p277 => c961 h p102 p277
  let n275 : ¬ e275 x := fun p275 => c960 h p102 p275
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n109 : ¬ e109 x := fun p109 => c1017 h p105 p109
  let n113 : ¬ e113 x := fun p113 => c1018 h p105 p113
  let n157 : ¬ e157 x := fun p157 => c1022 h p105 p157
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3482 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e97 x) → (¬ e57 x) → (¬ e60 x) → (¬ e145 x) → e102 x → (¬ e75 x) → e133 x → False :=
  fun p153 n97 n57 n60 n145 p102 n75 p133 =>
  let n76 : ¬ e76 x := fun p76 => c2570 h p76 p102 p133
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n273 : ¬ e273 x := fun p273 => c3454 h p273 n76 p153 p133
  let n45 : ¬ e45 x := fun p45 => c3456 h p45 n76 p153 p133
  c3480 h n105 n97 n57 n60 n45 n273 n145 p102 n75 p133

theorem c3483 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e97 x) → (¬ e57 x) → (¬ e60 x) → (¬ e145 x) → e102 x → (¬ e75 x) → e133 x → False :=
  fun n157 n97 n57 n60 n145 p102 n75 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n153 : ¬ e153 x := fun p153 => c3482 h p153 n97 n57 n60 n145 p102 n75 p133
  let n105 : ¬ e105 x := fun p105 => c3481 h p105 n153 p102 p133
  let n117 : ¬ e117 x := fun p117 => c2639 h p102 p117 p133
  let n76 : ¬ e76 x := fun p76 => c2570 h p76 p102 p133
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  let n277 : ¬ e277 x := fun p277 => c961 h p102 p277
  let n275 : ¬ e275 x := fun p275 => c960 h p102 p275
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n158 : ¬ e158 x := fun p158 => c953 h p102 p158
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n274 : ¬ e274 x := fun p274 => c1362 h p133 p274
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n148 : ¬ e148 x := fun p148 => c1321 h p133 p148
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n140 : ¬ e140 x := fun p140 => c1316 h p133 p140
  let n138 : ¬ e138 x := fun p138 => c1314 h p133 p138
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let p273 : e273 x := Classical.byContradiction fun n273 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let n146 : ¬ e146 x := fun p146 => c1617 h p146 p273
  let n233 : ¬ e233 x := fun p233 => c2121 h p233 p273
  let p45 : e45 x := Classical.byContradiction fun n45 => c26 h n45 n137 n138 n48 n139 n140 n57 n145 n146 n60 n147 n148 n75 n157 n158 n78 n159 n160
  let n46 : ¬ e46 x := fun p46 => c361 h p45 p46
  let n109 : ¬ e109 x := fun p109 => c367 h p45 p109
  let p58 : e58 x := Classical.byContradiction fun n58 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  c504 h p58 p113

theorem c3484 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e102 x → (¬ e75 x) → e133 x → False :=
  fun p157 p102 n75 p133 =>
  let n117 : ¬ e117 x := fun p117 => c2639 h p102 p117 p133
  let n76 : ¬ e76 x := fun p76 => c2570 h p76 p102 p133
  let n211 : ¬ e211 x := fun p211 => c955 h p102 p211
  let n207 : ¬ e207 x := fun p207 => c954 h p102 p207
  let n53 : ¬ e53 x := fun p53 => c435 h p53 p102
  let n208 : ¬ e208 x := fun p208 => c1341 h p133 p208
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n80 : ¬ e80 x := fun p80 => c748 h p80 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n56 : ¬ e56 x := fun p56 => c484 h p56 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n44 : ¬ e44 x := fun p44 => c344 h p44 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n41 : ¬ e41 x := fun p41 => c2460 h p41 p102 p157
  let p219 : e219 x := Classical.byContradiction fun n219 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  c706 h p77 p219

theorem c3485 {x : ℕ → ℤ} (h : OddEvenBad x) : e58 x → (¬ e157 x) → (¬ e76 x) → (¬ e239 x) → e133 x → False :=
  fun p58 n157 n76 n239 p133 =>
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n64 : ¬ e64 x := fun p64 => c501 h p58 p64
  let n70 : ¬ e70 x := fun p70 => c502 h p58 p70
  let n153 : ¬ e153 x := fun p153 => c508 h p58 p153
  let n237 : ¬ e237 x := fun p237 => c512 h p58 p237
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3486 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e57 x) → (¬ e60 x) → (¬ e145 x) → e102 x → (¬ e75 x) → e133 x → False :=
  fun n57 n60 n145 p102 n75 p133 =>
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n76 : ¬ e76 x := fun p76 => c2570 h p76 p102 p133
  let n157 : ¬ e157 x := fun p157 => c3484 h p157 p102 n75 p133
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let p97 : e97 x := Classical.byContradiction fun n97 => c3483 h n157 n97 n57 n60 n145 p102 n75 p133
  c3479 h p97 n57 n60 n58 n145 p102 n75 n76 p133

theorem c3487 {x : ℕ → ℤ} (h : OddEvenBad x) : e113 x → e57 x → (¬ e157 x) → (¬ e76 x) → (¬ e239 x) → e133 x → False :=
  fun p113 p57 n157 n76 n239 p133 =>
  let n153 : ¬ e153 x := fun p153 => c497 h p57 p153
  let n64 : ¬ e64 x := fun p64 => c493 h p57 p64
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n70 : ¬ e70 x := fun p70 => c622 h p70 p113
  let n237 : ¬ e237 x := fun p237 => c1100 h p113 p237
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3488 {x : ℕ → ℤ} (h : OddEvenBad x) : e57 x → (¬ e145 x) → (¬ e157 x) → e102 x → e133 x → False :=
  fun p57 n145 n157 p102 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n76 : ¬ e76 x := fun p76 => c2570 h p76 p102 p133
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n117 : ¬ e117 x := fun p117 => c2639 h p102 p117 p133
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  let n277 : ¬ e277 x := fun p277 => c961 h p102 p277
  let n275 : ¬ e275 x := fun p275 => c960 h p102 p275
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n274 : ¬ e274 x := fun p274 => c1362 h p133 p274
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n153 : ¬ e153 x := fun p153 => c497 h p57 p153
  let n105 : ¬ e105 x := fun p105 => c3481 h p105 n153 p102 p133
  let n113 : ¬ e113 x := fun p113 => c3487 h p113 p57 n157 n76 n239 p133
  let p109 : e109 x := Classical.byContradiction fun n109 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let p233 : e233 x := Classical.byContradiction fun n233 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let p273 : e273 x := Classical.byContradiction fun n273 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  c2121 h p233 p273

theorem c3489 {x : ℕ → ℤ} (h : OddEvenBad x) : e109 x → (¬ e105 x) → (¬ e145 x) → (¬ e157 x) → (¬ e117 x) → (¬ e76 x) → (¬ e279 x) → (¬ e239 x) → e133 x → False :=
  fun p109 n105 n145 n157 n117 n76 n279 n239 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n274 : ¬ e274 x := fun p274 => c1362 h p133 p274
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let p233 : e233 x := Classical.byContradiction fun n233 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let p273 : e273 x := Classical.byContradiction fun n273 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  c2121 h p233 p273

theorem c3490 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e145 x) → e102 x → (¬ e75 x) → e133 x → False :=
  fun n145 p102 n75 p133 =>
  let n157 : ¬ e157 x := fun p157 => c3484 h p157 p102 n75 p133
  let n117 : ¬ e117 x := fun p117 => c2639 h p102 p117 p133
  let n76 : ¬ e76 x := fun p76 => c2570 h p76 p102 p133
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  let n277 : ¬ e277 x := fun p277 => c961 h p102 p277
  let n275 : ¬ e275 x := fun p275 => c960 h p102 p275
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n57 : ¬ e57 x := fun p57 => c3488 h p57 n145 n157 p102 p133
  let p60 : e60 x := Classical.byContradiction fun n60 => c3486 h n57 n60 n145 p102 n75 p133
  let n64 : ¬ e64 x := fun p64 => c518 h p60 p64
  let n153 : ¬ e153 x := fun p153 => c523 h p60 p153
  let n105 : ¬ e105 x := fun p105 => c3481 h p105 n153 p102 p133
  let n109 : ¬ e109 x := fun p109 => c3489 h p109 n105 n145 n157 n117 n76 n279 n239 p133
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n70 : ¬ e70 x := fun p70 => c622 h p70 p113
  let n237 : ¬ e237 x := fun p237 => c1100 h p113 p237
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3491 {x : ℕ → ℤ} (h : OddEvenBad x) : e113 x → e102 x → e133 x → False :=
  fun p113 p102 p133 =>
  let n117 : ¬ e117 x := fun p117 => c2639 h p102 p117 p133
  let n76 : ¬ e76 x := fun p76 => c2570 h p76 p102 p133
  let n211 : ¬ e211 x := fun p211 => c955 h p102 p211
  let n207 : ¬ e207 x := fun p207 => c954 h p102 p207
  let n208 : ¬ e208 x := fun p208 => c1341 h p133 p208
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n212 : ¬ e212 x := fun p212 => c1097 h p113 p212
  let n219 : ¬ e219 x := fun p219 => c1098 h p113 p219
  let n220 : ¬ e220 x := fun p220 => c1099 h p113 p220
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3492 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e75 x) → e133 x → False :=
  fun p102 n75 p133 =>
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n156 : ¬ e156 x := fun p156 => c1327 h p133 p156
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n152 : ¬ e152 x := fun p152 => c1325 h p133 p152
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n150 : ¬ e150 x := fun p150 => c1323 h p133 p150
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n158 : ¬ e158 x := fun p158 => c953 h p102 p158
  let n275 : ¬ e275 x := fun p275 => c960 h p102 p275
  let n277 : ¬ e277 x := fun p277 => c961 h p102 p277
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  let n117 : ¬ e117 x := fun p117 => c2639 h p102 p117 p133
  let n157 : ¬ e157 x := fun p157 => c3484 h p157 p102 n75 p133
  let p145 : e145 x := Classical.byContradiction fun n145 => c3490 h n145 p102 n75 p133
  let n153 : ¬ e153 x := fun p153 => c1594 h p145 p153
  let n154 : ¬ e154 x := fun p154 => c1595 h p145 p154
  let n113 : ¬ e113 x := fun p113 => c3491 h p113 p102 p133
  let p109 : e109 x := Classical.byContradiction fun n109 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n63 : ¬ e63 x := fun p63 => c545 h p63 p109
  let n69 : ¬ e69 x := fun p69 => c611 h p69 p109
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c3493 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → e109 x → (¬ e153 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun p145 p109 n153 n157 n75 p133 =>
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n69 : ¬ e69 x := fun p69 => c611 h p69 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n63 : ¬ e63 x := fun p63 => c545 h p63 p109
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n156 : ¬ e156 x := fun p156 => c1327 h p133 p156
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n152 : ¬ e152 x := fun p152 => c1325 h p133 p152
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n150 : ¬ e150 x := fun p150 => c1323 h p133 p150
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n154 : ¬ e154 x := fun p154 => c1595 h p145 p154
  let n237 : ¬ e237 x := fun p237 => c1605 h p145 p237
  let n239 : ¬ e239 x := fun p239 => c1606 h p145 p239
  let p158 : e158 x := Classical.byContradiction fun n158 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let p76 : e76 x := Classical.byContradiction fun n76 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c698 h p76 p158

theorem c3494 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → e109 x → (¬ e153 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun p239 p109 n153 n157 n75 p133 =>
  let n69 : ¬ e69 x := fun p69 => c611 h p69 p109
  let n63 : ¬ e63 x := fun p63 => c545 h p63 p109
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n156 : ¬ e156 x := fun p156 => c1327 h p133 p156
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n152 : ¬ e152 x := fun p152 => c1325 h p133 p152
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n150 : ¬ e150 x := fun p150 => c1323 h p133 p150
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n154 : ¬ e154 x := fun p154 => c1722 h p154 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c3495 {x : ℕ → ℤ} (h : OddEvenBad x) : e154 x → (¬ e239 x) → (¬ e145 x) → (¬ e105 x) → (¬ e97 x) → (¬ e70 x) → (¬ e64 x) → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → e133 x → False :=
  fun p154 n239 n145 n105 n97 n70 n64 n117 n153 n157 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n274 : ¬ e274 x := fun p274 => c1362 h p133 p274
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n237 : ¬ e237 x := fun p237 => c1721 h p154 p237
  let n279 : ¬ e279 x := fun p279 => c1724 h p154 p279
  let p76 : e76 x := Classical.byContradiction fun n76 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let p273 : e273 x := Classical.byContradiction fun n273 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  c2578 h p76 p133 p273

theorem c3496 {x : ℕ → ℤ} (h : OddEvenBad x) : e109 x → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun p109 n117 n153 n157 n75 p133 =>
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n156 : ¬ e156 x := fun p156 => c1327 h p133 p156
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n152 : ¬ e152 x := fun p152 => c1325 h p133 p152
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n150 : ¬ e150 x := fun p150 => c1323 h p133 p150
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n63 : ¬ e63 x := fun p63 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n69 : ¬ e69 x := fun p69 => c611 h p69 p109
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n145 : ¬ e145 x := fun p145 => c3493 h p145 p109 n153 n157 n75 p133
  let n239 : ¬ e239 x := fun p239 => c3494 h p239 p109 n153 n157 n75 p133
  let n154 : ¬ e154 x := fun p154 => c3495 h p154 n239 n145 n105 n97 n70 n64 n117 n153 n157 p133
  let p158 : e158 x := Classical.byContradiction fun n158 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n76 : ¬ e76 x := fun p76 => c698 h p76 p158
  let p279 : e279 x := Classical.byContradiction fun n279 => c3489 h p109 n105 n145 n157 n117 n76 n279 n239 p133
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c2131 h p237 p279

theorem c3497 {x : ℕ → ℤ} (h : OddEvenBad x) : e158 x → (¬ e117 x) → (¬ e75 x) → e133 x → False :=
  fun p158 n117 n75 p133 =>
  let n102 : ¬ e102 x := fun p102 => c3492 h p102 n75 p133
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n80 : ¬ e80 x := fun p80 => c748 h p80 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n56 : ¬ e56 x := fun p56 => c484 h p56 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n44 : ¬ e44 x := fun p44 => c344 h p44 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n53 : ¬ e53 x := fun p53 => c437 h p53 p158
  let n76 : ¬ e76 x := fun p76 => c698 h p76 p158
  let n77 : ¬ e77 x := fun p77 => c705 h p77 p158
  let n118 : ¬ e118 x := fun p118 => c1143 h p118 p158
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c258 h p41 p94

theorem c3498 {x : ℕ → ℤ} (h : OddEvenBad x) : e154 x → (¬ e239 x) → (¬ e76 x) → (¬ e109 x) → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → e133 x → False :=
  fun p154 n239 n76 n109 n117 n153 n157 p133 =>
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n113 : ¬ e113 x := fun p113 => c1091 h p113 p154
  let n237 : ¬ e237 x := fun p237 => c1721 h p154 p237
  let n277 : ¬ e277 x := fun p277 => c1723 h p154 p277
  let n279 : ¬ e279 x := fun p279 => c1724 h p154 p279
  let p275 : e275 x := Classical.byContradiction fun n275 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n64 : ¬ e64 x := fun p64 => c563 h p64 p275
  let n70 : ¬ e70 x := fun p70 => c630 h p70 p275
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3499 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → (¬ e279 x) → (¬ e275 x) → (¬ e109 x) → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → e133 x → False :=
  fun p237 n279 n275 n109 n117 n153 n157 p133 =>
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n113 : ¬ e113 x := fun p113 => c1100 h p113 p237
  let n277 : ¬ e277 x := fun p277 => c2129 h p237 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3500 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e279 x) → e63 x → (¬ e239 x) → (¬ e76 x) → (¬ e109 x) → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → e133 x → False :=
  fun n279 p63 n239 n76 n109 n117 n153 n157 p133 =>
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n237 : ¬ e237 x := fun p237 => c3499 h p237 n279 n275 n109 n117 n153 n157 p133
  let p70 : e70 x := Classical.byContradiction fun n70 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3501 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → (¬ e239 x) → (¬ e76 x) → (¬ e109 x) → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → e133 x → False :=
  fun p63 n239 n76 n109 n117 n153 n157 p133 =>
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let p279 : e279 x := Classical.byContradiction fun n279 => c3500 h n279 p63 n239 n76 n109 n117 n153 n157 p133
  let n70 : ¬ e70 x := fun p70 => c632 h p70 p279
  let n237 : ¬ e237 x := fun p237 => c2131 h p237 p279
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3502 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun n239 n76 n117 n153 n157 n75 p133 =>
  let n158 : ¬ e158 x := fun p158 => c3497 h p158 n117 n75 p133
  let n109 : ¬ e109 x := fun p109 => c3496 h p109 n117 n153 n157 n75 p133
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n156 : ¬ e156 x := fun p156 => c1327 h p133 p156
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n152 : ¬ e152 x := fun p152 => c1325 h p133 p152
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n150 : ¬ e150 x := fun p150 => c1323 h p133 p150
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n154 : ¬ e154 x := fun p154 => c3498 h p154 n239 n76 n109 n117 n153 n157 p133
  let n63 : ¬ e63 x := fun p63 => c3501 h p63 n239 n76 n109 n117 n153 n157 p133
  let p69 : e69 x := Classical.byContradiction fun n69 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n64 : ¬ e64 x := fun p64 => c552 h p64 p69
  let n113 : ¬ e113 x := fun p113 => c612 h p69 p113
  let n237 : ¬ e237 x := fun p237 => c618 h p69 p237
  let p70 : e70 x := Classical.byContradiction fun n70 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3503 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun n76 n117 n153 n157 n75 p133 =>
  let n102 : ¬ e102 x := fun p102 => c3492 h p102 n75 p133
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n80 : ¬ e80 x := fun p80 => c748 h p80 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n56 : ¬ e56 x := fun p56 => c484 h p56 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n44 : ¬ e44 x := fun p44 => c344 h p44 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let p239 : e239 x := Classical.byContradiction fun n239 => c3502 h n239 n76 n117 n153 n157 n75 p133
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let p94 : e94 x := Classical.byContradiction fun n94 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  let n41 : ¬ e41 x := fun p41 => c258 h p41 p94
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c3507 {x : ℕ → ℤ} (h : OddEvenBad x) : e292 x → (¬ e183 x) → (¬ e181 x) → (¬ e200 x) → (¬ e176 x) → (¬ e175 x) → (¬ e199 x) → e76 x → (¬ e75 x) → e133 x → False :=
  fun p292 n183 n181 n200 n176 n175 n199 p76 n75 p133 =>
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n182 : ¬ e182 x := fun p182 => c1961 h p182 p292
  let n184 : ¬ e184 x := fun p184 => c1999 h p184 p292
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c3508 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → (¬ e181 x) → (¬ e200 x) → (¬ e176 x) → (¬ e175 x) → (¬ e199 x) → e76 x → (¬ e117 x) → (¬ e75 x) → e133 x → False :=
  fun n183 n181 n200 n176 n175 n199 p76 n117 n75 p133 =>
  let n291 : ¬ e291 x := fun p291 => c2579 h p76 p133 p291
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n292 : ¬ e292 x := fun p292 => c3507 h p292 n183 n181 n200 n176 n175 n199 p76 n75 p133
  let p300 : e300 x := Classical.byContradiction fun n300 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n182 : ¬ e182 x := fun p182 => c1963 h p182 p300
  let n184 : ¬ e184 x := fun p184 => c2000 h p184 p300
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c3511 {x : ℕ → ℤ} (h : OddEvenBad x) : e200 x → (¬ e175 x) → (¬ e199 x) → e94 x → (¬ e291 x) → (¬ e299 x) → (¬ e197 x) → (¬ e117 x) → e133 x → False :=
  fun p200 n175 n199 p94 n291 n299 n197 n117 p133 =>
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n181 : ¬ e181 x := fun p181 => c1943 h p181 p200
  let n183 : ¬ e183 x := fun p183 => c1975 h p183 p200
  let n300 : ¬ e300 x := fun p300 => c2088 h p200 p300
  let n292 : ¬ e292 x := fun p292 => c2623 h p94 p200 p292
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c3512 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → (¬ e181 x) → (¬ e175 x) → (¬ e199 x) → e76 x → (¬ e117 x) → (¬ e75 x) → e133 x → False :=
  fun n183 n181 n175 n199 p76 n117 n75 p133 =>
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n291 : ¬ e291 x := fun p291 => c2579 h p76 p133 p291
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n102 : ¬ e102 x := fun p102 => c3492 h p102 n75 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n200 : ¬ e200 x := fun p200 => c3511 h p200 n175 n199 p94 n291 n299 n197 n117 p133
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let p176 : e176 x := Classical.byContradiction fun n176 => c3508 h n183 n181 n200 n176 n175 n199 p76 n117 n75 p133
  let n292 : ¬ e292 x := fun p292 => c1896 h p176 p292
  let n300 : ¬ e300 x := fun p300 => c1897 h p176 p300
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c3513 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → e127 x → e133 x → False :=
  fun p316 p127 p133 =>
  let n10 : ¬ e10 x := fun p10 => c2283 h p10 p133 p316
  let n11 : ¬ e11 x := fun p11 => c2308 h p11 p127 p316
  let n13 : ¬ e13 x := fun p13 => c2335 h p13 p133 p316
  c2773 h n11 n10 n13

theorem c3514 {x : ℕ → ℤ} (h : OddEvenBad x) : e318 x → (¬ e199 x) → e76 x → (¬ e117 x) → (¬ e75 x) → e133 x → False :=
  fun p318 n199 p76 n117 n75 p133 =>
  let n175 : ¬ e175 x := fun p175 => c1891 h p175 p318
  let n181 : ¬ e181 x := fun p181 => c1956 h p181 p318
  let n183 : ¬ e183 x := fun p183 => c1991 h p183 p318
  c3512 h n183 n181 n175 n199 p76 n117 n75 p133

theorem c3515 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e199 x) → (¬ e191 x) → (¬ e316 x) → (¬ e317 x) → (¬ e193 x) → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun n199 n191 n316 n317 n193 n117 n153 n157 n75 p133 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c3503 h n76 n117 n153 n157 n75 p133
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n315 : ¬ e315 x := fun p315 => c1368 h p133 p315
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n318 : ¬ e318 x := fun p318 => c3514 h p318 n199 p76 n117 n75 p133
  let p195 : e195 x := Classical.byContradiction fun n195 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let n175 : ¬ e175 x := fun p175 => c1870 h p175 p195
  let n181 : ¬ e181 x := fun p181 => c1940 h p181 p195
  let n183 : ¬ e183 x := fun p183 => c1972 h p183 p195
  c3512 h n183 n181 n175 n199 p76 n117 n75 p133

theorem c3516 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → (¬ e257 x) → (¬ e193 x) → e63 x → e94 x → e76 x → e133 x → False :=
  fun p199 n257 n193 p63 p94 p76 p133 =>
  let n31 : ¬ e31 x := fun p31 => c2435 h p31 p63 p94
  let n28 : ¬ e28 x := fun p28 => c2418 h p28 p63 p94
  let n251 : ¬ e251 x := fun p251 => c2577 h p76 p133 p251
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n243 : ¬ e243 x := fun p243 => c1355 h p133 p243
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n167 : ¬ e167 x := fun p167 => c1815 h p167 p199
  let n181 : ¬ e181 x := fun p181 => c1942 h p181 p199
  let n183 : ¬ e183 x := fun p183 => c1974 h p183 p199
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let n244 : ¬ e244 x := fun p244 => c2603 h p76 p199 p244
  let n258 : ¬ e258 x := fun p258 => c2520 h p63 p199 p258
  let n252 : ¬ e252 x := fun p252 => c2622 h p94 p199 p252
  c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258

theorem c3517 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e310 x) → (¬ e314 x) → (¬ e179 x) → (¬ e199 x) → (¬ e313 x) → (¬ e145 x) → (¬ e309 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → e133 x → False :=
  fun p183 n310 n314 n179 n199 n313 n145 n309 n319 n197 n157 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310

theorem c3518 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → (¬ e145 x) → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun p63 n145 n117 n153 n157 n75 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n102 : ¬ e102 x := fun p102 => c3492 h p102 n75 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let p76 : e76 x := Classical.byContradiction fun n76 => c3503 h n76 n117 n153 n157 n75 p133
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n309 : ¬ e309 x := fun p309 => c842 h p94 p309
  let n275 : ¬ e275 x := fun p275 => c838 h p94 p275
  let n126 : ¬ e126 x := fun p126 => c827 h p94 p126
  let n273 : ¬ e273 x := fun p273 => c2578 h p76 p133 p273
  let n142 : ¬ e142 x := fun p142 => c2576 h p76 p133 p142
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n60 : ¬ e60 x := fun p60 => c520 h p60 p76
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n158 : ¬ e158 x := fun p158 => c3497 h p158 n117 n75 p133
  let n109 : ¬ e109 x := fun p109 => c3496 h p109 n117 n153 n157 n75 p133
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n274 : ¬ e274 x := fun p274 => c1362 h p133 p274
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n156 : ¬ e156 x := fun p156 => c1327 h p133 p156
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n148 : ¬ e148 x := fun p148 => c1321 h p133 p148
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n144 : ¬ e144 x := fun p144 => c1319 h p133 p144
  let n143 : ¬ e143 x := fun p143 => c1318 h p133 p143
  let n141 : ¬ e141 x := fun p141 => c1317 h p133 p141
  let n140 : ¬ e140 x := fun p140 => c1316 h p133 p140
  let n138 : ¬ e138 x := fun p138 => c1314 h p133 p138
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n125 : ¬ e125 x := fun p125 => c1245 h p125 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n128 : ¬ e128 x := fun p128 => c2513 h p63 p128 p133
  let p146 : e146 x := Classical.byContradiction fun n146 => c26 h n45 n137 n138 n48 n139 n140 n57 n145 n146 n60 n147 n148 n75 n157 n158 n78 n159 n160
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n154 : ¬ e154 x := fun p154 => c1613 h p146 p154
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n257 : ¬ e257 x := fun p257 => c1102 h p113 p257
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  let n27 : ¬ e27 x := fun p27 => c2411 h p27 p94 p113
  let n30 : ¬ e30 x := fun p30 => c2430 h p30 p94 p113
  let p97 : e97 x := Classical.byContradiction fun n97 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let p127 : e127 x := Classical.byContradiction fun n127 => c3029 h n128 n27 n155 n156 n30 n127 n154 n125 n126 n54 n141 n69 n153 n143 n72 n144 n142
  let n313 : ¬ e313 x := fun p313 => c2567 h p76 p97 p313
  let n316 : ¬ e316 x := fun p316 => c3513 h p316 p127 p133
  let n199 : ¬ e199 x := fun p199 => c3516 h p199 n257 n193 p63 p94 p76 p133
  let p191 : e191 x := Classical.byContradiction fun n191 => c3515 h n199 n191 n316 n317 n193 n117 n153 n157 n75 p133
  let n175 : ¬ e175 x := fun p175 => c1869 h p175 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n314 : ¬ e314 x := fun p314 => c2664 h p133 p191 p314
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n183 : ¬ e183 x := fun p183 => c3517 h p183 n310 n314 n179 n199 n313 n145 n309 n319 n197 n157 p133
  let p181 : e181 x := Classical.byContradiction fun n181 => c3512 h n183 n181 n175 n199 p76 n117 n75 p133
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310

theorem c3519 {x : ℕ → ℤ} (h : OddEvenBad x) : e154 x → (¬ e275 x) → (¬ e279 x) → (¬ e109 x) → (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → e133 x → False :=
  fun p154 n275 n279 n109 n117 n153 n157 p133 =>
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n113 : ¬ e113 x := fun p113 => c1091 h p113 p154
  let n277 : ¬ e277 x := fun p277 => c1723 h p154 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3520 {x : ℕ → ℤ} (h : OddEvenBad x) : e181 x → (¬ e172 x) → (¬ e33 x) → (¬ e196 x) → (¬ e195 x) → (¬ e171 x) → (¬ e36 x) → (¬ e194 x) → (¬ e193 x) → (¬ e186 x) → (¬ e185 x) → (¬ e170 x) → (¬ e69 x) → (¬ e60 x) → (¬ e57 x) → e133 x → False :=
  fun p181 n172 n33 n196 n195 n171 n36 n194 n193 n186 n185 n170 n69 n60 n57 p133 =>
  let n169 : ¬ e169 x := fun p169 => c1334 h p133 p169
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n188 : ¬ e188 x := fun p188 => c1938 h p181 p188
  c33 h n33 n169 n170 n36 n171 n172 n57 n185 n186 n60 n187 n188 n69 n193 n194 n72 n195 n196

theorem c3521 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e117 x) → (¬ e153 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun n117 n153 n157 n75 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n102 : ¬ e102 x := fun p102 => c3492 h p102 n75 p133
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n265 : ¬ e265 x := fun p265 => c1359 h p133 p265
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n225 : ¬ e225 x := fun p225 => c1346 h p133 p225
  let n216 : ¬ e216 x := fun p216 => c1343 h p133 p216
  let n208 : ¬ e208 x := fun p208 => c1341 h p133 p208
  let n169 : ¬ e169 x := fun p169 => c1334 h p133 p169
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n156 : ¬ e156 x := fun p156 => c1327 h p133 p156
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n152 : ¬ e152 x := fun p152 => c1325 h p133 p152
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n150 : ¬ e150 x := fun p150 => c1323 h p133 p150
  let n144 : ¬ e144 x := fun p144 => c1319 h p133 p144
  let n143 : ¬ e143 x := fun p143 => c1318 h p133 p143
  let n141 : ¬ e141 x := fun p141 => c1317 h p133 p141
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n129 : ¬ e129 x := fun p129 => c1305 h p129 p133
  let n125 : ¬ e125 x := fun p125 => c1245 h p125 p133
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n109 : ¬ e109 x := fun p109 => c3496 h p109 n117 n153 n157 n75 p133
  let n158 : ¬ e158 x := fun p158 => c3497 h p158 n117 n75 p133
  let p76 : e76 x := Classical.byContradiction fun n76 => c3503 h n76 n117 n153 n157 n75 p133
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n60 : ¬ e60 x := fun p60 => c520 h p60 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n142 : ¬ e142 x := fun p142 => c2576 h p76 p133 p142
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n126 : ¬ e126 x := fun p126 => c827 h p94 p126
  let n170 : ¬ e170 x := fun p170 => c830 h p94 p170
  let n203 : ¬ e203 x := fun p203 => c831 h p94 p203
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n215 : ¬ e215 x := fun p215 => c835 h p94 p215
  let n275 : ¬ e275 x := fun p275 => c838 h p94 p275
  let n154 : ¬ e154 x := fun p154 => c3519 h p154 n275 n279 n109 n117 n153 n157 p133
  let p63 : e63 x := Classical.byContradiction fun n63 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n128 : ¬ e128 x := fun p128 => c2513 h p63 p128 p133
  let n204 : ¬ e204 x := fun p204 => c2509 h p63 p94 p204
  let n28 : ¬ e28 x := fun p28 => c2418 h p28 p63 p94
  let n31 : ¬ e31 x := fun p31 => c2435 h p31 p63 p94
  let n87 : ¬ e87 x := fun p87 => c2506 h p63 p87 p94
  let p145 : e145 x := Classical.byContradiction fun n145 => c3518 h p63 n145 n117 n153 n157 n75 p133
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let p85 : e85 x := Classical.byContradiction fun n85 => c3035 h n204 n215 n28 n216 n85 n31 n40 n93 n208 n43 n95 n87 n64 n109 n203 n111 n207
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n186 : ¬ e186 x := fun p186 => c1599 h p145 p186
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n317 : ¬ e317 x := fun p317 => c1612 h p145 p317
  let n194 : ¬ e194 x := fun p194 => c1096 h p113 p194
  let n257 : ¬ e257 x := fun p257 => c1102 h p113 p257
  let n27 : ¬ e27 x := fun p27 => c2411 h p27 p94 p113
  let n30 : ¬ e30 x := fun p30 => c2430 h p30 p94 p113
  let n36 : ¬ e36 x := fun p36 => c2442 h p36 p94 p113
  let n89 : ¬ e89 x := fun p89 => c767 h p85 p89
  let n199 : ¬ e199 x := fun p199 => c3516 h p199 n257 n193 p63 p94 p76 p133
  let p127 : e127 x := Classical.byContradiction fun n127 => c3029 h n128 n27 n155 n156 n30 n127 n154 n125 n126 n54 n141 n69 n153 n143 n72 n144 n142
  let n37 : ¬ e37 x := fun p37 => c172 h p37 p127
  let n91 : ¬ e91 x := fun p91 => c785 h p91 p127
  let n131 : ¬ e131 x := fun p131 => c1274 h p127 p131
  let n226 : ¬ e226 x := fun p226 => c1289 h p127 p226
  let n266 : ¬ e266 x := fun p266 => c1296 h p127 p266
  let n316 : ¬ e316 x := fun p316 => c3513 h p316 p127 p133
  let p97 : e97 x := Classical.byContradiction fun n97 => c3044 h n89 n265 n111 n91 n99 n270 n276 n137 n97 n131 n266 n129 n109 n139 n269 n151 n275
  let p191 : e191 x := Classical.byContradiction fun n191 => c3515 h n199 n191 n316 n317 n193 n117 n153 n157 n75 p133
  let n46 : ¬ e46 x := fun p46 => c373 h p46 p97
  let n171 : ¬ e171 x := fun p171 => c1842 h p171 p191
  let n175 : ¬ e175 x := fun p175 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c2030 h p191 p195
  let n196 : ¬ e196 x := fun p196 => c2031 h p191 p196
  let p34 : e34 x := Classical.byContradiction fun n34 => c3039 h n34 n226 n235 n230 n225 n229 n129 n137 n131 n46 n139 n37 n64 n49 n151 n236
  let n33 : ¬ e33 x := fun p33 => c157 h p33 p34
  let n172 : ¬ e172 x := fun p172 => c2441 h p34 p172 p191
  let n181 : ¬ e181 x := fun p181 => c3520 h p181 n172 n33 n196 n195 n171 n36 n194 n193 n186 n185 n170 n69 n60 n57 p133
  let p183 : e183 x := Classical.byContradiction fun n183 => c3512 h n183 n181 n175 n199 p76 n117 n75 p133
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n188 : ¬ e188 x := fun p188 => c1970 h p183 p188
  c33 h n33 n169 n170 n36 n171 n172 n57 n185 n186 n60 n187 n188 n69 n193 n194 n72 n195 n196

theorem c3522 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → (¬ e153 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun p145 n153 n157 n75 p133 =>
  let p117 : e117 x := Classical.byContradiction fun n117 => c3521 h n117 n153 n157 n75 p133
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n156 : ¬ e156 x := fun p156 => c1327 h p133 p156
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n152 : ¬ e152 x := fun p152 => c1325 h p133 p152
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n150 : ¬ e150 x := fun p150 => c1323 h p133 p150
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n154 : ¬ e154 x := fun p154 => c1595 h p145 p154
  let n237 : ¬ e237 x := fun p237 => c1605 h p145 p237
  let p63 : e63 x := Classical.byContradiction fun n63 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let p64 : e64 x := Classical.byContradiction fun n64 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c544 h p63 p64

theorem c3523 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e117 x → (¬ e153 x) → (¬ e157 x) → e133 x → False :=
  fun p63 p117 n153 n157 p133 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n237 : ¬ e237 x := fun p237 => c2512 h p63 p117 p237
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3524 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun n153 n157 n75 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n156 : ¬ e156 x := fun p156 => c1327 h p133 p156
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n152 : ¬ e152 x := fun p152 => c1325 h p133 p152
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n150 : ¬ e150 x := fun p150 => c1323 h p133 p150
  let n148 : ¬ e148 x := fun p148 => c1321 h p133 p148
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n140 : ¬ e140 x := fun p140 => c1316 h p133 p140
  let n138 : ¬ e138 x := fun p138 => c1314 h p133 p138
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let p117 : e117 x := Classical.byContradiction fun n117 => c3521 h n117 n153 n157 n75 p133
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n145 : ¬ e145 x := fun p145 => c3522 h p145 n153 n157 n75 p133
  let n63 : ¬ e63 x := fun p63 => c3523 h p63 p117 n153 n157 p133
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n146 : ¬ e146 x := fun p146 => c1613 h p146 p154
  let n237 : ¬ e237 x := fun p237 => c1721 h p154 p237
  let p45 : e45 x := Classical.byContradiction fun n45 => c26 h n45 n137 n138 n48 n139 n140 n57 n145 n146 n60 n147 n148 n75 n157 n158 n78 n159 n160
  let p64 : e64 x := Classical.byContradiction fun n64 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c363 h p45 p64

theorem c3525 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e164 x) → e18 x → (¬ e163 x) → e77 x → (¬ e24 x) → (¬ e21 x) → (¬ e309 x) → e117 x → (¬ e45 x) → e153 x → (¬ e157 x) → e133 x → False :=
  fun p191 n164 p18 n163 p77 n24 n21 n309 p117 n45 p153 n157 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n178 : ¬ e178 x := fun p178 => c1338 h p133 p178
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n162 : ¬ e162 x := fun p162 => c1331 h p133 p162
  let n161 : ¬ e161 x := fun p161 => c1330 h p133 p161
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n175 : ¬ e175 x := fun p175 => c1869 h p175 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n313 : ¬ e313 x := fun p313 => c2704 h p153 p191 p313
  let n314 : ¬ e314 x := fun p314 => c2664 h p133 p191 p314
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n185 : ¬ e185 x := fun p185 => c2382 h p18 p185 p191
  let p187 : e187 x := Classical.byContradiction fun n187 => c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310
  let n176 : ¬ e176 x := fun p176 => c2658 h p117 p176 p187
  let n180 : ¬ e180 x := fun p180 => c2608 h p77 p180 p187
  c28 h n21 n161 n162 n24 n163 n164 n39 n173 n174 n42 n175 n176 n45 n177 n178 n48 n179 n180

theorem c3526 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun n76 n157 n75 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let p153 : e153 x := Classical.byContradiction fun n153 => c3524 h n153 n157 n75 p133
  let n20 : ¬ e20 x := fun p20 => c2396 h p20 p133 p153
  let n19 : ¬ e19 x := fun p19 => c2388 h p19 p133 p153
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n102 : ¬ e102 x := fun p102 => c3492 h p102 n75 p133
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n274 : ¬ e274 x := fun p274 => c1362 h p133 p274
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n265 : ¬ e265 x := fun p265 => c1359 h p133 p265
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n232 : ¬ e232 x := fun p232 => c1349 h p133 p232
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n221 : ¬ e221 x := fun p221 => c1344 h p133 p221
  let n178 : ¬ e178 x := fun p178 => c1338 h p133 p178
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n162 : ¬ e162 x := fun p162 => c1331 h p133 p162
  let n161 : ¬ e161 x := fun p161 => c1330 h p133 p161
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n143 : ¬ e143 x := fun p143 => c1318 h p133 p143
  let n141 : ¬ e141 x := fun p141 => c1317 h p133 p141
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n129 : ¬ e129 x := fun p129 => c1305 h p129 p133
  let n121 : ¬ e121 x := fun p121 => c1191 h p121 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n80 : ¬ e80 x := fun p80 => c748 h p80 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n56 : ¬ e56 x := fun p56 => c484 h p56 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let n44 : ¬ e44 x := fun p44 => c344 h p44 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n273 : ¬ e273 x := fun p273 => c3454 h p273 n76 p153 p133
  let n45 : ¬ e45 x := fun p45 => c3456 h p45 n76 p153 p133
  let n97 : ¬ e97 x := fun p97 => c3453 h p97 n76 n239 n158 n157 n145 n60 n58 n57 p133
  let p117 : e117 x := Classical.byContradiction fun n117 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let p146 : e146 x := Classical.byContradiction fun n146 => c3350 h p133 n48 n45 n146 n159 n75 p153
  let n231 : ¬ e231 x := fun p231 => c2652 h p117 p133 p231
  let n53 : ¬ e53 x := fun p53 => c2499 h p53 p117 p133
  let n186 : ¬ e186 x := fun p186 => c1614 h p146 p186
  let n233 : ¬ e233 x := fun p233 => c1615 h p146 p233
  let n275 : ¬ e275 x := fun p275 => c3475 h p275 n75 n102 p146 n76 n58 n57 n60 n45 n145 p133
  let p46 : e46 x := Classical.byContradiction fun n46 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n64 : ¬ e64 x := fun p64 => c371 h p46 p64
  let n89 : ¬ e89 x := fun p89 => c372 h p46 p89
  let n109 : ¬ e109 x := fun p109 => c374 h p46 p109
  let n309 : ¬ e309 x := fun p309 => c379 h p46 p309
  let n222 : ¬ e222 x := fun p222 => c2493 h p46 p133 p222
  let n262 : ¬ e262 x := fun p262 => c2494 h p46 p133 p262
  let n266 : ¬ e266 x := fun p266 => c2495 h p46 p133 p266
  let n25 : ¬ e25 x := fun p25 => c3457 h p25 p46 p117 n20 n19 p153
  let n123 : ¬ e123 x := fun p123 => c3460 h p123 n266 n275 n109 n89 n97 p133
  let p22 : e22 x := Classical.byContradiction fun n22 => c42 h n22 n121 n221 n25 n123 n222 n52 n141 n231 n55 n143 n232 n58 n145 n233 n61 n147 n234
  let n21 : ¬ e21 x := fun p21 => c98 h p21 p22
  let n24 : ¬ e24 x := fun p24 => c100 h p22 p24
  let n81 : ¬ e81 x := fun p81 => c104 h p22 p81
  let n82 : ¬ e82 x := fun p82 => c105 h p22 p82
  let n41 : ¬ e41 x := fun p41 => c2401 h p22 p41 p46
  let p83 : e83 x := Classical.byContradiction fun n83 => c3458 h n83 n82 n81 n24 n21 n123 n262 p146 n102 n273 n272 n145 n105 n60 n57 p133
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n91 : ¬ e91 x := fun p91 => c763 h p83 p91
  let n163 : ¬ e163 x := fun p163 => c766 h p83 p163
  let n17 : ¬ e17 x := fun p17 => c2363 h p17 p83 p153
  let n16 : ¬ e16 x := fun p16 => c2357 h p16 p46 p83
  let p131 : e131 x := Classical.byContradiction fun n131 => c3044 h n89 n265 n111 n91 n99 n270 n276 n137 n97 n131 n266 n129 n109 n139 n269 n151 n275
  let p18 : e18 x := Classical.byContradiction fun n18 => c6 h n16 n17 n18 n19 n20
  let n167 : ¬ e167 x := fun p167 => c1312 h p131 p167
  let n244 : ¬ e244 x := fun p244 => c2404 h p22 p131 p244
  let n164 : ¬ e164 x := fun p164 => c2403 h p22 p131 p164
  let n191 : ¬ e191 x := fun p191 => c3525 h p191 n164 p18 n163 p77 n24 n21 n309 p117 n45 p153 n157 p133
  let n199 : ¬ e199 x := fun p199 => c3461 h p199 n25 n266 n262 n222 n275 n109 n89 n64 p146 n45 n102 n231 n273 n97 n272 n255 n145 n105 n60 n58 n57 n191 p133
  let n180 : ¬ e180 x := fun p180 => c3464 h p180 n244 n167 n199 p22 n64 n76 n259 n257 n255 n197 n193 n70 n191 p133
  let n179 : ¬ e179 x := fun p179 => c3463 h p179 n199 n64 n76 n259 n257 n255 n197 n193 n70 n191 p133
  let n175 : ¬ e175 x := fun p175 => c3468 h p175 n259 n257 n193 n70 n76 n197 n255 n199 n64 n191 p133
  let p176 : e176 x := Classical.byContradiction fun n176 => c28 h n21 n161 n162 n24 n163 n164 n39 n173 n174 n42 n175 n176 n45 n177 n178 n48 n179 n180
  c3466 h p176 n180 n179 p18 n199 n186 n45 p117 n198 n197 n60 n57 p133

theorem c3527 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e199 x) → (¬ e191 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun n199 n191 n157 n75 p133 =>
  let p153 : e153 x := Classical.byContradiction fun n153 => c3524 h n153 n157 n75 p133
  let p310 : e310 x := Classical.byContradiction fun n310 => c3467 h p153 n310 n191 p133
  let n181 : ¬ e181 x := fun p181 => c2698 h p153 p181 p310
  let p76 : e76 x := Classical.byContradiction fun n76 => c3526 h n76 n157 n75 p133
  let n183 : ¬ e183 x := fun p183 => c3441 h p183 p133 p76 p153
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let p175 : e175 x := Classical.byContradiction fun n175 => c3512 h n183 n181 n175 n199 p76 n117 n75 p133
  let n300 : ¬ e300 x := fun p300 => c1888 h p175 p300
  c3447 h p175 n300 n199 p76 p153 n191 p133

theorem c3528 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun n191 n157 n75 p133 =>
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let p76 : e76 x := Classical.byContradiction fun n76 => c3526 h n76 n157 n75 p133
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n102 : ¬ e102 x := fun p102 => c3492 h p102 n75 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let p153 : e153 x := Classical.byContradiction fun n153 => c3524 h n153 n157 n75 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let p97 : e97 x := Classical.byContradiction fun n97 => c3369 h p133 n99 n119 n97 p76 n159 n117 p153
  let n30 : ¬ e30 x := fun p30 => c2429 h p30 p94 p97
  let n27 : ¬ e27 x := fun p27 => c2410 h p27 p94 p97
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n190 : ¬ e190 x := fun p190 => c1340 h p133 p190
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n166 : ¬ e166 x := fun p166 => c1333 h p133 p166
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let p310 : e310 x := Classical.byContradiction fun n310 => c3467 h p153 n310 n191 p133
  let n167 : ¬ e167 x := fun p167 => c1832 h p167 p310
  let p199 : e199 x := Classical.byContradiction fun n199 => c3527 h n199 n191 n157 n75 p133
  let n175 : ¬ e175 x := fun p175 => c1871 h p175 p199
  let n168 : ¬ e168 x := fun p168 => c2590 h p76 p168 p199
  let n176 : ¬ e176 x := fun p176 => c2593 h p76 p176 p199
  let n192 : ¬ e192 x := fun p192 => c2602 h p76 p192 p199
  let n63 : ¬ e63 x := fun p63 => c3516 h p199 n257 n193 p63 p94 p76 p133
  c30 h n27 n165 n166 n30 n167 n168 n39 n173 n174 n42 n175 n176 n63 n189 n190 n66 n191 n192

theorem c3529 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e75 x) → e133 x → False :=
  fun n157 n75 p133 =>
  let p153 : e153 x := Classical.byContradiction fun n153 => c3524 h n153 n157 n75 p133
  let p76 : e76 x := Classical.byContradiction fun n76 => c3526 h n76 n157 n75 p133
  let p191 : e191 x := Classical.byContradiction fun n191 => c3528 h n191 n157 n75 p133
  let n175 : ¬ e175 x := fun p175 => c1869 h p175 p191
  c3444 h p191 n175 p133 p76 p153

theorem c3530 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → e133 x → False :=
  fun n75 p133 =>
  let n208 : ¬ e208 x := fun p208 => c1341 h p133 p208
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n80 : ¬ e80 x := fun p80 => c748 h p80 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n56 : ¬ e56 x := fun p56 => c484 h p56 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n44 : ¬ e44 x := fun p44 => c344 h p44 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n102 : ¬ e102 x := fun p102 => c3492 h p102 n75 p133
  let p157 : e157 x := Classical.byContradiction fun n157 => c3529 h n157 n75 p133
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n77 : ¬ e77 x := fun p77 => c3470 h p77 n220 n212 n117 n75 n102 n76 p133
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n211 : ¬ e211 x := fun p211 => c2461 h p41 p118 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3532 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → e212 x → e133 x → False :=
  fun p70 p212 p133 =>
  let n153 : ¬ e153 x := fun p153 => c1703 h p153 p212
  let n113 : ¬ e113 x := fun p113 => c1097 h p113 p212
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n109 : ¬ e109 x := fun p109 => c621 h p70 p109
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3533 {x : ℕ → ℤ} (h : OddEvenBad x) : e212 x → e133 x → False :=
  fun p212 p133 =>
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n113 : ¬ e113 x := fun p113 => c1097 h p113 p212
  let n153 : ¬ e153 x := fun p153 => c1703 h p153 p212
  let n237 : ¬ e237 x := fun p237 => c2098 h p212 p237
  let n70 : ¬ e70 x := fun p70 => c3532 h p70 p212 p133
  let p64 : e64 x := Classical.byContradiction fun n64 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3534 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → (¬ e181 x) → (¬ e30 x) → (¬ e168 x) → (¬ e300 x) → (¬ e199 x) → (¬ e196 x) → (¬ e195 x) → (¬ e175 x) → (¬ e167 x) → (¬ e27 x) → (¬ e194 x) → (¬ e193 x) → e133 x → False :=
  fun n183 n181 n30 n168 n300 n199 n196 n195 n175 n167 n27 n194 n193 p133 =>
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n291 : ¬ e291 x := fun p291 => c2547 h p75 p133 p291
  let n182 : ¬ e182 x := fun p182 => c2542 h p75 p133 p182
  let n299 : ¬ e299 x := fun p299 => c692 h p75 p299
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n69 : ¬ e69 x := fun p69 => c609 h p69 p75
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n166 : ¬ e166 x := fun p166 => c1333 h p133 p166
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let p292 : e292 x := Classical.byContradiction fun n292 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let p184 : e184 x := Classical.byContradiction fun n184 => c3033 h n194 n27 n195 n196 n167 n165 n69 n166 n168 n72 n181 n182 n54 n183 n184 n30 n193
  c1999 h p184 p292

theorem c3535 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → e191 x → (¬ e46 x) → e133 x → False :=
  fun p183 p191 n46 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n260 : ¬ e260 x := fun p260 => c2040 h p191 p260
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n233 : ¬ e233 x := fun p233 => c2544 h p75 p133 p233
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let p145 : e145 x := Classical.byContradiction fun n145 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n259 : ¬ e259 x := fun p259 => c690 h p75 p259
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n249 : ¬ e249 x := fun p249 => c1357 h p133 p249
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n250 : ¬ e250 x := fun p250 => c2559 h p75 p183 p250
  c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260

theorem c3536 {x : ℕ → ℤ} (h : OddEvenBad x) : e181 x → e191 x → (¬ e46 x) → e133 x → False :=
  fun p181 p191 n46 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n260 : ¬ e260 x := fun p260 => c2040 h p191 p260
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n233 : ¬ e233 x := fun p233 => c2544 h p75 p133 p233
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let p145 : e145 x := Classical.byContradiction fun n145 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n259 : ¬ e259 x := fun p259 => c690 h p75 p259
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n249 : ¬ e249 x := fun p249 => c1357 h p133 p249
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n254 : ¬ e254 x := fun p254 => c1944 h p181 p254
  let n250 : ¬ e250 x := fun p250 => c2558 h p75 p181 p250
  c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260

theorem c3537 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e64 x → (¬ e153 x) → (¬ e237 x) → e133 x → False :=
  fun p30 p64 n153 n237 p133 =>
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n70 : ¬ e70 x := fun p70 => c622 h p70 p113
  let n224 : ¬ e224 x := fun p224 => c2528 h p64 p133 p224
  let n231 : ¬ e231 x := fun p231 => c2543 h p75 p133 p231
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n232 : ¬ e232 x := fun p232 => c1349 h p133 p232
  let n223 : ¬ e223 x := fun p223 => c1345 h p133 p223
  let n143 : ¬ e143 x := fun p143 => c1318 h p133 p143
  let n141 : ¬ e141 x := fun p141 => c1317 h p133 p141
  let n125 : ¬ e125 x := fun p125 => c1245 h p125 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n28 : ¬ e28 x := fun p28 => c115 h p28 p30
  let n31 : ¬ e31 x := fun p31 => c132 h p30 p31
  let n127 : ¬ e127 x := fun p127 => c140 h p30 p127
  c44 h n28 n125 n223 n31 n127 n224 n52 n141 n231 n55 n143 n232 n70 n153 n237 n73 n155 n238

theorem c3538 {x : ℕ → ℤ} (h : OddEvenBad x) : e196 x → e292 x → (¬ e183 x) → (¬ e181 x) → (¬ e168 x) → (¬ e167 x) → (¬ e199 x) → (¬ e175 x) → (¬ e30 x) → (¬ e27 x) → (¬ e63 x) → (¬ e46 x) → e133 x → False :=
  fun p196 p292 n183 n181 n168 n167 n199 n175 n30 n27 n63 n46 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n252 : ¬ e252 x := fun p252 => c2152 h p252 p292
  let n176 : ¬ e176 x := fun p176 => c1896 h p176 p292
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n233 : ¬ e233 x := fun p233 => c2544 h p75 p133 p233
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let p145 : e145 x := Classical.byContradiction fun n145 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n251 : ¬ e251 x := fun p251 => c2545 h p75 p133 p251
  let n259 : ¬ e259 x := fun p259 => c690 h p75 p259
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n249 : ¬ e249 x := fun p249 => c1357 h p133 p249
  let n247 : ¬ e247 x := fun p247 => c1356 h p133 p247
  let n190 : ¬ e190 x := fun p190 => c1340 h p133 p190
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n166 : ¬ e166 x := fun p166 => c1333 h p133 p166
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n179 : ¬ e179 x := fun p179 => c1918 h p179 p196
  let n187 : ¬ e187 x := fun p187 => c2014 h p187 p196
  let n191 : ¬ e191 x := fun p191 => c2031 h p191 p196
  let p192 : e192 x := Classical.byContradiction fun n192 => c30 h n27 n165 n166 n30 n167 n168 n39 n173 n174 n42 n175 n176 n63 n189 n190 n66 n191 n192
  let n260 : ¬ e260 x := fun p260 => c2052 h p192 p260
  let p248 : e248 x := Classical.byContradiction fun n248 => c53 h n40 n173 n247 n43 n175 n248 n52 n181 n251 n55 n183 n252 n76 n197 n259 n79 n199 n260
  let n250 : ¬ e250 x := fun p250 => c2149 h p248 p250
  let n254 : ¬ e254 x := fun p254 => c2150 h p248 p254
  c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260

theorem c3539 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e300 x) → (¬ e183 x) → (¬ e181 x) → (¬ e168 x) → (¬ e167 x) → (¬ e199 x) → (¬ e175 x) → (¬ e30 x) → (¬ e27 x) → (¬ e194 x) → (¬ e63 x) → (¬ e46 x) → e133 x → False :=
  fun n300 n183 n181 n168 n167 n199 n175 n30 n27 n194 n63 n46 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n233 : ¬ e233 x := fun p233 => c2544 h p75 p133 p233
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let p145 : e145 x := Classical.byContradiction fun n145 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n291 : ¬ e291 x := fun p291 => c2547 h p75 p133 p291
  let n251 : ¬ e251 x := fun p251 => c2545 h p75 p133 p251
  let n299 : ¬ e299 x := fun p299 => c692 h p75 p299
  let n259 : ¬ e259 x := fun p259 => c690 h p75 p259
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n249 : ¬ e249 x := fun p249 => c1357 h p133 p249
  let n247 : ¬ e247 x := fun p247 => c1356 h p133 p247
  let n190 : ¬ e190 x := fun p190 => c1340 h p133 p190
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n166 : ¬ e166 x := fun p166 => c1333 h p133 p166
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let p292 : e292 x := Classical.byContradiction fun n292 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n176 : ¬ e176 x := fun p176 => c1896 h p176 p292
  let n252 : ¬ e252 x := fun p252 => c2152 h p252 p292
  let n196 : ¬ e196 x := fun p196 => c3538 h p196 p292 n183 n181 n168 n167 n199 n175 n30 n27 n63 n46 p133
  let p195 : e195 x := Classical.byContradiction fun n195 => c3534 h n183 n181 n30 n168 n300 n199 n196 n195 n175 n167 n27 n194 n193 p133
  let n179 : ¬ e179 x := fun p179 => c1917 h p179 p195
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  let n191 : ¬ e191 x := fun p191 => c2030 h p191 p195
  let p192 : e192 x := Classical.byContradiction fun n192 => c30 h n27 n165 n166 n30 n167 n168 n39 n173 n174 n42 n175 n176 n63 n189 n190 n66 n191 n192
  let n260 : ¬ e260 x := fun p260 => c2052 h p192 p260
  let p248 : e248 x := Classical.byContradiction fun n248 => c53 h n40 n173 n247 n43 n175 n248 n52 n181 n251 n55 n183 n252 n76 n197 n259 n79 n199 n260
  let n250 : ¬ e250 x := fun p250 => c2149 h p248 p250
  let n254 : ¬ e254 x := fun p254 => c2150 h p248 p254
  c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260

theorem c3540 {x : ℕ → ℤ} (h : OddEvenBad x) : e300 x → (¬ e168 x) → (¬ e167 x) → (¬ e175 x) → (¬ e30 x) → (¬ e27 x) → (¬ e63 x) → e133 x → False :=
  fun p300 n168 n167 n175 n30 n27 n63 p133 =>
  let n190 : ¬ e190 x := fun p190 => c1340 h p133 p190
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n166 : ¬ e166 x := fun p166 => c1333 h p133 p166
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n176 : ¬ e176 x := fun p176 => c1897 h p176 p300
  let n191 : ¬ e191 x := fun p191 => c2046 h p191 p300
  let n192 : ¬ e192 x := fun p192 => c2054 h p192 p300
  c30 h n27 n165 n166 n30 n167 n168 n39 n173 n174 n42 n175 n176 n63 n189 n190 n66 n191 n192

theorem c3541 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e199 x) → e64 x → (¬ e153 x) → e133 x → False :=
  fun p183 n199 p64 n153 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n233 : ¬ e233 x := fun p233 => c2544 h p75 p133 p233
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let p145 : e145 x := Classical.byContradiction fun n145 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n259 : ¬ e259 x := fun p259 => c690 h p75 p259
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n315 : ¬ e315 x := fun p315 => c1368 h p133 p315
  let n249 : ¬ e249 x := fun p249 => c1357 h p133 p249
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n318 : ¬ e318 x := fun p318 => c1991 h p183 p318
  let n250 : ¬ e250 x := fun p250 => c2559 h p75 p183 p250
  let n191 : ¬ e191 x := fun p191 => c3535 h p183 p191 n46 p133
  let p316 : e316 x := Classical.byContradiction fun n316 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let p179 : e179 x := Classical.byContradiction fun n179 => c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260
  c1931 h p179 p316

theorem c3542 {x : ℕ → ℤ} (h : OddEvenBad x) : e181 x → (¬ e199 x) → e64 x → (¬ e153 x) → e133 x → False :=
  fun p181 n199 p64 n153 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n233 : ¬ e233 x := fun p233 => c2544 h p75 p133 p233
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let p145 : e145 x := Classical.byContradiction fun n145 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n259 : ¬ e259 x := fun p259 => c690 h p75 p259
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n315 : ¬ e315 x := fun p315 => c1368 h p133 p315
  let n249 : ¬ e249 x := fun p249 => c1357 h p133 p249
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n195 : ¬ e195 x := fun p195 => c1940 h p181 p195
  let n254 : ¬ e254 x := fun p254 => c1944 h p181 p254
  let n260 : ¬ e260 x := fun p260 => c1946 h p181 p260
  let n318 : ¬ e318 x := fun p318 => c1956 h p181 p318
  let n250 : ¬ e250 x := fun p250 => c2558 h p75 p181 p250
  let n191 : ¬ e191 x := fun p191 => c3536 h p181 p191 n46 p133
  let p316 : e316 x := Classical.byContradiction fun n316 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let p179 : e179 x := Classical.byContradiction fun n179 => c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260
  c1931 h p179 p316

theorem c3543 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e168 x) → (¬ e167 x) → (¬ e181 x) → (¬ e183 x) → (¬ e199 x) → (¬ e175 x) → (¬ e30 x) → (¬ e27 x) → (¬ e194 x) → (¬ e63 x) → (¬ e46 x) → e133 x → False :=
  fun n168 n167 n181 n183 n199 n175 n30 n27 n194 n63 n46 p133 =>
  let n300 : ¬ e300 x := fun p300 => c3540 h p300 n168 n167 n175 n30 n27 n63 p133
  c3539 h n300 n183 n181 n168 n167 n199 n175 n30 n27 n194 n63 n46 p133

theorem c3544 {x : ℕ → ℤ} (h : OddEvenBad x) : e168 x → (¬ e181 x) → (¬ e183 x) → (¬ e199 x) → (¬ e175 x) → e133 x → False :=
  fun p168 n181 n183 n199 n175 p133 =>
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n291 : ¬ e291 x := fun p291 => c2547 h p75 p133 p291
  let n299 : ¬ e299 x := fun p299 => c692 h p75 p299
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n292 : ¬ e292 x := fun p292 => c1836 h p168 p292
  let n300 : ¬ e300 x := fun p300 => c1837 h p168 p300
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c3545 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e199 x) → (¬ e175 x) → (¬ e30 x) → (¬ e27 x) → e64 x → (¬ e153 x) → e133 x → False :=
  fun n199 n175 n30 n27 p64 n153 p133 =>
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n194 : ¬ e194 x := fun p194 => c1096 h p113 p194
  let n63 : ¬ e63 x := fun p63 => c544 h p63 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n291 : ¬ e291 x := fun p291 => c2547 h p75 p133 p291
  let n299 : ¬ e299 x := fun p299 => c692 h p75 p299
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n183 : ¬ e183 x := fun p183 => c3541 h p183 n199 p64 n153 p133
  let n181 : ¬ e181 x := fun p181 => c3542 h p181 n199 p64 n153 p133
  let n168 : ¬ e168 x := fun p168 => c3544 h p168 n181 n183 n199 n175 p133
  let p167 : e167 x := Classical.byContradiction fun n167 => c3543 h n168 n167 n181 n183 n199 n175 n30 n27 n194 n63 n46 p133
  let n292 : ¬ e292 x := fun p292 => c1829 h p167 p292
  let n300 : ¬ e300 x := fun p300 => c1830 h p167 p300
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c3546 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → (¬ e30 x) → (¬ e27 x) → (¬ e194 x) → e64 x → e133 x → False :=
  fun p199 n30 n27 n194 p64 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n233 : ¬ e233 x := fun p233 => c2544 h p75 p133 p233
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let p145 : e145 x := Classical.byContradiction fun n145 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n182 : ¬ e182 x := fun p182 => c2542 h p75 p133 p182
  let n69 : ¬ e69 x := fun p69 => c609 h p69 p75
  let n166 : ¬ e166 x := fun p166 => c1333 h p133 p166
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n167 : ¬ e167 x := fun p167 => c1815 h p167 p199
  let n181 : ¬ e181 x := fun p181 => c1942 h p181 p199
  let n183 : ¬ e183 x := fun p183 => c1974 h p183 p199
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let n184 : ¬ e184 x := fun p184 => c2531 h p64 p184 p199
  let n196 : ¬ e196 x := fun p196 => c2532 h p64 p196 p199
  let n168 : ¬ e168 x := fun p168 => c2530 h p64 p168 p199
  c3033 h n194 n27 n195 n196 n167 n165 n69 n166 n168 n72 n181 n182 n54 n183 n184 n30 n193

theorem c3547 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → (¬ e153 x) → e211 x → e133 x → False :=
  fun p64 n153 p211 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n237 : ¬ e237 x := fun p237 => c2096 h p211 p237
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n233 : ¬ e233 x := fun p233 => c2544 h p75 p133 p233
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n315 : ¬ e315 x := fun p315 => c1368 h p133 p315
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let p145 : e145 x := Classical.byContradiction fun n145 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n194 : ¬ e194 x := fun p194 => c1096 h p113 p194
  let n27 : ¬ e27 x := fun p27 => c2414 h p27 p113 p211
  let n30 : ¬ e30 x := fun p30 => c3537 h p30 p64 n153 n237 p133
  let n199 : ¬ e199 x := fun p199 => c3546 h p199 n30 n27 n194 p64 p133
  let p175 : e175 x := Classical.byContradiction fun n175 => c3545 h n199 n175 n30 n27 p64 n153 p133
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n316 : ¬ e316 x := fun p316 => c1890 h p175 p316
  let n318 : ¬ e318 x := fun p318 => c1891 h p175 p318
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c3548 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → e211 x → e133 x → False :=
  fun n153 p211 p133 =>
  let n237 : ¬ e237 x := fun p237 => c2096 h p211 p237
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n64 : ¬ e64 x := fun p64 => c3547 h p64 n153 p211 p133
  let p70 : e70 x := Classical.byContradiction fun n70 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n109 : ¬ e109 x := fun p109 => c621 h p70 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3549 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e133 x → False :=
  fun p153 p133 =>
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n273 : ¬ e273 x := fun p273 => c2546 h p75 p133 p273
  let n60 : ¬ e60 x := fun p60 => c519 h p60 p75
  let n57 : ¬ e57 x := fun p57 => c494 h p57 p75
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let p97 : e97 x := Classical.byContradiction fun n97 => c3472 h p75 n97 n273 n105 n145 p133
  c3453 h p97 n76 n239 n158 n157 n145 n60 n58 n57 p133

theorem c3551 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e113 x) → e133 x → False :=
  fun p70 n113 p133 =>
  let n153 : ¬ e153 x := fun p153 => c3549 h p153 p133
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n109 : ¬ e109 x := fun p109 => c621 h p70 p109
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3552 {x : ℕ → ℤ} (h : OddEvenBad x) : e220 x → e133 x → False :=
  fun p220 p133 =>
  let n153 : ¬ e153 x := fun p153 => c3549 h p153 p133
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n113 : ¬ e113 x := fun p113 => c1099 h p113 p220
  let n237 : ¬ e237 x := fun p237 => c2102 h p220 p237
  let n70 : ¬ e70 x := fun p70 => c3551 h p70 n113 p133
  let p64 : e64 x := Classical.byContradiction fun n64 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3553 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e133 x → False :=
  fun p64 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n153 : ¬ e153 x := fun p153 => c3549 h p153 p133
  let n211 : ¬ e211 x := fun p211 => c3548 h n153 p211 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n219 : ¬ e219 x := fun p219 => c688 h p75 p219
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n208 : ¬ e208 x := fun p208 => c1341 h p133 p208
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n212 : ¬ e212 x := fun p212 => c3533 h p212 p133
  let n220 : ¬ e220 x := fun p220 => c3552 h p220 p133
  let p207 : e207 x := Classical.byContradiction fun n207 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n58 : ¬ e58 x := fun p58 => c3485 h p58 n157 n76 n239 p133
  let n233 : ¬ e233 x := fun p233 => c2544 h p75 p133 p233
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n315 : ¬ e315 x := fun p315 => c1368 h p133 p315
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n278 : ¬ e278 x := fun p278 => c1364 h p133 p278
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let p145 : e145 x := Classical.byContradiction fun n145 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n237 : ¬ e237 x := fun p237 => c3499 h p237 n279 n275 n109 n117 n153 n157 p133
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n30 : ¬ e30 x := fun p30 => c3537 h p30 p64 n153 n237 p133
  let n194 : ¬ e194 x := fun p194 => c1096 h p113 p194
  let n27 : ¬ e27 x := fun p27 => c2413 h p27 p113 p207
  let n199 : ¬ e199 x := fun p199 => c3546 h p199 n30 n27 n194 p64 p133
  let p175 : e175 x := Classical.byContradiction fun n175 => c3545 h n199 n175 n30 n27 p64 n153 p133
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n316 : ¬ e316 x := fun p316 => c1890 h p175 p316
  let n318 : ¬ e318 x := fun p318 => c1891 h p175 p318
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c3554 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → e133 x → False :=
  fun p70 p133 =>
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  c3551 h p70 n113 p133

theorem c3555 {x : ℕ → ℤ} (h : OddEvenBad x) : e133 x → False :=
  fun p133 =>
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n155 : ¬ e155 x := fun p155 => c1326 h p133 p155
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n238 : ¬ e238 x := fun p238 => c1353 h p133 p238
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let p75 : e75 x := Classical.byContradiction fun n75 => c3530 h n75 p133
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n153 : ¬ e153 x := fun p153 => c3549 h p153 p133
  let n64 : ¬ e64 x := fun p64 => c3553 h p64 p133
  let n70 : ¬ e70 x := fun p70 => c3554 h p70 p133
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n275 : ¬ e275 x := fun p275 => c2128 h p237 p275
  let n109 : ¬ e109 x := fun p109 => c2541 h p75 p109 p237
  c3499 h p237 n279 n275 n109 n117 n153 n157 p133

theorem c3557 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e227 x) → (¬ e135 x) → (¬ e240 x) → (¬ e159 x) → (¬ e79 x) → e237 x → (¬ e239 x) → (¬ e157 x) → (¬ e76 x) → False :=
  fun p315 n227 n135 n240 n159 n79 p237 n239 n157 n76 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n232 : ¬ e232 x := fun p232 => c2118 h p232 p237
  let n231 : ¬ e231 x := fun p231 => c2114 h p231 p237
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n40 : ¬ e40 x := fun p40 => c246 h p40 p315
  let n43 : ¬ e43 x := fun p43 => c329 h p43 p315
  let n55 : ¬ e55 x := fun p55 => c480 h p55 p315
  let n143 : ¬ e143 x := fun p143 => c1581 h p143 p315
  let n228 : ¬ e228 x := fun p228 => c2109 h p228 p315
  c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240

theorem c3559 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e143 x) → (¬ e267 x) → (¬ e93 x) → (¬ e135 x) → (¬ e119 x) → (¬ e117 x) → (¬ e159 x) → e237 x → (¬ e157 x) → False :=
  fun p307 n143 n267 n93 n135 n119 n117 n159 p237 n157 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n280 : ¬ e280 x := fun p280 => c2132 h p237 p280
  let n279 : ¬ e279 x := fun p279 => c2131 h p237 p279
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  let n101 : ¬ e101 x := fun p101 => c944 h p101 p307
  let n103 : ¬ e103 x := fun p103 => c990 h p103 p307
  let n268 : ¬ e268 x := fun p268 => c2160 h p268 p307
  let n271 : ¬ e271 x := fun p271 => c2164 h p271 p307
  let n272 : ¬ e272 x := fun p272 => c2166 h p272 p307
  c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280

theorem c3561 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e308 x) → (¬ e307 x) → (¬ e309 x) → e115 x → (¬ e135 x) → False :=
  fun p304 n308 n307 n309 p115 n135 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n179 : ¬ e179 x := fun p179 => c1128 h p115 p179
  let n177 : ¬ e177 x := fun p177 => c1127 h p115 p177
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n173 : ¬ e173 x := fun p173 => c1125 h p115 p173
  let n137 : ¬ e137 x := fun p137 => c1117 h p115 p137
  let n123 : ¬ e123 x := fun p123 => c1112 h p115 p123
  let n121 : ¬ e121 x := fun p121 => c1111 h p115 p121
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3562 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e227 x) → e115 x → (¬ e135 x) → (¬ e235 x) → (¬ e236 x) → (¬ e151 x) → (¬ e64 x) → False :=
  fun p303 n227 p115 n135 n235 n236 n151 n64 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n127 : ¬ e127 x := fun p127 => c1114 h p115 p127
  let n125 : ¬ e125 x := fun p125 => c1113 h p115 p125
  let n28 : ¬ e28 x := fun p28 => c126 h p28 p303
  let n31 : ¬ e31 x := fun p31 => c152 h p31 p303
  let n43 : ¬ e43 x := fun p43 => c326 h p43 p303
  let n223 : ¬ e223 x := fun p223 => c2104 h p223 p303
  let n224 : ¬ e224 x := fun p224 => c2105 h p224 p303
  let n228 : ¬ e228 x := fun p228 => c2108 h p228 p303
  let n40 : ¬ e40 x := fun p40 => c243 h p40 p303
  c3038 h n224 n223 n235 n228 n227 n31 n127 n133 n28 n43 n125 n135 n64 n40 n151 n236

theorem c3564 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e309 x) → e115 x → (¬ e135 x) → False :=
  fun p316 n309 p115 n135 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n177 : ¬ e177 x := fun p177 => c1127 h p115 p177
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n173 : ¬ e173 x := fun p173 => c1125 h p115 p173
  let n137 : ¬ e137 x := fun p137 => c1117 h p115 p137
  let n123 : ¬ e123 x := fun p123 => c1112 h p115 p123
  let n121 : ¬ e121 x := fun p121 => c1111 h p115 p121
  let n307 : ¬ e307 x := fun p307 => c2237 h p307 p316
  let n308 : ¬ e308 x := fun p308 => c2244 h p308 p316
  c3352 h p316 n308 n309 n177 n175 n173 n137 n123 n121 n307 n135 n133

theorem c3565 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e307 x) → (¬ e309 x) → (¬ e303 x) → (¬ e315 x) → e115 x → (¬ e135 x) → (¬ e151 x) → False :=
  fun n308 n307 n309 n303 n315 p115 n135 n151 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n316 : ¬ e316 x := fun p316 => c3564 h p316 n309 p115 n135
  let n191 : ¬ e191 x := fun p191 => c1130 h p115 p191
  let n189 : ¬ e189 x := fun p189 => c1129 h p115 p189
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n173 : ¬ e173 x := fun p173 => c1125 h p115 p173
  let n167 : ¬ e167 x := fun p167 => c1124 h p115 p167
  let n165 : ¬ e165 x := fun p165 => c1123 h p115 p165
  let n127 : ¬ e127 x := fun p127 => c1114 h p115 p127
  let n125 : ¬ e125 x := fun p125 => c1113 h p115 p125
  let n304 : ¬ e304 x := fun p304 => c3561 h p304 n308 n307 n309 p115 n135
  c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125

theorem c3567 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → (¬ e267 x) → e115 x → (¬ e111 x) → (¬ e135 x) → (¬ e109 x) → False :=
  fun p308 n267 p115 n111 n135 n109 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n191 : ¬ e191 x := fun p191 => c1130 h p115 p191
  let n189 : ¬ e189 x := fun p189 => c1129 h p115 p189
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n173 : ¬ e173 x := fun p173 => c1125 h p115 p173
  let n167 : ¬ e167 x := fun p167 => c1124 h p115 p167
  let n165 : ¬ e165 x := fun p165 => c1123 h p115 p165
  let n127 : ¬ e127 x := fun p127 => c1114 h p115 p127
  let n125 : ¬ e125 x := fun p125 => c1113 h p115 p125
  let n93 : ¬ e93 x := fun p93 => c798 h p93 p115
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n13 : ¬ e13 x := fun p13 => c2329 h p13 p115 p308
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n268 : ¬ e268 x := fun p268 => c2725 h p268 p296 p308
  c2999 h n13 p296 p308 n109 n111 n127 n125 n267 n268 n133 n135 n93 n95

theorem c3568 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e267 x) → (¬ e93 x) → (¬ e135 x) → (¬ e119 x) → (¬ e117 x) → (¬ e159 x) → e237 x → (¬ e157 x) → False :=
  fun p307 n267 n93 n135 n119 n117 n159 p237 n157 =>
  let n143 : ¬ e143 x := fun p143 => c1579 h p143 p307
  c3559 h p307 n143 n267 n93 n135 n119 n117 n159 p237 n157

theorem c3569 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e137 x) → (¬ e240 x) → (¬ e159 x) → (¬ e79 x) → e237 x → (¬ e239 x) → (¬ e157 x) → (¬ e76 x) → False :=
  fun p309 n137 n240 n159 n79 p237 n239 n157 n76 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n145 : ¬ e145 x := fun p145 => c1605 h p145 p237
  let n61 : ¬ e61 x := fun p61 => c538 h p61 p237
  let n58 : ¬ e58 x := fun p58 => c512 h p58 p237
  let n233 : ¬ e233 x := fun p233 => c2122 h p233 p309
  let n234 : ¬ e234 x := fun p234 => c2124 h p234 p309
  let n229 : ¬ e229 x := fun p229 => c2111 h p229 p309
  let n230 : ¬ e230 x := fun p230 => c2113 h p230 p309
  let n147 : ¬ e147 x := fun p147 => c1627 h p147 p309
  let n49 : ¬ e49 x := fun p49 => c396 h p49 p309
  let p46 : e46 x := Classical.byContradiction fun n46 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  c379 h p46 p309

theorem c3570 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e308 x) → (¬ e315 x) → (¬ e309 x) → e115 x → (¬ e135 x) → (¬ e119 x) → (¬ e117 x) → (¬ e235 x) → (¬ e236 x) → (¬ e151 x) → (¬ e159 x) → (¬ e79 x) → e237 x → (¬ e64 x) → (¬ e157 x) → (¬ e76 x) → False :=
  fun n307 n308 n315 n309 p115 n135 n119 n117 n235 n236 n151 n159 n79 p237 n64 n157 n76 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n173 : ¬ e173 x := fun p173 => c1125 h p115 p173
  let n93 : ¬ e93 x := fun p93 => c798 h p93 p115
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n220 : ¬ e220 x := fun p220 => c2102 h p220 p237
  let n212 : ¬ e212 x := fun p212 => c2098 h p212 p237
  let n211 : ¬ e211 x := fun p211 => c2096 h p211 p237
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let p303 : e303 x := Classical.byContradiction fun n303 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n39 : ¬ e39 x := fun p39 => c207 h p39 p303
  let n40 : ¬ e40 x := fun p40 => c243 h p40 p303
  let n42 : ¬ e42 x := fun p42 => c298 h p42 p303
  let n43 : ¬ e43 x := fun p43 => c326 h p43 p303
  let n94 : ¬ e94 x := fun p94 => c840 h p94 p303
  let n95 : ¬ e95 x := fun p95 => c877 h p95 p303
  let n96 : ¬ e96 x := fun p96 => c901 h p96 p303
  let n101 : ¬ e101 x := fun p101 => c943 h p101 p303
  let n102 : ¬ e102 x := fun p102 => c963 h p102 p303
  let n120 : ¬ e120 x := fun p120 => c1187 h p120 p303
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  let n181 : ¬ e181 x := fun p181 => c1951 h p181 p303
  let n183 : ¬ e183 x := fun p183 => c1988 h p183 p303
  let n199 : ¬ e199 x := fun p199 => c2081 h p199 p303
  let n208 : ¬ e208 x := fun p208 => c2093 h p208 p303
  let n311 : ¬ e311 x := fun p311 => c2222 h p303 p311
  let n312 : ¬ e312 x := fun p312 => c2223 h p303 p312
  let p227 : e227 x := Classical.byContradiction fun n227 => c3562 h p303 n227 p115 n135 n235 n236 n151 n64
  let p197 : e197 x := Classical.byContradiction fun n197 => c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319
  let n207 : ¬ e207 x := fun p207 => c2090 h p207 p227
  let n55 : ¬ e55 x := fun p55 => c477 h p55 p197
  let n75 : ¬ e75 x := fun p75 => c687 h p75 p197
  let n103 : ¬ e103 x := fun p103 => c986 h p103 p197
  let n104 : ¬ e104 x := fun p104 => c1013 h p104 p197
  let p219 : e219 x := Classical.byContradiction fun n219 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c1144 h p118 p219

theorem c3571 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e93 x) → (¬ e135 x) → (¬ e119 x) → (¬ e117 x) → (¬ e159 x) → e237 x → (¬ e157 x) → False :=
  fun p307 n93 n135 n119 n117 n159 p237 n157 =>
  let n267 : ¬ e267 x := fun p267 => c2158 h p267 p307
  c3568 h p307 n267 n93 n135 n119 n117 n159 p237 n157

theorem c3572 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e115 x → (¬ e111 x) → (¬ e135 x) → (¬ e109 x) → False :=
  fun p308 p115 n111 n135 n109 =>
  let n191 : ¬ e191 x := fun p191 => c1130 h p115 p191
  let n189 : ¬ e189 x := fun p189 => c1129 h p115 p189
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n173 : ¬ e173 x := fun p173 => c1125 h p115 p173
  let n167 : ¬ e167 x := fun p167 => c1124 h p115 p167
  let n165 : ¬ e165 x := fun p165 => c1123 h p115 p165
  let n93 : ¬ e93 x := fun p93 => c798 h p93 p115
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n13 : ¬ e13 x := fun p13 => c2329 h p13 p115 p308
  let p267 : e267 x := Classical.byContradiction fun n267 => c3567 h p308 n267 p115 n111 n135 n109
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n10 : ¬ e10 x := fun p10 => c2291 h p10 p267 p308
  let n11 : ¬ e11 x := fun p11 => c2858 h p11 p296 n85 n87 p308
  c2773 h n11 n10 n13

theorem c3573 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e135 x) → (¬ e240 x) → (¬ e159 x) → (¬ e79 x) → e237 x → (¬ e239 x) → (¬ e157 x) → (¬ e76 x) → False :=
  fun p315 n135 n240 n159 n79 p237 n239 n157 n76 =>
  let n227 : ¬ e227 x := fun p227 => c2107 h p227 p315
  c3557 h p315 n227 n135 n240 n159 n79 p237 n239 n157 n76

theorem c3574 {x : ℕ → ℤ} (h : OddEvenBad x) : e115 x → (¬ e111 x) → (¬ e135 x) → (¬ e109 x) → (¬ e119 x) → (¬ e117 x) → (¬ e235 x) → (¬ e236 x) → (¬ e240 x) → (¬ e151 x) → (¬ e159 x) → (¬ e79 x) → e237 x → (¬ e64 x) → (¬ e239 x) → (¬ e157 x) → (¬ e76 x) → False :=
  fun p115 n111 n135 n109 n119 n117 n235 n236 n240 n151 n159 n79 p237 n64 n239 n157 n76 =>
  let n315 : ¬ e315 x := fun p315 => c3573 h p315 n135 n240 n159 n79 p237 n239 n157 n76
  let n93 : ¬ e93 x := fun p93 => c798 h p93 p115
  let n137 : ¬ e137 x := fun p137 => c1117 h p115 p137
  let n308 : ¬ e308 x := fun p308 => c3572 h p308 p115 n111 n135 n109
  let n307 : ¬ e307 x := fun p307 => c3571 h p307 n93 n135 n119 n117 n159 p237 n157
  let n309 : ¬ e309 x := fun p309 => c3569 h p309 n137 n240 n159 n79 p237 n239 n157 n76
  c3570 h n307 n308 n315 n309 p115 n135 n119 n117 n235 n236 n151 n159 n79 p237 n64 n157 n76

theorem c3575 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e307 x) → (¬ e308 x) → e276 x → (¬ e135 x) → False :=
  fun p304 n307 n308 p276 n135 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n309 : ¬ e309 x := fun p309 => c2171 h p276 p309
  let n301 : ¬ e301 x := fun p301 => c2170 h p276 p301
  let n179 : ¬ e179 x := fun p179 => c1927 h p179 p276
  let n177 : ¬ e177 x := fun p177 => c1908 h p177 p276
  let n175 : ¬ e175 x := fun p175 => c1881 h p175 p276
  let n173 : ¬ e173 x := fun p173 => c1861 h p173 p276
  let n137 : ¬ e137 x := fun p137 => c1463 h p137 p276
  let n123 : ¬ e123 x := fun p123 => c1241 h p123 p276
  let n121 : ¬ e121 x := fun p121 => c1209 h p121 p276
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3577 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e207 x) → (¬ e104 x) → (¬ e103 x) → (¬ e75 x) → (¬ e55 x) → (¬ e102 x) → (¬ e96 x) → (¬ e95 x) → (¬ e94 x) → (¬ e43 x) → (¬ e40 x) → (¬ e39 x) → (¬ e208 x) → (¬ e120 x) → (¬ e101 x) → (¬ e42 x) → (¬ e119 x) → (¬ e117 x) → (¬ e79 x) → e237 x → (¬ e76 x) → False :=
  fun n93 n207 n104 n103 n75 n55 n102 n96 n95 n94 n43 n40 n39 n208 n120 n101 n42 n119 n117 n79 p237 n76 =>
  let n220 : ¬ e220 x := fun p220 => c2102 h p220 p237
  let n212 : ¬ e212 x := fun p212 => c2098 h p212 p237
  let n211 : ¬ e211 x := fun p211 => c2096 h p211 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let p219 : e219 x := Classical.byContradiction fun n219 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c1144 h p118 p219

theorem c3578 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e308 x) → e276 x → (¬ e315 x) → (¬ e135 x) → (¬ e119 x) → (¬ e117 x) → (¬ e235 x) → (¬ e236 x) → (¬ e151 x) → (¬ e159 x) → (¬ e79 x) → e237 x → (¬ e64 x) → (¬ e157 x) → (¬ e76 x) → False :=
  fun n307 n308 p276 n315 n135 n119 n117 n235 n236 n151 n159 n79 p237 n64 n157 n76 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n191 : ¬ e191 x := fun p191 => c2041 h p191 p276
  let n189 : ¬ e189 x := fun p189 => c2025 h p189 p276
  let n177 : ¬ e177 x := fun p177 => c1908 h p177 p276
  let n175 : ¬ e175 x := fun p175 => c1881 h p175 p276
  let n173 : ¬ e173 x := fun p173 => c1861 h p173 p276
  let n167 : ¬ e167 x := fun p167 => c1827 h p167 p276
  let n165 : ¬ e165 x := fun p165 => c1806 h p165 p276
  let n137 : ¬ e137 x := fun p137 => c1463 h p137 p276
  let n127 : ¬ e127 x := fun p127 => c1300 h p127 p276
  let n125 : ¬ e125 x := fun p125 => c1267 h p125 p276
  let n123 : ¬ e123 x := fun p123 => c1241 h p123 p276
  let n121 : ¬ e121 x := fun p121 => c1209 h p121 p276
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let n316 : ¬ e316 x := fun p316 => c3420 h p316 n177 n123 n137 n121 n307 n133 n135 n173 n175 n308
  let n304 : ¬ e304 x := fun p304 => c3575 h p304 n307 n308 p276 n135
  let p303 : e303 x := Classical.byContradiction fun n303 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n28 : ¬ e28 x := fun p28 => c126 h p28 p303
  let n31 : ¬ e31 x := fun p31 => c152 h p31 p303
  let n42 : ¬ e42 x := fun p42 => c298 h p42 p303
  let n101 : ¬ e101 x := fun p101 => c943 h p101 p303
  let n120 : ¬ e120 x := fun p120 => c1187 h p120 p303
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  let n181 : ¬ e181 x := fun p181 => c1951 h p181 p303
  let n183 : ¬ e183 x := fun p183 => c1988 h p183 p303
  let n199 : ¬ e199 x := fun p199 => c2081 h p199 p303
  let n208 : ¬ e208 x := fun p208 => c2093 h p208 p303
  let n223 : ¬ e223 x := fun p223 => c2104 h p223 p303
  let n224 : ¬ e224 x := fun p224 => c2105 h p224 p303
  let n228 : ¬ e228 x := fun p228 => c2108 h p228 p303
  let n311 : ¬ e311 x := fun p311 => c2222 h p303 p311
  let n312 : ¬ e312 x := fun p312 => c2223 h p303 p312
  let n39 : ¬ e39 x := fun p39 => c207 h p39 p303
  let n40 : ¬ e40 x := fun p40 => c243 h p40 p303
  let n43 : ¬ e43 x := fun p43 => c326 h p43 p303
  let n94 : ¬ e94 x := fun p94 => c840 h p94 p303
  let n95 : ¬ e95 x := fun p95 => c877 h p95 p303
  let n96 : ¬ e96 x := fun p96 => c901 h p96 p303
  let n102 : ¬ e102 x := fun p102 => c963 h p102 p303
  let p197 : e197 x := Classical.byContradiction fun n197 => c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319
  let p227 : e227 x := Classical.byContradiction fun n227 => c3038 h n224 n223 n235 n228 n227 n31 n127 n133 n28 n43 n125 n135 n64 n40 n151 n236
  let n55 : ¬ e55 x := fun p55 => c477 h p55 p197
  let n75 : ¬ e75 x := fun p75 => c687 h p75 p197
  let n103 : ¬ e103 x := fun p103 => c986 h p103 p197
  let n104 : ¬ e104 x := fun p104 => c1013 h p104 p197
  let n207 : ¬ e207 x := fun p207 => c2090 h p207 p227
  let p93 : e93 x := Classical.byContradiction fun n93 => c3577 h n93 n207 n104 n103 n75 n55 n102 n96 n95 n94 n43 n40 n39 n208 n120 n101 n42 n119 n117 n79 p237 n76
  c820 h p93 p303

theorem c3579 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e135 x) → (¬ e119 x) → (¬ e117 x) → (¬ e159 x) → e237 x → (¬ e157 x) → False :=
  fun p307 n135 n119 n117 n159 p237 n157 =>
  let n93 : ¬ e93 x := fun p93 => c821 h p93 p307
  c3571 h p307 n93 n135 n119 n117 n159 p237 n157

theorem c3580 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → e93 x → e308 x → (¬ e167 x) → (¬ e165 x) → (¬ e137 x) → (¬ e127 x) → (¬ e125 x) → (¬ e115 x) → (¬ e119 x) → (¬ e117 x) → (¬ e159 x) → (¬ e155 x) → e237 x → (¬ e157 x) → (¬ e153 x) → False :=
  fun p197 p93 p308 n167 n165 n137 n127 n125 n115 n119 n117 n159 n155 p237 n157 n153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n263 : ¬ e263 x := fun p263 => c2350 h p13 p263 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  let n107 : ¬ e107 x := fun p107 => c793 h p93 p107
  let n101 : ¬ e101 x := fun p101 => c792 h p93 p101
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n280 : ¬ e280 x := fun p280 => c2132 h p237 p280
  let n279 : ¬ e279 x := fun p279 => c2131 h p237 p279
  let n278 : ¬ e278 x := fun p278 => c2130 h p237 p278
  let n277 : ¬ e277 x := fun p277 => c2129 h p237 p277
  let n145 : ¬ e145 x := fun p145 => c1605 h p145 p237
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let n113 : ¬ e113 x := fun p113 => c1100 h p113 p237
  let n143 : ¬ e143 x := fun p143 => c1577 h p143 p197
  let n181 : ¬ e181 x := fun p181 => c1941 h p181 p197
  let n183 : ¬ e183 x := fun p183 => c1973 h p183 p197
  let n193 : ¬ e193 x := fun p193 => c2055 h p193 p197
  let n195 : ¬ e195 x := fun p195 => c2065 h p195 p197
  let n317 : ¬ e317 x := fun p317 => c2620 h p93 p197 p317
  let p311 : e311 x := Classical.byContradiction fun n311 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n272 : ¬ e272 x := fun p272 => c2167 h p272 p311
  let n274 : ¬ e274 x := fun p274 => c2168 h p274 p311
  let n105 : ¬ e105 x := fun p105 => c2643 h p105 p308 p311
  let n273 : ¬ e273 x := fun p273 => c2726 h p273 p308 p311
  let p264 : e264 x := Classical.byContradiction fun n264 => c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278
  let p270 : e270 x := Classical.byContradiction fun n270 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  c2156 h p264 p270

theorem c3581 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → (¬ e143 x) → (¬ e263 x) → (¬ e103 x) → (¬ e269 x) → (¬ e107 x) → (¬ e101 x) → (¬ e99 x) → (¬ e97 x) → (¬ e147 x) → e308 x → (¬ e137 x) → (¬ e127 x) → (¬ e125 x) → (¬ e115 x) → (¬ e119 x) → (¬ e117 x) → (¬ e159 x) → (¬ e155 x) → e237 x → (¬ e157 x) → (¬ e153 x) → False :=
  fun p311 n143 n263 n103 n269 n107 n101 n99 n97 n147 p308 n137 n127 n125 n115 n119 n117 n159 n155 p237 n157 n153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n280 : ¬ e280 x := fun p280 => c2132 h p237 p280
  let n279 : ¬ e279 x := fun p279 => c2131 h p237 p279
  let n278 : ¬ e278 x := fun p278 => c2130 h p237 p278
  let n277 : ¬ e277 x := fun p277 => c2129 h p237 p277
  let n145 : ¬ e145 x := fun p145 => c1605 h p145 p237
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let n113 : ¬ e113 x := fun p113 => c1100 h p113 p237
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n272 : ¬ e272 x := fun p272 => c2167 h p272 p311
  let n274 : ¬ e274 x := fun p274 => c2168 h p274 p311
  let n105 : ¬ e105 x := fun p105 => c2643 h p105 p308 p311
  let n273 : ¬ e273 x := fun p273 => c2726 h p273 p308 p311
  let p264 : e264 x := Classical.byContradiction fun n264 => c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278
  let p270 : e270 x := Classical.byContradiction fun n270 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  c2156 h p264 p270

theorem c3582 {x : ℕ → ℤ} (h : OddEvenBad x) : e317 x → (¬ e197 x) → (¬ e147 x) → (¬ e314 x) → (¬ e310 x) → (¬ e309 x) → (¬ e179 x) → (¬ e177 x) → (¬ e137 x) → (¬ e159 x) → e237 x → (¬ e157 x) → False :=
  fun p317 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n145 : ¬ e145 x := fun p145 => c1605 h p145 p237
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  let n199 : ¬ e199 x := fun p199 => c2086 h p199 p317
  let n313 : ¬ e313 x := fun p313 => c2252 h p313 p317
  c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310

theorem c3583 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e183 x) → (¬ e181 x) → (¬ e197 x) → (¬ e103 x) → (¬ e83 x) → (¬ e107 x) → (¬ e101 x) → (¬ e81 x) → (¬ e147 x) → (¬ e314 x) → (¬ e310 x) → (¬ e282 x) → (¬ e281 x) → (¬ e163 x) → (¬ e161 x) → (¬ e309 x) → (¬ e179 x) → (¬ e177 x) → (¬ e137 x) → (¬ e159 x) → e237 x → (¬ e157 x) → False :=
  fun p193 n183 n181 n197 n103 n83 n107 n101 n81 n147 n314 n310 n282 n281 n163 n161 n309 n179 n177 n137 n159 p237 n157 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n145 : ¬ e145 x := fun p145 => c1605 h p145 p237
  let n105 : ¬ e105 x := fun p105 => c1023 h p105 p193
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n187 : ¬ e187 x := fun p187 => c2012 h p187 p193
  let n199 : ¬ e199 x := fun p199 => c2056 h p193 p199
  let n292 : ¬ e292 x := fun p292 => c2058 h p193 p292
  let n294 : ¬ e294 x := fun p294 => c2059 h p193 p294
  let p313 : e313 x := Classical.byContradiction fun n313 => c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310
  let n291 : ¬ e291 x := fun p291 => c2196 h p291 p313
  let n293 : ¬ e293 x := fun p293 => c2201 h p293 p313
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c3584 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → (¬ e181 x) → (¬ e311 x) → (¬ e143 x) → (¬ e197 x) → e13 x → (¬ e107 x) → (¬ e101 x) → (¬ e81 x) → e308 x → (¬ e309 x) → (¬ e179 x) → (¬ e177 x) → (¬ e167 x) → (¬ e165 x) → (¬ e137 x) → (¬ e127 x) → (¬ e125 x) → (¬ e121 x) → (¬ e159 x) → (¬ e155 x) → e237 x → (¬ e157 x) → (¬ e153 x) → False :=
  fun n183 n181 n311 n143 n197 p13 n107 n101 n81 p308 n309 n179 n177 n167 n165 n137 n127 n125 n121 n159 n155 p237 n157 n153 =>
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n317 : ¬ e317 x := fun p317 => c3582 h p317 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let n193 : ¬ e193 x := fun p193 => c3583 h p193 n183 n181 n197 n103 n83 n107 n101 n81 n147 n314 n310 n282 n281 n163 n161 n309 n179 n177 n137 n159 p237 n157
  let p195 : e195 x := Classical.byContradiction fun n195 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  c3149 h p195 n187 n141 n183 n147 p13 p308 n121

theorem c3585 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e197 x) → (¬ e147 x) → (¬ e314 x) → (¬ e310 x) → (¬ e309 x) → (¬ e179 x) → (¬ e177 x) → (¬ e137 x) → (¬ e159 x) → e237 x → (¬ e157 x) → False :=
  fun p183 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n145 : ¬ e145 x := fun p145 => c1605 h p145 p237
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310

theorem c3586 {x : ℕ → ℤ} (h : OddEvenBad x) : e181 x → (¬ e197 x) → (¬ e147 x) → (¬ e314 x) → (¬ e310 x) → (¬ e309 x) → (¬ e179 x) → (¬ e177 x) → (¬ e137 x) → (¬ e159 x) → e237 x → (¬ e157 x) → False :=
  fun p181 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n145 : ¬ e145 x := fun p145 => c1605 h p145 p237
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n199 : ¬ e199 x := fun p199 => c1942 h p181 p199
  let n313 : ¬ e313 x := fun p313 => c1953 h p181 p313
  c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310

theorem c3587 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e197 x) → e13 x → (¬ e269 x) → (¬ e107 x) → (¬ e101 x) → (¬ e99 x) → (¬ e97 x) → (¬ e81 x) → e308 x → (¬ e309 x) → (¬ e179 x) → (¬ e177 x) → (¬ e167 x) → (¬ e165 x) → (¬ e137 x) → (¬ e127 x) → (¬ e125 x) → (¬ e121 x) → (¬ e115 x) → (¬ e119 x) → (¬ e117 x) → (¬ e159 x) → (¬ e155 x) → e237 x → (¬ e157 x) → (¬ e153 x) → False :=
  fun n143 n197 p13 n269 n107 n101 n99 n97 n81 p308 n309 n179 n177 n167 n165 n137 n127 n125 n121 n115 n119 n117 n159 n155 p237 n157 n153 =>
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n181 : ¬ e181 x := fun p181 => c3586 h p181 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157
  let n183 : ¬ e183 x := fun p183 => c3585 h p183 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157
  let n263 : ¬ e263 x := fun p263 => c2350 h p13 p263 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n311 : ¬ e311 x := fun p311 => c3581 h p311 n143 n263 n103 n269 n107 n101 n99 n97 n147 p308 n137 n127 n125 n115 n119 n117 n159 n155 p237 n157 n153
  c3584 h n183 n181 n311 n143 n197 p13 n107 n101 n81 p308 n309 n179 n177 n167 n165 n137 n127 n125 n121 n159 n155 p237 n157 n153

theorem c3588 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e109 x) → (¬ e119 x) → (¬ e117 x) → (¬ e235 x) → (¬ e236 x) → (¬ e240 x) → (¬ e151 x) → (¬ e159 x) → (¬ e155 x) → (¬ e79 x) → e237 x → (¬ e64 x) → (¬ e239 x) → (¬ e157 x) → (¬ e76 x) → (¬ e153 x) → False :=
  fun n111 n109 n119 n117 n235 n236 n240 n151 n159 n155 n79 p237 n64 n239 n157 n76 n153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n277 : ¬ e277 x := fun p277 => c2129 h p237 p277
  let n113 : ¬ e113 x := fun p113 => c1100 h p113 p237
  let n279 : ¬ e279 x := fun p279 => c2131 h p237 p279
  let n275 : ¬ e275 x := fun p275 => c2128 h p237 p275
  let n135 : ¬ e135 x := fun p135 => c3050 h n279 n277 n275 p135 n157 n113 n109 n153 n117
  let n307 : ¬ e307 x := fun p307 => c3579 h p307 n135 n119 n117 n159 p237 n157
  let n315 : ¬ e315 x := fun p315 => c3573 h p315 n135 n240 n159 n79 p237 n239 n157 n76
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n280 : ¬ e280 x := fun p280 => c2132 h p237 p280
  let n278 : ¬ e278 x := fun p278 => c2130 h p237 p278
  let n145 : ¬ e145 x := fun p145 => c1605 h p145 p237
  let n115 : ¬ e115 x := fun p115 => c3574 h p115 n111 n135 n109 n119 n117 n235 n236 n240 n151 n159 n79 p237 n64 n239 n157 n76
  let p276 : e276 x := Classical.byContradiction fun n276 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n121 : ¬ e121 x := fun p121 => c1209 h p121 p276
  let n125 : ¬ e125 x := fun p125 => c1267 h p125 p276
  let n127 : ¬ e127 x := fun p127 => c1300 h p127 p276
  let n137 : ¬ e137 x := fun p137 => c1463 h p137 p276
  let n165 : ¬ e165 x := fun p165 => c1806 h p165 p276
  let n167 : ¬ e167 x := fun p167 => c1827 h p167 p276
  let n173 : ¬ e173 x := fun p173 => c1861 h p173 p276
  let n175 : ¬ e175 x := fun p175 => c1881 h p175 p276
  let n177 : ¬ e177 x := fun p177 => c1908 h p177 p276
  let n179 : ¬ e179 x := fun p179 => c1927 h p179 p276
  let n189 : ¬ e189 x := fun p189 => c2025 h p189 p276
  let n191 : ¬ e191 x := fun p191 => c2041 h p191 p276
  let n296 : ¬ e296 x := fun p296 => c2169 h p276 p296
  let n309 : ¬ e309 x := fun p309 => c2171 h p276 p309
  let p308 : e308 x := Classical.byContradiction fun n308 => c3578 h n307 n308 p276 n315 n135 n119 n117 n235 n236 n151 n159 n79 p237 n64 n157 n76
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let p93 : e93 x := Classical.byContradiction fun n93 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n101 : ¬ e101 x := fun p101 => c792 h p93 p101
  let n107 : ¬ e107 x := fun p107 => c793 h p93 p107
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n197 : ¬ e197 x := fun p197 => c3580 h p197 p93 p308 n167 n165 n137 n127 n125 n115 n119 n117 n159 n155 p237 n157 n153
  let p143 : e143 x := Classical.byContradiction fun n143 => c3587 h n143 n197 p13 n269 n107 n101 n99 n97 n81 p308 n309 n179 n177 n167 n165 n137 n127 n125 n121 n115 n119 n117 n159 n155 p237 n157 n153
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let n187 : ¬ e187 x := fun p187 => c2680 h p143 p187 p308
  let n199 : ¬ e199 x := fun p199 => c2683 h p143 p199 p308
  c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310

theorem c3589 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e309 x) → (¬ e308 x) → (¬ e179 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e163 x) → (¬ e161 x) → (¬ e137 x) → (¬ e123 x) → (¬ e121 x) → (¬ e307 x) → (¬ e135 x) → False :=
  fun p304 n309 n308 n179 n177 n175 n173 n163 n161 n137 n123 n121 n307 n135 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3590 {x : ℕ → ℤ} (h : OddEvenBad x) : e282 x → (¬ e269 x) → (¬ e267 x) → (¬ e265 x) → (¬ e263 x) → (¬ e261 x) → (¬ e137 x) → (¬ e131 x) → (¬ e129 x) → (¬ e127 x) → (¬ e125 x) → (¬ e123 x) → (¬ e121 x) → (¬ e99 x) → (¬ e97 x) → (¬ e95 x) → (¬ e93 x) → (¬ e91 x) → (¬ e89 x) → (¬ e87 x) → (¬ e85 x) → (¬ e83 x) → (¬ e81 x) → (¬ e135 x) → False :=
  fun p282 n269 n267 n265 n263 n261 n137 n131 n129 n127 n125 n123 n121 n99 n97 n95 n93 n91 n89 n87 n85 n83 n81 n135 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n262 : ¬ e262 x := fun p262 => c2154 h p262 p282
  let n266 : ¬ e266 x := fun p266 => c2157 h p266 p282
  let p264 : e264 x := Classical.byContradiction fun n264 => c57 h n81 n121 n261 n83 n123 n262 n85 n125 n263 n87 n127 n264 n89 n129 n265 n91 n131 n266
  let n268 : ¬ e268 x := fun p268 => c2155 h p264 p268
  let n270 : ¬ e270 x := fun p270 => c2156 h p264 p270
  c58 h n81 n121 n261 n83 n123 n262 n93 n133 n267 n95 n135 n268 n97 n137 n269 n99 n139 n270

theorem c3591 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e308 x) → (¬ e175 x) → (¬ e173 x) → (¬ e127 x) → (¬ e125 x) → (¬ e95 x) → (¬ e93 x) → (¬ e135 x) → (¬ e119 x) → (¬ e117 x) → (¬ e235 x) → (¬ e236 x) → (¬ e151 x) → (¬ e159 x) → (¬ e79 x) → e237 x → (¬ e64 x) → (¬ e157 x) → (¬ e76 x) → False :=
  fun p303 n308 n175 n173 n127 n125 n95 n93 n135 n119 n117 n235 n236 n151 n159 n79 p237 n64 n157 n76 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n307 : ¬ e307 x := fun p307 => c3579 h p307 n135 n119 n117 n159 p237 n157
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let n28 : ¬ e28 x := fun p28 => c126 h p28 p303
  let n31 : ¬ e31 x := fun p31 => c152 h p31 p303
  let n39 : ¬ e39 x := fun p39 => c207 h p39 p303
  let n40 : ¬ e40 x := fun p40 => c243 h p40 p303
  let n42 : ¬ e42 x := fun p42 => c298 h p42 p303
  let n43 : ¬ e43 x := fun p43 => c326 h p43 p303
  let n94 : ¬ e94 x := fun p94 => c840 h p94 p303
  let n96 : ¬ e96 x := fun p96 => c901 h p96 p303
  let n101 : ¬ e101 x := fun p101 => c943 h p101 p303
  let n102 : ¬ e102 x := fun p102 => c963 h p102 p303
  let n120 : ¬ e120 x := fun p120 => c1187 h p120 p303
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  let n181 : ¬ e181 x := fun p181 => c1951 h p181 p303
  let n183 : ¬ e183 x := fun p183 => c1988 h p183 p303
  let n199 : ¬ e199 x := fun p199 => c2081 h p199 p303
  let n208 : ¬ e208 x := fun p208 => c2093 h p208 p303
  let n223 : ¬ e223 x := fun p223 => c2104 h p223 p303
  let n224 : ¬ e224 x := fun p224 => c2105 h p224 p303
  let n228 : ¬ e228 x := fun p228 => c2108 h p228 p303
  let n311 : ¬ e311 x := fun p311 => c2222 h p303 p311
  let n312 : ¬ e312 x := fun p312 => c2223 h p303 p312
  let p227 : e227 x := Classical.byContradiction fun n227 => c3038 h n224 n223 n235 n228 n227 n31 n127 n133 n28 n43 n125 n135 n64 n40 n151 n236
  let p197 : e197 x := Classical.byContradiction fun n197 => c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319
  let n207 : ¬ e207 x := fun p207 => c2090 h p207 p227
  let n55 : ¬ e55 x := fun p55 => c477 h p55 p197
  let n75 : ¬ e75 x := fun p75 => c687 h p75 p197
  let n103 : ¬ e103 x := fun p103 => c986 h p103 p197
  let n104 : ¬ e104 x := fun p104 => c1013 h p104 p197
  c3577 h n93 n207 n104 n103 n75 n55 n102 n96 n95 n94 n43 n40 n39 n208 n120 n101 n42 n119 n117 n79 p237 n76

theorem c3592 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → (¬ e119 x) → (¬ e117 x) → (¬ e235 x) → (¬ e236 x) → (¬ e240 x) → (¬ e151 x) → (¬ e159 x) → (¬ e155 x) → (¬ e79 x) → e237 x → (¬ e64 x) → (¬ e239 x) → (¬ e157 x) → (¬ e76 x) → (¬ e153 x) → False :=
  fun n109 n119 n117 n235 n236 n240 n151 n159 n155 n79 p237 n64 n239 n157 n76 n153 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n279 : ¬ e279 x := fun p279 => c2131 h p237 p279
  let n277 : ¬ e277 x := fun p277 => c2129 h p237 p277
  let n275 : ¬ e275 x := fun p275 => c2128 h p237 p275
  let n113 : ¬ e113 x := fun p113 => c1100 h p113 p237
  let n135 : ¬ e135 x := fun p135 => c3050 h n279 n277 n275 p135 n157 n113 n109 n153 n117
  let n315 : ¬ e315 x := fun p315 => c3573 h p315 n135 n240 n159 n79 p237 n239 n157 n76
  let n307 : ¬ e307 x := fun p307 => c3579 h p307 n135 n119 n117 n159 p237 n157
  let p111 : e111 x := Classical.byContradiction fun n111 => c3588 h n111 n109 n119 n117 n235 n236 n240 n151 n159 n155 n79 p237 n64 n239 n157 n76 n153
  let n81 : ¬ e81 x := fun p81 => c761 h p81 p111
  let n83 : ¬ e83 x := fun p83 => c765 h p83 p111
  let n85 : ¬ e85 x := fun p85 => c770 h p85 p111
  let n87 : ¬ e87 x := fun p87 => c776 h p87 p111
  let n89 : ¬ e89 x := fun p89 => c782 h p89 p111
  let n91 : ¬ e91 x := fun p91 => c783 h p91 p111
  let n93 : ¬ e93 x := fun p93 => c796 h p93 p111
  let n95 : ¬ e95 x := fun p95 => c851 h p95 p111
  let n97 : ¬ e97 x := fun p97 => c906 h p97 p111
  let n99 : ¬ e99 x := fun p99 => c911 h p99 p111
  let n121 : ¬ e121 x := fun p121 => c1046 h p111 p121
  let n123 : ¬ e123 x := fun p123 => c1047 h p111 p123
  let n125 : ¬ e125 x := fun p125 => c1048 h p111 p125
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n129 : ¬ e129 x := fun p129 => c1050 h p111 p129
  let n131 : ¬ e131 x := fun p131 => c1051 h p111 p131
  let n137 : ¬ e137 x := fun p137 => c1054 h p111 p137
  let n161 : ¬ e161 x := fun p161 => c1058 h p111 p161
  let n163 : ¬ e163 x := fun p163 => c1059 h p111 p163
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n173 : ¬ e173 x := fun p173 => c1063 h p111 p173
  let n175 : ¬ e175 x := fun p175 => c1064 h p111 p175
  let n177 : ¬ e177 x := fun p177 => c1065 h p111 p177
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n261 : ¬ e261 x := fun p261 => c1068 h p111 p261
  let n263 : ¬ e263 x := fun p263 => c1069 h p111 p263
  let n265 : ¬ e265 x := fun p265 => c1070 h p111 p265
  let n267 : ¬ e267 x := fun p267 => c1071 h p111 p267
  let n269 : ¬ e269 x := fun p269 => c1072 h p111 p269
  let n281 : ¬ e281 x := fun p281 => c1073 h p111 p281
  let n287 : ¬ e287 x := fun p287 => c1074 h p111 p287
  let n289 : ¬ e289 x := fun p289 => c1075 h p111 p289
  let n308 : ¬ e308 x := fun p308 => c3403 h p111 n93 p308 n99
  let n309 : ¬ e309 x := fun p309 => c3569 h p309 n137 n240 n159 n79 p237 n239 n157 n76
  let n316 : ¬ e316 x := fun p316 => c3420 h p316 n177 n123 n137 n121 n307 n133 n135 n173 n175 n308
  let n304 : ¬ e304 x := fun p304 => c3589 h p304 n309 n308 n179 n177 n175 n173 n163 n161 n137 n123 n121 n307 n135
  let n282 : ¬ e282 x := fun p282 => c3590 h p282 n269 n267 n265 n263 n261 n137 n131 n129 n127 n125 n123 n121 n99 n97 n95 n93 n91 n89 n87 n85 n83 n81 n135
  let n303 : ¬ e303 x := fun p303 => c3591 h p303 n308 n175 n173 n127 n125 n95 n93 n135 n119 n117 n235 n236 n151 n159 n79 p237 n64 n157 n76
  let p189 : e189 x := Classical.byContradiction fun n189 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n288 : ¬ e288 x := fun p288 => c2026 h p189 p288
  let n290 : ¬ e290 x := fun p290 => c2027 h p189 p290
  c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290

theorem c3594 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e79 x) → (¬ e76 x) → e237 x → (¬ e119 x) → e109 x → (¬ e93 x) → (¬ e117 x) → False :=
  fun p303 n79 n76 p237 n119 p109 n93 n117 =>
  let n75 : ¬ e75 x := fun p75 => c2541 h p75 p109 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n56 : ¬ e56 x := fun p56 => c490 h p56 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n53 : ¬ e53 x := fun p53 => c440 h p53 p237
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n80 : ¬ e80 x := fun p80 => c745 h p80 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n44 : ¬ e44 x := fun p44 => c339 h p44 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n41 : ¬ e41 x := fun p41 => c267 h p41 p303
  let n94 : ¬ e94 x := fun p94 => c840 h p94 p303
  let n102 : ¬ e102 x := fun p102 => c963 h p102 p303
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c704 h p77 p118

theorem c3597 {x : ℕ → ℤ} (h : OddEvenBad x) : e76 x → e237 x → (¬ e119 x) → e109 x → (¬ e99 x) → (¬ e117 x) → False :=
  fun p76 p237 n119 p109 n99 n117 =>
  let n75 : ¬ e75 x := fun p75 => c2541 h p75 p109 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n107 : ¬ e107 x := fun p107 => c1028 h p107 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n48 : ¬ e48 x := fun p48 => c382 h p48 p109
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n60 : ¬ e60 x := fun p60 => c520 h p60 p76
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let p94 : e94 x := Classical.byContradiction fun n94 => c3108 h p109 n96 n119 p76 n104 n94
  let n106 : ¬ e106 x := fun p106 => c2573 h p76 p106 p109
  let n98 : ¬ e98 x := fun p98 => c824 h p94 p98
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3599 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → (¬ e125 x) → (¬ e127 x) → (¬ e303 x) → e109 x → (¬ e135 x) → False :=
  fun p159 n125 n127 n303 p109 n135 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n121 : ¬ e121 x := fun p121 => c1200 h p121 p159
  let n123 : ¬ e123 x := fun p123 => c1223 h p123 p159
  let n137 : ¬ e137 x := fun p137 => c1450 h p137 p159
  let n151 : ¬ e151 x := fun p151 => c1646 h p151 p159
  let n165 : ¬ e165 x := fun p165 => c1761 h p159 p165
  let n167 : ¬ e167 x := fun p167 => c1762 h p159 p167
  let n173 : ¬ e173 x := fun p173 => c1763 h p159 p173
  let n175 : ¬ e175 x := fun p175 => c1764 h p159 p175
  let n177 : ¬ e177 x := fun p177 => c1765 h p159 p177
  let n179 : ¬ e179 x := fun p179 => c1766 h p159 p179
  let n191 : ¬ e191 x := fun p191 => c1769 h p159 p191
  let n307 : ¬ e307 x := fun p307 => c1771 h p159 p307
  let n309 : ¬ e309 x := fun p309 => c1772 h p159 p309
  let n315 : ¬ e315 x := fun p315 => c1773 h p159 p315
  let n316 : ¬ e316 x := fun p316 => c3420 h p316 n177 n123 n137 n121 n307 n133 n135 n173 n175 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  c3589 h p304 n309 n308 n179 n177 n175 n173 n163 n161 n137 n123 n121 n307 n135

theorem c3600 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → (¬ e208 x) → (¬ e79 x) → e237 x → (¬ e119 x) → e109 x → (¬ e93 x) → (¬ e117 x) → False :=
  fun p94 n208 n79 p237 n119 p109 n93 n117 =>
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n76 : ¬ e76 x := fun p76 => c3597 h p76 p237 n119 p109 n99 n117
  let n75 : ¬ e75 x := fun p75 => c2541 h p75 p109 p237
  let n220 : ¬ e220 x := fun p220 => c2102 h p220 p237
  let n212 : ¬ e212 x := fun p212 => c2098 h p212 p237
  let n211 : ¬ e211 x := fun p211 => c2096 h p211 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n56 : ¬ e56 x := fun p56 => c490 h p56 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n53 : ¬ e53 x := fun p53 => c440 h p53 p237
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n80 : ¬ e80 x := fun p80 => c745 h p80 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n44 : ¬ e44 x := fun p44 => c339 h p44 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n41 : ¬ e41 x := fun p41 => c258 h p41 p94
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p219 : e219 x := Classical.byContradiction fun n219 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  c706 h p77 p219

theorem c3601 {x : ℕ → ℤ} (h : OddEvenBad x) : e77 x → (¬ e208 x) → (¬ e79 x) → e237 x → (¬ e119 x) → e109 x → (¬ e93 x) → (¬ e117 x) → False :=
  fun p77 n208 n79 p237 n119 p109 n93 n117 =>
  let n94 : ¬ e94 x := fun p94 => c3600 h p94 n208 n79 p237 n119 p109 n93 n117
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n76 : ¬ e76 x := fun p76 => c3597 h p76 p237 n119 p109 n99 n117
  let n75 : ¬ e75 x := fun p75 => c2541 h p75 p109 p237
  let n220 : ¬ e220 x := fun p220 => c2102 h p220 p237
  let n212 : ¬ e212 x := fun p212 => c2098 h p212 p237
  let n211 : ¬ e211 x := fun p211 => c2096 h p211 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let p207 : e207 x := Classical.byContradiction fun n207 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  c954 h p102 p207

theorem c3602 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e79 x) → e237 x → (¬ e119 x) → e109 x → (¬ e93 x) → (¬ e117 x) → False :=
  fun p123 n79 p237 n119 p109 n93 n117 =>
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n76 : ¬ e76 x := fun p76 => c3597 h p76 p237 n119 p109 n99 n117
  let n75 : ¬ e75 x := fun p75 => c2541 h p75 p109 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n71 : ¬ e71 x := fun p71 => c641 h p71 p237
  let n56 : ¬ e56 x := fun p56 => c490 h p56 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n53 : ¬ e53 x := fun p53 => c440 h p53 p237
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n80 : ¬ e80 x := fun p80 => c745 h p80 p109
  let n72 : ¬ e72 x := fun p72 => c643 h p72 p109
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n69 : ¬ e69 x := fun p69 => c611 h p69 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n63 : ¬ e63 x := fun p63 => c545 h p63 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n44 : ¬ e44 x := fun p44 => c339 h p44 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n66 : ¬ e66 x := fun p66 => c567 h p66 p123
  let n73 : ¬ e73 x := fun p73 => c657 h p73 p123
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  let n77 : ¬ e77 x := fun p77 => c3601 h p77 n208 n79 p237 n119 p109 n93 n117
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let n68 : ¬ e68 x := fun p68 => c254 h p41 p68
  let n74 : ¬ e74 x := fun p74 => c256 h p41 p74
  c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79

theorem c3603 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → (¬ e79 x) → (¬ e76 x) → (¬ e75 x) → (¬ e78 x) → (¬ e71 x) → (¬ e56 x) → (¬ e54 x) → (¬ e53 x) → (¬ e52 x) → e109 x → False :=
  fun n77 n79 n76 n75 n78 n71 n56 n54 n53 n52 p109 =>
  let n80 : ¬ e80 x := fun p80 => c745 h p80 p109
  let n72 : ¬ e72 x := fun p72 => c643 h p72 p109
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n69 : ¬ e69 x := fun p69 => c611 h p69 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n63 : ¬ e63 x := fun p63 => c545 h p63 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n44 : ¬ e44 x := fun p44 => c339 h p44 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n68 : ¬ e68 x := fun p68 => c254 h p41 p68
  let n73 : ¬ e73 x := fun p73 => c255 h p41 p73
  let n74 : ¬ e74 x := fun p74 => c256 h p41 p74
  c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79

theorem c3604 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e309 x) → (¬ e307 x) → e208 x → (¬ e123 x) → (¬ e308 x) → False :=
  fun p304 n309 n307 p208 n123 n308 =>
  let n177 : ¬ e177 x := fun p177 => c1900 h p177 p208
  let n175 : ¬ e175 x := fun p175 => c1872 h p175 p208
  let n173 : ¬ e173 x := fun p173 => c1848 h p173 p208
  let n137 : ¬ e137 x := fun p137 => c1452 h p137 p208
  let n135 : ¬ e135 x := fun p135 => c1401 h p135 p208
  let n121 : ¬ e121 x := fun p121 => c1202 h p121 p208
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n179 : ¬ e179 x := fun p179 => c2721 h p179 p208 p304
  c3589 h p304 n309 n308 n179 n177 n175 n173 n163 n161 n137 n123 n121 n307 n135

theorem c3605 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e79 x) → e237 x → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p153 n79 p237 n119 p109 n117 =>
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n53 : ¬ e53 x := fun p53 => c440 h p53 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n56 : ¬ e56 x := fun p56 => c490 h p56 p237
  let n71 : ¬ e71 x := fun p71 => c641 h p71 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n75 : ¬ e75 x := fun p75 => c2541 h p75 p109 p237
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n76 : ¬ e76 x := fun p76 => c3597 h p76 p237 n119 p109 n99 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c3603 h n77 n79 n76 n75 n78 n71 n56 n54 n53 n52 p109
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let p208 : e208 x := Classical.byContradiction fun n208 => c3601 h p77 n208 n79 p237 n119 p109 n93 n117
  let n94 : ¬ e94 x := fun p94 => c833 h p94 p208
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n106 : ¬ e106 x := fun p106 => c949 h p102 p106
  let n98 : ¬ e98 x := fun p98 => c909 h p98 p102
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n107 : ¬ e107 x := fun p107 => c1028 h p107 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n48 : ¬ e48 x := fun p48 => c382 h p48 p109
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3606 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e157 x) → (¬ e66 x) → (¬ e153 x) → (¬ e304 x) → (¬ e316 x) → (¬ e315 x) → (¬ e307 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e135 x) → (¬ e127 x) → (¬ e125 x) → (¬ e158 x) → (¬ e303 x) → e237 x → e109 x → False :=
  fun n151 n157 n66 n153 n304 n316 n315 n307 n175 n173 n167 n165 n135 n127 n125 n158 n303 p237 p109 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n159 : ¬ e159 x := fun p159 => c3599 h p159 n125 n127 n303 p109 n135
  let n75 : ¬ e75 x := fun p75 => c2541 h p75 p109 p237
  let n156 : ¬ e156 x := fun p156 => c1748 h p156 p237
  let n154 : ¬ e154 x := fun p154 => c1721 h p154 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n150 : ¬ e150 x := fun p150 => c1044 h p109 p150
  let n72 : ¬ e72 x := fun p72 => c643 h p72 p109
  let n69 : ¬ e69 x := fun p69 => c611 h p69 p109
  let n63 : ¬ e63 x := fun p63 => c545 h p63 p109
  let p191 : e191 x := Classical.byContradiction fun n191 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n152 : ¬ e152 x := fun p152 => c1692 h p152 p191
  let n155 : ¬ e155 x := fun p155 => c1736 h p155 p191
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c3607 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e302 x) → e151 x → (¬ e304 x) → (¬ e309 x) → (¬ e307 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e137 x) → (¬ e135 x) → (¬ e127 x) → (¬ e125 x) → (¬ e121 x) → (¬ e123 x) → (¬ e303 x) → (¬ e308 x) → False :=
  fun n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n301 : ¬ e301 x := fun p301 => c1682 h p151 p301
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n163 : ¬ e163 x := fun p163 => c1650 h p151 p163
  let n161 : ¬ e161 x := fun p161 => c1648 h p151 p161
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let p310 : e310 x := Classical.byContradiction fun n310 => c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310
  let p306 : e306 x := Classical.byContradiction fun n306 => c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306
  c2234 h p306 p310

theorem c3608 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → (¬ e193 x) → (¬ e317 x) → (¬ e147 x) → (¬ e318 x) → (¬ e314 x) → (¬ e306 x) → e151 x → (¬ e153 x) → (¬ e145 x) → False :=
  fun p311 n193 n317 n147 n318 n314 n306 p151 n153 n145 =>
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n187 : ¬ e187 x := fun p187 => c2017 h p187 p311
  let n195 : ¬ e195 x := fun p195 => c2071 h p195 p311
  let n313 : ¬ e313 x := fun p313 => c2251 h p311 p313
  let n185 : ¬ e185 x := fun p185 => c2695 h p151 p185 p311
  c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318

theorem c3609 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e311 x) → (¬ e193 x) → (¬ e317 x) → (¬ e181 x) → (¬ e183 x) → (¬ e197 x) → (¬ e318 x) → (¬ e312 x) → (¬ e155 x) → (¬ e157 x) → (¬ e153 x) → (¬ e304 x) → (¬ e307 x) → (¬ e159 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e135 x) → (¬ e127 x) → (¬ e125 x) → (¬ e303 x) → e237 x → (¬ e308 x) → False :=
  fun n143 n311 n193 n317 n181 n183 n197 n318 n312 n155 n157 n153 n304 n307 n159 n175 n173 n167 n165 n135 n127 n125 n303 p237 n308 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let p195 : e195 x := Classical.byContradiction fun n195 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let p199 : e199 x := Classical.byContradiction fun n199 => c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319
  c2066 h p195 p199

theorem c3610 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e193 x) → (¬ e147 x) → (¬ e197 x) → e302 x → e151 x → (¬ e157 x) → (¬ e153 x) → (¬ e304 x) → (¬ e309 x) → (¬ e307 x) → (¬ e159 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e137 x) → (¬ e135 x) → (¬ e127 x) → (¬ e125 x) → (¬ e303 x) → e237 x → (¬ e308 x) → False :=
  fun n193 n147 n197 p302 p151 n157 n153 n304 n309 n307 n159 n177 n175 n173 n167 n165 n137 n135 n127 n125 n303 p237 n308 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n317 : ¬ e317 x := fun p317 => c3582 h p317 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157
  let n181 : ¬ e181 x := fun p181 => c3586 h p181 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157
  let n183 : ¬ e183 x := fun p183 => c3585 h p183 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n145 : ¬ e145 x := fun p145 => c1605 h p145 p237
  let n311 : ¬ e311 x := fun p311 => c3608 h p311 n193 n317 n147 n318 n314 n306 p151 n153 n145
  let p143 : e143 x := Classical.byContradiction fun n143 => c3609 h n143 n311 n193 n317 n181 n183 n197 n318 n312 n155 n157 n153 n304 n307 n159 n175 n173 n167 n165 n135 n127 n125 n303 p237 n308
  let n187 : ¬ e187 x := fun p187 => c2679 h p143 p187 p302
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let p199 : e199 x := Classical.byContradiction fun n199 => c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310
  let p195 : e195 x := Classical.byContradiction fun n195 => c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318
  c2066 h p195 p199

theorem c3611 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e147 x) → (¬ e197 x) → e302 x → e151 x → (¬ e157 x) → (¬ e153 x) → (¬ e304 x) → (¬ e309 x) → (¬ e307 x) → (¬ e159 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e137 x) → (¬ e135 x) → (¬ e127 x) → (¬ e125 x) → (¬ e303 x) → e237 x → (¬ e308 x) → False :=
  fun n147 n197 p302 p151 n157 n153 n304 n309 n307 n159 n177 n175 n173 n167 n165 n137 n135 n127 n125 n303 p237 n308 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let n145 : ¬ e145 x := fun p145 => c1605 h p145 p237
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let n183 : ¬ e183 x := fun p183 => c3585 h p183 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157
  let n181 : ¬ e181 x := fun p181 => c3586 h p181 n197 n147 n314 n310 n309 n179 n177 n137 n159 p237 n157
  let p193 : e193 x := Classical.byContradiction fun n193 => c3610 h n193 n147 n197 p302 p151 n157 n153 n304 n309 n307 n159 n177 n175 n173 n167 n165 n137 n135 n127 n125 n303 p237 n308
  let n143 : ¬ e143 x := fun p143 => c1576 h p143 p193
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n187 : ¬ e187 x := fun p187 => c2012 h p187 p193
  let n199 : ¬ e199 x := fun p199 => c2056 h p193 p199
  let p311 : e311 x := Classical.byContradiction fun n311 => c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319
  let p313 : e313 x := Classical.byContradiction fun n313 => c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310
  c2251 h p311 p313

theorem c3612 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e197 x) → e302 x → e151 x → (¬ e157 x) → (¬ e153 x) → (¬ e304 x) → (¬ e309 x) → (¬ e307 x) → (¬ e159 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e137 x) → (¬ e135 x) → (¬ e127 x) → (¬ e125 x) → (¬ e303 x) → e237 x → (¬ e308 x) → False :=
  fun n197 p302 p151 n157 n153 n304 n309 n307 n159 n177 n175 n173 n167 n165 n137 n135 n127 n125 n303 p237 n308 =>
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let p147 : e147 x := Classical.byContradiction fun n147 => c3611 h n147 n197 p302 p151 n157 n153 n304 n309 n307 n159 n177 n175 n173 n167 n165 n137 n135 n127 n125 n303 p237 n308
  let n143 : ¬ e143 x := fun p143 => c1562 h p143 p147
  let n181 : ¬ e181 x := fun p181 => c1623 h p147 p181
  let n183 : ¬ e183 x := fun p183 => c1624 h p147 p183
  let n193 : ¬ e193 x := fun p193 => c1625 h p147 p193
  let n311 : ¬ e311 x := fun p311 => c1628 h p147 p311
  let n317 : ¬ e317 x := fun p317 => c1629 h p147 p317
  c3609 h n143 n311 n193 n317 n181 n183 n197 n318 n312 n155 n157 n153 n304 n307 n159 n175 n173 n167 n165 n135 n127 n125 n303 p237 n308

theorem c3613 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → (¬ e79 x) → e237 x → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p197 n79 p237 n119 p109 n117 =>
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n53 : ¬ e53 x := fun p53 => c440 h p53 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n56 : ¬ e56 x := fun p56 => c490 h p56 p237
  let n71 : ¬ e71 x := fun p71 => c641 h p71 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n75 : ¬ e75 x := fun p75 => c2541 h p75 p109 p237
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n76 : ¬ e76 x := fun p76 => c3597 h p76 p237 n119 p109 n99 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c3603 h n77 n79 n76 n75 n78 n71 n56 n54 n53 n52 p109
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let p208 : e208 x := Classical.byContradiction fun n208 => c3601 h p77 n208 n79 p237 n119 p109 n93 n117
  let n94 : ¬ e94 x := fun p94 => c833 h p94 p208
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n106 : ¬ e106 x := fun p106 => c949 h p102 p106
  let n98 : ¬ e98 x := fun p98 => c909 h p98 p102
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n107 : ¬ e107 x := fun p107 => c1028 h p107 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n48 : ¬ e48 x := fun p48 => c382 h p48 p109
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n57 : ¬ e57 x := fun p57 => c499 h p57 p197
  let n60 : ¬ e60 x := fun p60 => c525 h p60 p197
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3614 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e79 x) → e237 x → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p157 n79 p237 n119 p109 n117 =>
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n53 : ¬ e53 x := fun p53 => c440 h p53 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n56 : ¬ e56 x := fun p56 => c490 h p56 p237
  let n71 : ¬ e71 x := fun p71 => c641 h p71 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n75 : ¬ e75 x := fun p75 => c2541 h p75 p109 p237
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n76 : ¬ e76 x := fun p76 => c3597 h p76 p237 n119 p109 n99 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c3603 h n77 n79 n76 n75 n78 n71 n56 n54 n53 n52 p109
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let p208 : e208 x := Classical.byContradiction fun n208 => c3601 h p77 n208 n79 p237 n119 p109 n93 n117
  let n94 : ¬ e94 x := fun p94 => c833 h p94 p208
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n106 : ¬ e106 x := fun p106 => c949 h p102 p106
  let n98 : ¬ e98 x := fun p98 => c909 h p98 p102
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n107 : ¬ e107 x := fun p107 => c1028 h p107 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n48 : ¬ e48 x := fun p48 => c382 h p48 p109
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3615 {x : ℕ → ℤ} (h : OddEvenBad x) : e151 x → (¬ e157 x) → (¬ e197 x) → (¬ e153 x) → (¬ e304 x) → (¬ e309 x) → (¬ e307 x) → (¬ e159 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e137 x) → (¬ e135 x) → (¬ e127 x) → (¬ e125 x) → (¬ e121 x) → (¬ e123 x) → (¬ e303 x) → e237 x → (¬ e308 x) → False :=
  fun p151 n157 n197 n153 n304 n309 n307 n159 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 p237 n308 =>
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  c3612 h n197 p302 p151 n157 n153 n304 n309 n307 n159 n177 n175 n173 n167 n165 n137 n135 n127 n125 n303 p237 n308

theorem c3616 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e79 x) → e237 x → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun n79 p237 n119 p109 n117 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n76 : ¬ e76 x := fun p76 => c3597 h p76 p237 n119 p109 n99 n117
  let n75 : ¬ e75 x := fun p75 => c2541 h p75 p109 p237
  let n78 : ¬ e78 x := fun p78 => c720 h p78 p237
  let n71 : ¬ e71 x := fun p71 => c641 h p71 p237
  let n56 : ¬ e56 x := fun p56 => c490 h p56 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n53 : ¬ e53 x := fun p53 => c440 h p53 p237
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n303 : ¬ e303 x := fun p303 => c3594 h p303 n79 n76 p237 n119 p109 n93 n117
  let n123 : ¬ e123 x := fun p123 => c3602 h p123 n79 p237 n119 p109 n93 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c3603 h n77 n79 n76 n75 n78 n71 n56 n54 n53 n52 p109
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n158 : ¬ e158 x := fun p158 => c705 h p77 p158
  let p208 : e208 x := Classical.byContradiction fun n208 => c3601 h p77 n208 n79 p237 n119 p109 n93 n117
  let n94 : ¬ e94 x := fun p94 => c833 h p94 p208
  let n121 : ¬ e121 x := fun p121 => c1202 h p121 p208
  let n125 : ¬ e125 x := fun p125 => c1257 h p125 p208
  let n127 : ¬ e127 x := fun p127 => c1287 h p127 p208
  let n135 : ¬ e135 x := fun p135 => c1401 h p135 p208
  let n137 : ¬ e137 x := fun p137 => c1452 h p137 p208
  let n165 : ¬ e165 x := fun p165 => c1799 h p165 p208
  let n167 : ¬ e167 x := fun p167 => c1816 h p167 p208
  let n173 : ¬ e173 x := fun p173 => c1848 h p173 p208
  let n175 : ¬ e175 x := fun p175 => c1872 h p175 p208
  let n177 : ¬ e177 x := fun p177 => c1900 h p177 p208
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n159 : ¬ e159 x := fun p159 => c3599 h p159 n125 n127 n303 p109 n135
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n309 : ¬ e309 x := fun p309 => c965 h p102 p309
  let n315 : ¬ e315 x := fun p315 => c966 h p102 p315
  let n316 : ¬ e316 x := fun p316 => c3420 h p316 n177 n123 n137 n121 n307 n133 n135 n173 n175 n308
  let n304 : ¬ e304 x := fun p304 => c3604 h p304 n309 n307 p208 n123 n308
  let n153 : ¬ e153 x := fun p153 => c3605 h p153 n79 p237 n119 p109 n117
  let n197 : ¬ e197 x := fun p197 => c3613 h p197 n79 p237 n119 p109 n117
  let n157 : ¬ e157 x := fun p157 => c3614 h p157 n79 p237 n119 p109 n117
  let n151 : ¬ e151 x := fun p151 => c3615 h p151 n157 n197 n153 n304 n309 n307 n159 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 p237 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let p66 : e66 x := Classical.byContradiction fun n66 => c3606 h n151 n157 n66 n153 n304 n316 n315 n307 n175 n173 n167 n165 n135 n127 n125 n158 n303 p237 p109
  c581 h p66 p191

theorem c3617 {x : ℕ → ℤ} (h : OddEvenBad x) : e79 x → e109 x → False :=
  fun p79 p109 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n121 : ¬ e121 x := fun p121 => c723 h p79 p121
  let n123 : ¬ e123 x := fun p123 => c724 h p79 p123
  let n125 : ¬ e125 x := fun p125 => c725 h p79 p125
  let n127 : ¬ e127 x := fun p127 => c726 h p79 p127
  let n135 : ¬ e135 x := fun p135 => c728 h p79 p135
  let n137 : ¬ e137 x := fun p137 => c729 h p79 p137
  let n151 : ¬ e151 x := fun p151 => c732 h p79 p151
  let n165 : ¬ e165 x := fun p165 => c733 h p79 p165
  let n167 : ¬ e167 x := fun p167 => c734 h p79 p167
  let n173 : ¬ e173 x := fun p173 => c735 h p79 p173
  let n175 : ¬ e175 x := fun p175 => c736 h p79 p175
  let n177 : ¬ e177 x := fun p177 => c737 h p79 p177
  let n179 : ¬ e179 x := fun p179 => c738 h p79 p179
  let n191 : ¬ e191 x := fun p191 => c740 h p79 p191
  let n303 : ¬ e303 x := fun p303 => c741 h p79 p303
  let n307 : ¬ e307 x := fun p307 => c742 h p79 p307
  let n309 : ¬ e309 x := fun p309 => c743 h p79 p309
  let n315 : ¬ e315 x := fun p315 => c744 h p79 p315
  let n316 : ¬ e316 x := fun p316 => c3420 h p316 n177 n123 n137 n121 n307 n133 n135 n173 n175 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  c3589 h p304 n309 n308 n179 n177 n175 n173 n163 n161 n137 n123 n121 n307 n135

theorem c3619 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e145 x) → (¬ e147 x) → (¬ e76 x) → (¬ e153 x) → (¬ e157 x) → e179 x → (¬ e159 x) → (¬ e137 x) → (¬ e151 x) → (¬ e237 x) → e109 x → False :=
  fun n239 n145 n147 n76 n153 n157 p179 n159 n137 n151 n237 p109 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n240 : ¬ e240 x := fun p240 => c1923 h p179 p240
  let n238 : ¬ e238 x := fun p238 => c1922 h p179 p238
  let n236 : ¬ e236 x := fun p236 => c1921 h p179 p236
  let n155 : ¬ e155 x := fun p155 => c1731 h p155 p179
  let n73 : ¬ e73 x := fun p73 => c672 h p73 p179
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n49 : ¬ e49 x := fun p49 => c389 h p49 p109
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let p235 : e235 x := Classical.byContradiction fun n235 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n58 : ¬ e58 x := fun p58 => c511 h p58 p235
  let n61 : ¬ e61 x := fun p61 => c537 h p61 p235
  let n229 : ¬ e229 x := fun p229 => c2110 h p229 p235
  let n230 : ¬ e230 x := fun p230 => c2112 h p230 p235
  let n233 : ¬ e233 x := fun p233 => c2120 h p233 p235
  let n234 : ¬ e234 x := fun p234 => c2123 h p234 p235
  c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240

theorem c3620 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e153 x) → (¬ e157 x) → e179 x → (¬ e159 x) → (¬ e151 x) → e109 x → False :=
  fun p239 n153 n157 p179 n159 n151 p109 =>
  let n160 : ¬ e160 x := fun p160 => c1779 h p160 p179
  let n156 : ¬ e156 x := fun p156 => c1746 h p156 p179
  let n155 : ¬ e155 x := fun p155 => c1731 h p155 p179
  let n152 : ¬ e152 x := fun p152 => c1691 h p152 p179
  let n66 : ¬ e66 x := fun p66 => c579 h p66 p179
  let n150 : ¬ e150 x := fun p150 => c1044 h p109 p150
  let n72 : ¬ e72 x := fun p72 => c643 h p72 p109
  let n69 : ¬ e69 x := fun p69 => c611 h p69 p109
  let n63 : ¬ e63 x := fun p63 => c545 h p63 p109
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n154 : ¬ e154 x := fun p154 => c1722 h p154 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c3621 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e153 x) → (¬ e157 x) → e179 x → (¬ e159 x) → (¬ e137 x) → (¬ e151 x) → (¬ e237 x) → e109 x → False :=
  fun n76 n153 n157 p179 n159 n137 n151 n237 p109 =>
  let n239 : ¬ e239 x := fun p239 => c3620 h p239 n153 n157 p179 n159 n151 p109
  let n240 : ¬ e240 x := fun p240 => c1923 h p179 p240
  let n238 : ¬ e238 x := fun p238 => c1922 h p179 p238
  let n236 : ¬ e236 x := fun p236 => c1921 h p179 p236
  let n155 : ¬ e155 x := fun p155 => c1731 h p155 p179
  let n73 : ¬ e73 x := fun p73 => c672 h p73 p179
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let p235 : e235 x := Classical.byContradiction fun n235 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n145 : ¬ e145 x := fun p145 => c1604 h p145 p235
  let n147 : ¬ e147 x := fun p147 => c1626 h p147 p235
  c3619 h n239 n145 n147 n76 n153 n157 p179 n159 n137 n151 n237 p109


end Erdos789.Ten
