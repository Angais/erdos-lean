import ErdosNotes.P789.Ten.Deduce02

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c3307 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e76 x) → e139 x → False :=
  fun n63 n76 p139 =>
  let p40 : e40 x := Classical.byContradiction fun n40 => c3304 h n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c225 h p40 p109
  let p157 : e157 x := Classical.byContradiction fun n157 => c3306 h n157 n76 p139
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n114 : ¬ e114 x := fun p114 => c3227 h p114 p157 n117 n109 n76 p139
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n64 : ¬ e64 x := fun p64 => c216 h p40 p64
  let n75 : ¬ e75 x := fun p75 => c3279 h p75 n64 n76 p139
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n70 : ¬ e70 x := fun p70 => c3294 h p70 n109 n153 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let n113 : ¬ e113 x := fun p113 => c3291 h p113 n69 n75 n76 p139
  let n110 : ¬ e110 x := fun p110 => c226 h p40 p110
  let n65 : ¬ e65 x := fun p65 => c217 h p40 p65
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n112 : ¬ e112 x := fun p112 => c1080 h p112 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n118 : ¬ e118 x := fun p118 => c3168 h p118 n63 n65 n64 n80 n76 n75 n69 n70 p139
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c3308 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → e139 x → False :=
  fun n76 p139 =>
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let p40 : e40 x := Classical.byContradiction fun n40 => c3304 h n40 n76 p139
  let n39 : ¬ e39 x := fun p39 => c173 h p39 p40
  let n42 : ¬ e42 x := fun p42 => c211 h p40 p42
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  let n47 : ¬ e47 x := fun p47 => c213 h p40 p47
  let n50 : ¬ e50 x := fun p50 => c215 h p40 p50
  let n64 : ¬ e64 x := fun p64 => c216 h p40 p64
  let n93 : ¬ e93 x := fun p93 => c223 h p40 p93
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n75 : ¬ e75 x := fun p75 => c3279 h p75 n64 n76 p139
  let p157 : e157 x := Classical.byContradiction fun n157 => c3306 h n157 n76 p139
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n108 : ¬ e108 x := fun p108 => c1041 h p108 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let p63 : e63 x := Classical.byContradiction fun n63 => c3307 h n63 n76 p139
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let p77 : e77 x := Classical.byContradiction fun n77 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n1 : ¬ e1 x := fun p1 => c2257 h p1 p77 p157
  let n3 : ¬ e3 x := fun p3 => c2262 h p3 p77 p157
  let n4 : ¬ e4 x := fun p4 => c2265 h p4 p77 p157
  let n5 : ¬ e5 x := fun p5 => c2267 h p5 p77 p157
  let p2 : e2 x := Classical.byContradiction fun n2 => c1 h n1 n2 n3 n4 n5
  let n96 : ¬ e96 x := fun p96 => c2259 h p2 p40 p96
  let p95 : e95 x := Classical.byContradiction fun n95 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  c3219 h p95 n97 n118 n106 n120 n117 n108 n105 n75 n60 n57 n45 p139

theorem c3310 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → (¬ e311 x) → (¬ e145 x) → (¬ e141 x) → (¬ e308 x) → e113 x → (¬ e153 x) → (¬ e93 x) → (¬ e315 x) → e139 x → False :=
  fun n183 n311 n145 n141 n308 p113 n153 n93 n315 p139 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n143 : ¬ e143 x := fun p143 => c3259 h p143 n193 n317 n315 n319 n197 n157 n93 n153 p139
  let n307 : ¬ e307 x := fun p307 => c1507 h p139 p307
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let p185 : e185 x := Classical.byContradiction fun n185 => c3255 h n311 n185 n183 n145 n143 n141 p113 n317 n315 n319 n197 n157 n93 n153 p139
  let n181 : ¬ e181 x := fun p181 => c1935 h p181 p185
  let n199 : ¬ e199 x := fun p199 => c2005 h p185 p199
  let n304 : ¬ e304 x := fun p304 => c2649 h p113 p185 p304
  let p312 : e312 x := Classical.byContradiction fun n312 => c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319
  let p302 : e302 x := Classical.byContradiction fun n302 => c3253 h n304 n308 n302 n315 p139
  c2216 h p302 p312

theorem c3311 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e97 x) → (¬ e105 x) → e139 x → False :=
  fun p183 n97 n105 p139 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n289 : ¬ e289 x := fun p289 => c1503 h p139 p289
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n293 : ¬ e293 x := fun p293 => c1982 h p183 p293
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n290 : ¬ e290 x := fun p290 => c2596 h p76 p183 p290
  c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300

theorem c3315 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → (¬ e188 x) → (¬ e200 x) → (¬ e187 x) → (¬ e199 x) → (¬ e185 x) → (¬ e45 x) → e139 x → False :=
  fun p195 n188 n200 n187 n199 n185 n45 p139 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n60 : ¬ e60 x := fun p60 => c520 h p60 p76
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n178 : ¬ e178 x := fun p178 => c1485 h p139 p178
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n186 : ¬ e186 x := fun p186 => c2010 h p186 p195
  let n180 : ¬ e180 x := fun p180 => c2594 h p76 p180 p195
  c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200

theorem c3316 {x : ℕ → ℤ} (h : OddEvenBad x) : e306 x → (¬ e308 x) → (¬ e315 x) → e139 x → False :=
  fun p306 n308 n315 p139 =>
  let n302 : ¬ e302 x := fun p302 => c2213 h p302 p306
  let n304 : ¬ e304 x := fun p304 => c2225 h p304 p306
  c3253 h n304 n308 n302 n315 p139

theorem c3317 {x : ℕ → ℤ} (h : OddEvenBad x) : e314 x → (¬ e308 x) → (¬ e315 x) → e139 x → False :=
  fun p314 n308 n315 p139 =>
  let n302 : ¬ e302 x := fun p302 => c2217 h p302 p314
  let n304 : ¬ e304 x := fun p304 => c2229 h p304 p314
  c3253 h n304 n308 n302 n315 p139

theorem c3318 {x : ℕ → ℤ} (h : OddEvenBad x) : e318 x → (¬ e308 x) → (¬ e315 x) → e139 x → False :=
  fun p318 n308 n315 p139 =>
  let n302 : ¬ e302 x := fun p302 => c2219 h p302 p318
  let n304 : ¬ e304 x := fun p304 => c2231 h p304 p318
  c3253 h n304 n308 n302 n315 p139

theorem c3319 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e187 x) → (¬ e318 x) → (¬ e314 x) → (¬ e306 x) → (¬ e313 x) → (¬ e185 x) → (¬ e182 x) → (¬ e181 x) → (¬ e174 x) → (¬ e145 x) → (¬ e183 x) → (¬ e153 x) → e63 x → e139 x → False :=
  fun n187 n318 n314 n306 n313 n185 n182 n181 n174 n145 n183 n153 p63 p139 =>
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let p195 : e195 x := Classical.byContradiction fun n195 => c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318
  let n199 : ¬ e199 x := fun p199 => c2066 h p195 p199
  let n200 : ¬ e200 x := fun p200 => c2067 h p195 p200
  let n176 : ¬ e176 x := fun p176 => c2592 h p76 p176 p195
  let p188 : e188 x := Classical.byContradiction fun n188 => c3315 h p195 n188 n200 n187 n199 n185 n45 p139
  let p184 : e184 x := Classical.byContradiction fun n184 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  c1995 h p184 p188

theorem c3320 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → (¬ e244 x) → (¬ e252 x) → (¬ e195 x) → (¬ e31 x) → e141 x → (¬ e308 x) → (¬ e183 x) → (¬ e257 x) → (¬ e193 x) → (¬ e28 x) → (¬ e315 x) → e139 x → False :=
  fun p302 n244 n252 n195 n31 p141 n308 n183 n257 n193 n28 n315 p139 =>
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n55 : ¬ e55 x := fun p55 => c470 h p55 p141
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n52 : ¬ e52 x := fun p52 => c419 h p52 p76
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let p191 : e191 x := Classical.byContradiction fun n191 => c3256 h p302 n191 n308 n315 p139
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n243 : ¬ e243 x := fun p243 => c2038 h p191 p243
  c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258

theorem c3321 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e302 x) → (¬ e199 x) → (¬ e195 x) → (¬ e308 x) → (¬ e317 x) → (¬ e193 x) → (¬ e153 x) → (¬ e315 x) → e139 x → False :=
  fun n302 n199 n195 n308 n317 n193 n153 n315 p139 =>
  let n318 : ¬ e318 x := fun p318 => c3318 h p318 n308 n315 p139
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n191 : ¬ e191 x := fun p191 => c3200 h p191 n302 p139
  let p304 : e304 x := Classical.byContradiction fun n304 => c3253 h n304 n308 n302 n315 p139
  let p316 : e316 x := Classical.byContradiction fun n316 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  c2230 h p304 p316

theorem c3324 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → (¬ e195 x) → (¬ e187 x) → (¬ e318 x) → (¬ e314 x) → (¬ e306 x) → (¬ e317 x) → (¬ e193 x) → (¬ e153 x) → e139 x → False :=
  fun p141 n195 n187 n318 n314 n306 n317 n193 n153 p139 =>
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318

theorem c3325 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → (¬ e195 x) → (¬ e308 x) → (¬ e317 x) → (¬ e193 x) → (¬ e153 x) → (¬ e315 x) → e139 x → False :=
  fun p311 n195 n308 n317 n193 n153 n315 p139 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n199 : ¬ e199 x := fun p199 => c2084 h p199 p311
  let n191 : ¬ e191 x := fun p191 => c2600 h p76 p191 p311
  let p302 : e302 x := Classical.byContradiction fun n302 => c3321 h n302 n199 n195 n308 n317 n193 n153 n315 p139
  c3256 h p302 n191 n308 n315 p139

theorem c3326 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → e145 x → (¬ e311 x) → (¬ e141 x) → (¬ e195 x) → (¬ e318 x) → (¬ e183 x) → (¬ e143 x) → (¬ e317 x) → (¬ e193 x) → (¬ e153 x) → e139 x → False :=
  fun p302 p145 n311 n141 n195 n318 n183 n143 n317 n193 n153 p139 =>
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n181 : ¬ e181 x := fun p181 => c2684 h p145 p181 p302
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c3327 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e195 x) → (¬ e187 x) → (¬ e308 x) → (¬ e183 x) → e113 x → (¬ e153 x) → (¬ e93 x) → (¬ e315 x) → e139 x → False :=
  fun n195 n187 n308 n183 p113 n153 n93 n315 p139 =>
  let n318 : ¬ e318 x := fun p318 => c3318 h p318 n308 n315 p139
  let n314 : ¬ e314 x := fun p314 => c3317 h p314 n308 n315 p139
  let n306 : ¬ e306 x := fun p306 => c3316 h p306 n308 n315 p139
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n143 : ¬ e143 x := fun p143 => c3259 h p143 n193 n317 n315 n319 n197 n157 n93 n153 p139
  let n141 : ¬ e141 x := fun p141 => c3324 h p141 n195 n187 n318 n314 n306 n317 n193 n153 p139
  let n311 : ¬ e311 x := fun p311 => c3325 h p311 n195 n308 n317 n193 n153 n315 p139
  let p145 : e145 x := Classical.byContradiction fun n145 => c3310 h n183 n311 n145 n141 n308 p113 n153 n93 n315 p139
  let n302 : ¬ e302 x := fun p302 => c3326 h p302 p145 n311 n141 n195 n318 n183 n143 n317 n193 n153 p139
  let p304 : e304 x := Classical.byContradiction fun n304 => c3253 h n304 n308 n302 n315 p139
  let p199 : e199 x := Classical.byContradiction fun n199 => c3321 h n302 n199 n195 n308 n317 n193 n153 n315 p139
  c2687 h p145 p199 p304

theorem c3330 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e318 x) → (¬ e314 x) → (¬ e306 x) → (¬ e195 x) → (¬ e143 x) → (¬ e317 x) → (¬ e193 x) → (¬ e105 x) → (¬ e103 x) → (¬ e101 x) → (¬ e153 x) → (¬ e93 x) → e139 x → False :=
  fun p183 n318 n314 n306 n195 n143 n317 n193 n105 n103 n101 n153 n93 p139 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n271 : ¬ e271 x := fun p271 => c2585 h p76 p139 p271
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n267 : ¬ e267 x := fun p267 => c1498 h p139 p267
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let p97 : e97 x := Classical.byContradiction fun n97 => c3311 h p183 n97 n105 p139
  let n141 : ¬ e141 x := fun p141 => c3324 h p141 n195 n187 n318 n314 n306 n317 n193 n153 p139
  let p145 : e145 x := Classical.byContradiction fun n145 => c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318
  let n95 : ¬ e95 x := fun p95 => c844 h p95 p97
  let n272 : ¬ e272 x := fun p272 => c1609 h p145 p272
  let n268 : ¬ e268 x := fun p268 => c2586 h p76 p145 p268
  c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280

theorem c3331 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → (¬ e10 x) → e302 x → False :=
  fun p31 n10 p302 =>
  let n11 : ¬ e11 x := fun p11 => c2297 h p11 p31 p302
  let n13 : ¬ e13 x := fun p13 => c2316 h p13 p31 p302
  c2773 h n11 n10 n13

theorem c3332 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e195 x) → (¬ e153 x) → (¬ e93 x) → e63 x → e139 x → False :=
  fun n308 n195 n153 n93 p63 p139 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n143 : ¬ e143 x := fun p143 => c3259 h p143 n193 n317 n315 n319 n197 n157 n93 n153 p139
  let n257 : ¬ e257 x := fun p257 => c1102 h p113 p257
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n103 : ¬ e103 x := fun p103 => c968 h p103 p113
  let n101 : ¬ e101 x := fun p101 => c922 h p101 p113
  let n237 : ¬ e237 x := fun p237 => c3211 h p237 n157 p63 n153 p139
  let n226 : ¬ e226 x := fun p226 => c2516 h p63 p139 p226
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n61 : ¬ e61 x := fun p61 => c528 h p61 p76
  let n58 : ¬ e58 x := fun p58 => c503 h p58 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n307 : ¬ e307 x := fun p307 => c1507 h p139 p307
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n306 : ¬ e306 x := fun p306 => c3316 h p306 n308 n315 p139
  let n314 : ¬ e314 x := fun p314 => c3317 h p314 n308 n315 p139
  let n318 : ¬ e318 x := fun p318 => c3318 h p318 n308 n315 p139
  let n311 : ¬ e311 x := fun p311 => c3325 h p311 n195 n308 n317 n193 n153 n315 p139
  let n183 : ¬ e183 x := fun p183 => c3330 h p183 n318 n314 n306 n195 n143 n317 n193 n105 n103 n101 n153 n93 p139
  let p187 : e187 x := Classical.byContradiction fun n187 => c3327 h n195 n187 n308 n183 p113 n153 n93 n315 p139
  let n181 : ¬ e181 x := fun p181 => c1937 h p181 p187
  let n182 : ¬ e182 x := fun p182 => c1959 h p182 p187
  let n199 : ¬ e199 x := fun p199 => c2015 h p187 p199
  let n176 : ¬ e176 x := fun p176 => c2591 h p76 p176 p187
  let p302 : e302 x := Classical.byContradiction fun n302 => c3321 h n302 n199 n195 n308 n317 n193 n153 n315 p139
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let p191 : e191 x := Classical.byContradiction fun n191 => c3256 h p302 n191 n308 n315 p139
  let p141 : e141 x := Classical.byContradiction fun n141 => c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n174 : ¬ e174 x := fun p174 => c1523 h p141 p174
  let n233 : ¬ e233 x := fun p233 => c1533 h p141 p233
  let n234 : ¬ e234 x := fun p234 => c1534 h p141 p234
  let p184 : e184 x := Classical.byContradiction fun n184 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let n252 : ¬ e252 x := fun p252 => c1998 h p184 p252
  let n244 : ¬ e244 x := fun p244 => c2648 h p113 p184 p244
  let n10 : ¬ e10 x := fun p10 => c2284 h p10 p141 p184
  let n31 : ¬ e31 x := fun p31 => c3331 h p31 n10 p302
  let p28 : e28 x := Classical.byContradiction fun n28 => c3320 h p302 n244 n252 n195 n31 p141 n308 n183 n257 n193 n28 n315 p139
  let n34 : ¬ e34 x := fun p34 => c116 h p28 p34
  let n37 : ¬ e37 x := fun p37 => c117 h p28 p37
  let n225 : ¬ e225 x := fun p225 => c125 h p28 p225
  c47 h n34 n129 n225 n37 n131 n226 n58 n145 n233 n61 n147 n234 n70 n153 n237 n73 n155 n238

theorem c3333 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → (¬ e93 x) → e139 x → False :=
  fun p308 n93 p139 =>
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  c3185 h n93 p308 n191 p139

theorem c3334 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e93 x) → e63 x → e139 x → False :=
  fun n153 n93 p63 p139 =>
  let n308 : ¬ e308 x := fun p308 => c3333 h p308 n93 p139
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  let n143 : ¬ e143 x := fun p143 => c3259 h p143 n193 n317 n315 n319 n197 n157 n93 n153 p139
  let p195 : e195 x := Classical.byContradiction fun n195 => c3332 h n308 n195 n153 n93 p63 p139
  let n181 : ¬ e181 x := fun p181 => c1940 h p181 p195
  let n182 : ¬ e182 x := fun p182 => c1960 h p182 p195
  let n183 : ¬ e183 x := fun p183 => c1972 h p183 p195
  let n185 : ¬ e185 x := fun p185 => c2004 h p185 p195
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  let n191 : ¬ e191 x := fun p191 => c2030 h p191 p195
  let n199 : ¬ e199 x := fun p199 => c2066 h p195 p199
  let n200 : ¬ e200 x := fun p200 => c2067 h p195 p200
  let n311 : ¬ e311 x := fun p311 => c2071 h p195 p311
  let n176 : ¬ e176 x := fun p176 => c2592 h p76 p176 p195
  let p188 : e188 x := Classical.byContradiction fun n188 => c3315 h p195 n188 n200 n187 n199 n185 n45 p139
  let n302 : ¬ e302 x := fun p302 => c3256 h p302 n191 n308 n315 p139
  let n184 : ¬ e184 x := fun p184 => c1995 h p184 p188
  let p304 : e304 x := Classical.byContradiction fun n304 => c3253 h n304 n308 n302 n315 p139
  let p174 : e174 x := Classical.byContradiction fun n174 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let p141 : e141 x := Classical.byContradiction fun n141 => c3252 h p304 n199 n308 n311 n183 n143 n141 p113 n319 n197 n157 p139
  c1523 h p141 p174

theorem c3335 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → e63 x → e139 x → False :=
  fun n93 p63 p139 =>
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n271 : ¬ e271 x := fun p271 => c2585 h p76 p139 p271
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n289 : ¬ e289 x := fun p289 => c1503 h p139 p289
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n267 : ¬ e267 x := fun p267 => c1498 h p139 p267
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n308 : ¬ e308 x := fun p308 => c3333 h p308 n93 p139
  let p153 : e153 x := Classical.byContradiction fun n153 => c3334 h n153 n93 p63 p139
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n199 : ¬ e199 x := fun p199 => c3189 h p199 p153 p139
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let p95 : e95 x := Classical.byContradiction fun n95 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n183 : ¬ e183 x := fun p183 => c3311 h p183 n97 n105 p139
  let p181 : e181 x := Classical.byContradiction fun n181 => c3183 h n308 n183 n199 n181 p153 p139
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n294 : ¬ e294 x := fun p294 => c1948 h p181 p294
  let n300 : ¬ e300 x := fun p300 => c1950 h p181 p300
  let n304 : ¬ e304 x := fun p304 => c2696 h p153 p181 p304
  let n290 : ¬ e290 x := fun p290 => c2595 h p76 p181 p290
  let p302 : e302 x := Classical.byContradiction fun n302 => c3253 h n304 n308 n302 n315 p139
  let p293 : e293 x := Classical.byContradiction fun n293 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  let p191 : e191 x := Classical.byContradiction fun n191 => c3256 h p302 n191 n308 n315 p139
  c2599 h p76 p191 p293

theorem c3336 {x : ℕ → ℤ} (h : OddEvenBad x) : e181 x → e153 x → e93 x → e139 x → False :=
  fun p181 p153 p93 p139 =>
  let n199 : ¬ e199 x := fun p199 => c3189 h p199 p153 p139
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n293 : ¬ e293 x := fun p293 => c2563 h p76 p93 p293
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n289 : ¬ e289 x := fun p289 => c1503 h p139 p289
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n294 : ¬ e294 x := fun p294 => c1948 h p181 p294
  let n300 : ¬ e300 x := fun p300 => c1950 h p181 p300
  let n290 : ¬ e290 x := fun p290 => c2595 h p76 p181 p290
  c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300

theorem c3337 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e181 x) → (¬ e199 x) → e139 x → (¬ e183 x) → e153 x → False :=
  fun n181 n199 p139 n183 p153 =>
  let p308 : e308 x := Classical.byContradiction fun n308 => c3183 h n308 n183 n199 n181 p153 p139
  let n191 : ¬ e191 x := fun p191 => c3182 h p191 n183 n199 n181 p153 p139
  c3187 h p308 n191 n183 p153 p139

theorem c3338 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e93 x → e139 x → False :=
  fun p153 p93 p139 =>
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n199 : ¬ e199 x := fun p199 => c3189 h p199 p153 p139
  let n183 : ¬ e183 x := fun p183 => c3311 h p183 n97 n105 p139
  let n181 : ¬ e181 x := fun p181 => c3336 h p181 p153 p93 p139
  c3337 h n181 n199 p139 n183 p153

theorem c3339 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → (¬ e199 x) → e63 x → e139 x → False :=
  fun p308 n199 p63 p139 =>
  let p93 : e93 x := Classical.byContradiction fun n93 => c3335 h n93 p63 p139
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n153 : ¬ e153 x := fun p153 => c3338 h p153 p93 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n183 : ¬ e183 x := fun p183 => c3311 h p183 n97 n105 p139
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n317 : ¬ e317 x := fun p317 => c2565 h p76 p93 p317
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let n316 : ¬ e316 x := fun p316 => c2244 h p308 p316
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let p195 : e195 x := Classical.byContradiction fun n195 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  let n141 : ¬ e141 x := fun p141 => c2674 h p141 p195 p308
  c3149 h p195 n187 n141 n183 n147 p13 p308 n121

theorem c3340 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e302 x) → (¬ e181 x) → (¬ e199 x) → e63 x → e139 x → False :=
  fun n302 n181 n199 p63 p139 =>
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n308 : ¬ e308 x := fun p308 => c3339 h p308 n199 p63 p139
  let n318 : ¬ e318 x := fun p318 => c3318 h p318 n308 n315 p139
  let n314 : ¬ e314 x := fun p314 => c3317 h p314 n308 n315 p139
  let n306 : ¬ e306 x := fun p306 => c3316 h p306 n308 n315 p139
  let p93 : e93 x := Classical.byContradiction fun n93 => c3335 h n93 p63 p139
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n153 : ¬ e153 x := fun p153 => c3338 h p153 p93 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n183 : ¬ e183 x := fun p183 => c3311 h p183 n97 n105 p139
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n317 : ¬ e317 x := fun p317 => c2565 h p76 p93 p317
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let p304 : e304 x := Classical.byContradiction fun n304 => c3253 h n304 n308 n302 n315 p139
  let n143 : ¬ e143 x := fun p143 => c3299 h n302 p143 n308 n193 n317 n319 n197 n157 n315 n153 p139
  let p195 : e195 x := Classical.byContradiction fun n195 => c3321 h n302 n199 n195 n308 n317 n193 n153 n315 p139
  let n185 : ¬ e185 x := fun p185 => c2649 h p113 p185 p304
  let p141 : e141 x := Classical.byContradiction fun n141 => c3252 h p304 n199 n308 n311 n183 n143 n141 p113 n319 n197 n157 p139
  let n182 : ¬ e182 x := fun p182 => c1960 h p182 p195
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  let n313 : ¬ e313 x := fun p313 => c2072 h p195 p313
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n174 : ¬ e174 x := fun p174 => c1523 h p141 p174
  c3319 h n187 n318 n314 n306 n313 n185 n182 n181 n174 n145 n183 n153 p63 p139

theorem c3341 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e187 x) → (¬ e181 x) → (¬ e199 x) → e63 x → e139 x → False :=
  fun n187 n181 n199 p63 p139 =>
  let p93 : e93 x := Classical.byContradiction fun n93 => c3335 h n93 p63 p139
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n308 : ¬ e308 x := fun p308 => c3339 h p308 n199 p63 p139
  let p302 : e302 x := Classical.byContradiction fun n302 => c3340 h n302 n181 n199 p63 p139
  let p191 : e191 x := Classical.byContradiction fun n191 => c3256 h p302 n191 n308 n315 p139
  let n294 : ¬ e294 x := fun p294 => c2619 h p93 p191 p294
  let n290 : ¬ e290 x := fun p290 => c2618 h p93 p191 p290
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let n195 : ¬ e195 x := fun p195 => c2030 h p191 p195
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n318 : ¬ e318 x := fun p318 => c3318 h p318 n308 n315 p139
  let n314 : ¬ e314 x := fun p314 => c3317 h p314 n308 n315 p139
  let n306 : ¬ e306 x := fun p306 => c3316 h p306 n308 n315 p139
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n153 : ¬ e153 x := fun p153 => c3338 h p153 p93 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n183 : ¬ e183 x := fun p183 => c3311 h p183 n97 n105 p139
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n317 : ¬ e317 x := fun p317 => c2565 h p76 p93 p317
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let n293 : ¬ e293 x := fun p293 => c2563 h p76 p93 p293
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n289 : ¬ e289 x := fun p289 => c1503 h p139 p289
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n141 : ¬ e141 x := fun p141 => c3324 h p141 n195 n187 n318 n314 n306 n317 n193 n153 p139
  let p185 : e185 x := Classical.byContradiction fun n185 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  let p143 : e143 x := Classical.byContradiction fun n143 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  c1574 h p143 p185

theorem c3342 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e181 x) → (¬ e199 x) → e63 x → e139 x → False :=
  fun n181 n199 p63 p139 =>
  let n308 : ¬ e308 x := fun p308 => c3339 h p308 n199 p63 p139
  let p93 : e93 x := Classical.byContradiction fun n93 => c3335 h n93 p63 p139
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n153 : ¬ e153 x := fun p153 => c3338 h p153 p93 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n183 : ¬ e183 x := fun p183 => c3311 h p183 n97 n105 p139
  let n257 : ¬ e257 x := fun p257 => c1102 h p113 p257
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n237 : ¬ e237 x := fun p237 => c3211 h p237 n157 p63 n153 p139
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let n226 : ¬ e226 x := fun p226 => c2516 h p63 p139 p226
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n61 : ¬ e61 x := fun p61 => c528 h p61 p76
  let n58 : ¬ e58 x := fun p58 => c503 h p58 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n307 : ¬ e307 x := fun p307 => c1507 h p139 p307
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let p302 : e302 x := Classical.byContradiction fun n302 => c3340 h n302 n181 n199 p63 p139
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let p191 : e191 x := Classical.byContradiction fun n191 => c3256 h p302 n191 n308 n315 p139
  let n195 : ¬ e195 x := fun p195 => c2030 h p191 p195
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let p187 : e187 x := Classical.byContradiction fun n187 => c3341 h n187 n181 n199 p63 p139
  let n182 : ¬ e182 x := fun p182 => c1959 h p182 p187
  let n143 : ¬ e143 x := fun p143 => c2679 h p143 p187 p302
  let n176 : ¬ e176 x := fun p176 => c2591 h p76 p176 p187
  let p141 : e141 x := Classical.byContradiction fun n141 => c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n174 : ¬ e174 x := fun p174 => c1523 h p141 p174
  let n233 : ¬ e233 x := fun p233 => c1533 h p141 p233
  let n234 : ¬ e234 x := fun p234 => c1534 h p141 p234
  let p184 : e184 x := Classical.byContradiction fun n184 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let n252 : ¬ e252 x := fun p252 => c1998 h p184 p252
  let n244 : ¬ e244 x := fun p244 => c2648 h p113 p184 p244
  let n10 : ¬ e10 x := fun p10 => c2284 h p10 p141 p184
  let n31 : ¬ e31 x := fun p31 => c3331 h p31 n10 p302
  let p28 : e28 x := Classical.byContradiction fun n28 => c3320 h p302 n244 n252 n195 n31 p141 n308 n183 n257 n193 n28 n315 p139
  let n34 : ¬ e34 x := fun p34 => c116 h p28 p34
  let n37 : ¬ e37 x := fun p37 => c117 h p28 p37
  let n225 : ¬ e225 x := fun p225 => c125 h p28 p225
  c47 h n34 n129 n225 n37 n131 n226 n58 n145 n233 n61 n147 n234 n70 n153 n237 n73 n155 n238

theorem c3343 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e199 x) → e63 x → e139 x → False :=
  fun n199 p63 p139 =>
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let p93 : e93 x := Classical.byContradiction fun n93 => c3335 h n93 p63 p139
  let n153 : ¬ e153 x := fun p153 => c3338 h p153 p93 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n293 : ¬ e293 x := fun p293 => c2563 h p76 p93 p293
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n289 : ¬ e289 x := fun p289 => c1503 h p139 p289
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let p181 : e181 x := Classical.byContradiction fun n181 => c3342 h n181 n199 p63 p139
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n294 : ¬ e294 x := fun p294 => c1948 h p181 p294
  let n300 : ¬ e300 x := fun p300 => c1950 h p181 p300
  let n290 : ¬ e290 x := fun p290 => c2595 h p76 p181 p290
  c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300

theorem c3344 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → e63 x → e139 x → False :=
  fun n308 p63 p139 =>
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let p93 : e93 x := Classical.byContradiction fun n93 => c3335 h n93 p63 p139
  let n153 : ¬ e153 x := fun p153 => c3338 h p153 p93 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let p199 : e199 x := Classical.byContradiction fun n199 => c3343 h n199 p63 p139
  let n316 : ¬ e316 x := fun p316 => c2650 h p113 p199 p316
  let n313 : ¬ e313 x := fun p313 => c2085 h p199 p313
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let n191 : ¬ e191 x := fun p191 => c2032 h p191 p199
  let n187 : ¬ e187 x := fun p187 => c2015 h p187 p199
  let n185 : ¬ e185 x := fun p185 => c2005 h p185 p199
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n317 : ¬ e317 x := fun p317 => c2565 h p76 p93 p317
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n307 : ¬ e307 x := fun p307 => c1507 h p139 p307
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n306 : ¬ e306 x := fun p306 => c3316 h p306 n308 n315 p139
  let n314 : ¬ e314 x := fun p314 => c3317 h p314 n308 n315 p139
  let n318 : ¬ e318 x := fun p318 => c3318 h p318 n308 n315 p139
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let p145 : e145 x := Classical.byContradiction fun n145 => c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318
  c2687 h p145 p199 p304

theorem c3345 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e139 x → False :=
  fun p63 p139 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let p93 : e93 x := Classical.byContradiction fun n93 => c3335 h n93 p63 p139
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n101 : ¬ e101 x := fun p101 => c792 h p93 p101
  let n293 : ¬ e293 x := fun p293 => c2563 h p76 p93 p293
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let n317 : ¬ e317 x := fun p317 => c2565 h p76 p93 p317
  let n153 : ¬ e153 x := fun p153 => c3338 h p153 p93 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n103 : ¬ e103 x := fun p103 => c968 h p103 p113
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n183 : ¬ e183 x := fun p183 => c3311 h p183 n97 n105 p139
  let p199 : e199 x := Classical.byContradiction fun n199 => c3343 h n199 p63 p139
  let n181 : ¬ e181 x := fun p181 => c1942 h p181 p199
  let n185 : ¬ e185 x := fun p185 => c2005 h p185 p199
  let n187 : ¬ e187 x := fun p187 => c2015 h p187 p199
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let p308 : e308 x := Classical.byContradiction fun n308 => c3344 h n308 p63 p139
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let n143 : ¬ e143 x := fun p143 => c3301 h p143 p308 n193 n317 n319 n197 n157 n315 n153 p139
  let p141 : e141 x := Classical.byContradiction fun n141 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n291 : ¬ e291 x := fun p291 => c1546 h p141 p291
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n292 : ¬ e292 x := fun p292 => c2336 h p13 p141 p292
  let n294 : ¬ e294 x := fun p294 => c2337 h p13 p141 p294
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c3346 {x : ℕ → ℤ} (h : OddEvenBad x) : e109 x → e139 x → False :=
  fun p109 p139 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n60 : ¬ e60 x := fun p60 => c520 h p60 p76
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n106 : ¬ e106 x := fun p106 => c2573 h p76 p106 p109
  let p94 : e94 x := Classical.byContradiction fun n94 => c3108 h p109 n96 n119 p76 n104 n94
  let p98 : e98 x := Classical.byContradiction fun n98 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  c824 h p94 p98

theorem c3347 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → e139 x → False :=
  fun n153 p139 =>
  let n109 : ¬ e109 x := fun p109 => c3346 h p109 p139
  let n63 : ¬ e63 x := fun p63 => c3345 h p63 p139
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let p113 : e113 x := Classical.byContradiction fun n113 => c3284 h n157 n158 n117 n63 n113 n69 n75 n109 n153 p139
  c1091 h p113 p154

theorem c3348 {x : ℕ → ℤ} (h : OddEvenBad x) : e139 x → False :=
  fun p139 =>
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n267 : ¬ e267 x := fun p267 => c1498 h p139 p267
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n289 : ¬ e289 x := fun p289 => c1503 h p139 p289
  let p76 : e76 x := Classical.byContradiction fun n76 => c3308 h n76 p139
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n271 : ¬ e271 x := fun p271 => c2585 h p76 p139 p271
  let p153 : e153 x := Classical.byContradiction fun n153 => c3347 h n153 p139
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n199 : ¬ e199 x := fun p199 => c3189 h p199 p153 p139
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n93 : ¬ e93 x := fun p93 => c3338 h p153 p93 p139
  let p95 : e95 x := Classical.byContradiction fun n95 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let n308 : ¬ e308 x := fun p308 => c3333 h p308 n93 p139
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n183 : ¬ e183 x := fun p183 => c3311 h p183 n97 n105 p139
  let p181 : e181 x := Classical.byContradiction fun n181 => c3337 h n181 n199 p139 n183 p153
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n294 : ¬ e294 x := fun p294 => c1948 h p181 p294
  let n300 : ¬ e300 x := fun p300 => c1950 h p181 p300
  let n304 : ¬ e304 x := fun p304 => c2696 h p153 p181 p304
  let n290 : ¬ e290 x := fun p290 => c2595 h p76 p181 p290
  let p293 : e293 x := Classical.byContradiction fun n293 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  let p302 : e302 x := Classical.byContradiction fun n302 => c3253 h n304 n308 n302 n315 p139
  let n191 : ¬ e191 x := fun p191 => c2599 h p76 p191 p293
  c3256 h p302 n191 n308 n315 p139

theorem c3349 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e133 x) → (¬ e135 x) → (¬ e95 x) → (¬ e93 x) → (¬ e269 x) → (¬ e267 x) → (¬ e134 x) → (¬ e99 x) → (¬ e119 x) → (¬ e97 x) → e76 x → (¬ e142 x) → (¬ e159 x) → (¬ e75 x) → (¬ e117 x) → e153 x → False :=
  fun n133 n135 n95 n93 n269 n267 n134 n99 n119 n97 p76 n142 n159 n75 n117 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n270 : ¬ e270 x := fun p270 => c2589 h p76 p153 p270
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let n273 : ¬ e273 x := fun p273 => c2162 h p271 p273
  let n136 : ¬ e136 x := fun p136 => c2584 h p76 p136 p271
  let p137 : e137 x := Classical.byContradiction fun n137 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158

theorem c3350 {x : ℕ → ℤ} (h : OddEvenBad x) : e133 x → (¬ e48 x) → (¬ e45 x) → (¬ e146 x) → (¬ e159 x) → (¬ e75 x) → e153 x → False :=
  fun p133 n48 n45 n146 n159 n75 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n138 : ¬ e138 x := fun p138 => c1314 h p133 p138
  let n140 : ¬ e140 x := fun p140 => c1316 h p133 p140
  let n148 : ¬ e148 x := fun p148 => c1321 h p133 p148
  c26 h n45 n137 n138 n48 n139 n140 n57 n145 n146 n60 n147 n148 n75 n157 n158 n78 n159 n160

theorem c3351 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e267 x) → (¬ e95 x) → (¬ e135 x) → (¬ e93 x) → (¬ e133 x) → (¬ e99 x) → (¬ e119 x) → (¬ e97 x) → e76 x → (¬ e142 x) → (¬ e159 x) → (¬ e75 x) → (¬ e117 x) → e153 x → False :=
  fun n267 n95 n135 n93 n133 n99 n119 n97 p76 n142 n159 n75 n117 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n270 : ¬ e270 x := fun p270 => c2589 h p76 p153 p270
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let n102 : ¬ e102 x := fun p102 => c959 h p102 p271
  let n269 : ¬ e269 x := fun p269 => c2161 h p269 p271
  let n273 : ¬ e273 x := fun p273 => c2162 h p271 p273
  let p134 : e134 x := Classical.byContradiction fun n134 => c3349 h n133 n135 n95 n93 n269 n267 n134 n99 n119 n97 p76 n142 n159 n75 n117 p153
  let p137 : e137 x := Classical.byContradiction fun n137 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let n94 : ¬ e94 x := fun p94 => c828 h p94 p134
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  let n96 : ¬ e96 x := fun p96 => c888 h p96 p137
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c3352 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e308 x) → (¬ e309 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e137 x) → (¬ e123 x) → (¬ e121 x) → (¬ e307 x) → (¬ e135 x) → (¬ e133 x) → False :=
  fun p316 n308 n309 n177 n175 n173 n137 n123 n121 n307 n135 n133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n161 : ¬ e161 x := fun p161 => c1788 h p161 p316
  let n163 : ¬ e163 x := fun p163 => c1793 h p163 p316
  let n179 : ¬ e179 x := fun p179 => c1931 h p179 p316
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let n310 : ¬ e310 x := fun p310 => c2249 h p310 p316
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3353 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e191 x) → e42 x → (¬ e307 x) → (¬ e135 x) → (¬ e133 x) → (¬ e151 x) → e153 x → False :=
  fun n308 n191 p42 n307 n135 n133 n151 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n309 : ¬ e309 x := fun p309 => c300 h p42 p309
  let n303 : ¬ e303 x := fun p303 => c298 h p42 p303
  let n177 : ¬ e177 x := fun p177 => c292 h p42 p177
  let n175 : ¬ e175 x := fun p175 => c291 h p42 p175
  let n173 : ¬ e173 x := fun p173 => c290 h p42 p173
  let n167 : ¬ e167 x := fun p167 => c289 h p42 p167
  let n165 : ¬ e165 x := fun p165 => c288 h p42 p165
  let n137 : ¬ e137 x := fun p137 => c286 h p42 p137
  let n127 : ¬ e127 x := fun p127 => c283 h p42 p127
  let n125 : ¬ e125 x := fun p125 => c282 h p42 p125
  let n123 : ¬ e123 x := fun p123 => c281 h p42 p123
  let n121 : ¬ e121 x := fun p121 => c279 h p42 p121
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n316 : ¬ e316 x := fun p316 => c3352 h p316 n308 n309 n177 n175 n173 n137 n123 n121 n307 n135 n133
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n179 : ¬ e179 x := fun p179 => c2469 h p42 p179 p304
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3357 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e48 x) → (¬ e45 x) → (¬ e146 x) → (¬ e159 x) → (¬ e75 x) → e153 x → False :=
  fun p135 n48 n45 n146 n159 n75 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n138 : ¬ e138 x := fun p138 => c1374 h p135 p138
  let n140 : ¬ e140 x := fun p140 => c1376 h p135 p140
  let n148 : ¬ e148 x := fun p148 => c1380 h p135 p148
  c26 h n45 n137 n138 n48 n139 n140 n57 n145 n146 n60 n147 n148 n75 n157 n158 n78 n159 n160

theorem c3359 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e99 x) → (¬ e119 x) → (¬ e97 x) → e76 x → (¬ e159 x) → (¬ e117 x) → e153 x → False :=
  fun p93 n99 n119 n97 p76 n159 n117 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n270 : ¬ e270 x := fun p270 => c2589 h p76 p153 p270
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  let n273 : ¬ e273 x := fun p273 => c2561 h p76 p93 p273
  c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280

theorem c3360 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → (¬ e179 x) → (¬ e163 x) → (¬ e161 x) → e95 x → (¬ e135 x) → (¬ e133 x) → (¬ e151 x) → False :=
  fun p13 n179 n163 n161 p95 n135 n133 n151 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n308 : ¬ e308 x := fun p308 => c3158 h p308 p95
  let n309 : ¬ e309 x := fun p309 => c879 h p95 p309
  let n307 : ¬ e307 x := fun p307 => c878 h p95 p307
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n175 : ¬ e175 x := fun p175 => c865 h p95 p175
  let n173 : ¬ e173 x := fun p173 => c863 h p95 p173
  let n137 : ¬ e137 x := fun p137 => c859 h p95 p137
  let n123 : ¬ e123 x := fun p123 => c854 h p95 p123
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n302 : ¬ e302 x := fun p302 => c2323 h p13 p95 p302
  let p191 : e191 x := Classical.byContradiction fun n191 => c3161 h n139 n163 n161 n151 n179 n191 n302 p95
  let n301 : ¬ e301 x := fun p301 => c2047 h p191 p301
  let n310 : ¬ e310 x := fun p310 => c2347 h p13 p191 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3361 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e310 x) → (¬ e312 x) → (¬ e313 x) → (¬ e311 x) → (¬ e301 x) → (¬ e199 x) → (¬ e179 x) → (¬ e163 x) → (¬ e161 x) → (¬ e308 x) → (¬ e309 x) → (¬ e307 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e137 x) → (¬ e123 x) → (¬ e121 x) → (¬ e135 x) → (¬ e133 x) → (¬ e159 x) → e153 x → False :=
  fun n310 n312 n313 n311 n301 n199 n179 n163 n161 n308 n309 n307 n177 n175 n173 n137 n123 n121 n135 n133 n159 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let p302 : e302 x := Classical.byContradiction fun n302 => c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n183 : ¬ e183 x := fun p183 => c2699 h p153 p183 p302
  let n187 : ¬ e187 x := fun p187 => c2701 h p153 p187 p302
  let p181 : e181 x := Classical.byContradiction fun n181 => c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319
  let p185 : e185 x := Classical.byContradiction fun n185 => c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310
  c1935 h p181 p185

theorem c3362 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e13 x) → (¬ e179 x) → (¬ e163 x) → (¬ e161 x) → e95 x → (¬ e135 x) → (¬ e133 x) → e76 x → (¬ e159 x) → e153 x → False :=
  fun p191 n13 n179 n163 n161 p95 n135 n133 p76 n159 p153 =>
  let n308 : ¬ e308 x := fun p308 => c3158 h p308 p95
  let n309 : ¬ e309 x := fun p309 => c879 h p95 p309
  let n307 : ¬ e307 x := fun p307 => c878 h p95 p307
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n175 : ¬ e175 x := fun p175 => c865 h p95 p175
  let n173 : ¬ e173 x := fun p173 => c863 h p95 p173
  let n137 : ¬ e137 x := fun p137 => c859 h p95 p137
  let n123 : ¬ e123 x := fun p123 => c854 h p95 p123
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n301 : ¬ e301 x := fun p301 => c2047 h p191 p301
  let n311 : ¬ e311 x := fun p311 => c2600 h p76 p191 p311
  let n313 : ¬ e313 x := fun p313 => c2601 h p76 p191 p313
  let n312 : ¬ e312 x := fun p312 => c2632 h p95 p191 p312
  let p310 : e310 x := Classical.byContradiction fun n310 => c3361 h n310 n312 n313 n311 n301 n199 n179 n163 n161 n308 n309 n307 n177 n175 n173 n137 n123 n121 n135 n133 n159 p153
  let n10 : ¬ e10 x := fun p10 => c2289 h p10 p191 p310
  let n11 : ¬ e11 x := fun p11 => c2315 h p11 p191 p310
  c2773 h n11 n10 n13

theorem c3363 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e179 x) → (¬ e163 x) → (¬ e161 x) → e95 x → (¬ e135 x) → (¬ e133 x) → (¬ e127 x) → e76 x → (¬ e159 x) → (¬ e151 x) → e153 x → False :=
  fun n179 n163 n161 p95 n135 n133 n127 p76 n159 n151 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n307 : ¬ e307 x := fun p307 => c878 h p95 p307
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n123 : ¬ e123 x := fun p123 => c854 h p95 p123
  let n137 : ¬ e137 x := fun p137 => c859 h p95 p137
  let n173 : ¬ e173 x := fun p173 => c863 h p95 p173
  let n175 : ¬ e175 x := fun p175 => c865 h p95 p175
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n309 : ¬ e309 x := fun p309 => c879 h p95 p309
  let n308 : ¬ e308 x := fun p308 => c3158 h p308 p95
  let n316 : ¬ e316 x := fun p316 => c3352 h p316 n308 n309 n177 n175 n173 n137 n123 n121 n307 n135 n133
  let n303 : ¬ e303 x := fun p303 => c877 h p95 p303
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n13 : ¬ e13 x := fun p13 => c3360 h p13 n179 n163 n161 p95 n135 n133 n151
  let n191 : ¬ e191 x := fun p191 => c3362 h p191 n13 n179 n163 n161 p95 n135 n133 p76 n159 p153
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let p302 : e302 x := Classical.byContradiction fun n302 => c3161 h n139 n163 n161 n151 n179 n191 n302 p95
  c2212 h p302 p304

theorem c3364 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → e95 x → (¬ e135 x) → (¬ e133 x) → (¬ e127 x) → (¬ e151 x) → e153 x → False :=
  fun p179 p95 n135 n133 n127 n151 p153 =>
  let n307 : ¬ e307 x := fun p307 => c878 h p95 p307
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n123 : ¬ e123 x := fun p123 => c854 h p95 p123
  let n137 : ¬ e137 x := fun p137 => c859 h p95 p137
  let n173 : ¬ e173 x := fun p173 => c863 h p95 p173
  let n175 : ¬ e175 x := fun p175 => c865 h p95 p175
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n309 : ¬ e309 x := fun p309 => c879 h p95 p309
  let n308 : ¬ e308 x := fun p308 => c3158 h p308 p95
  let n316 : ¬ e316 x := fun p316 => c3352 h p316 n308 n309 n177 n175 n173 n137 n123 n121 n307 n135 n133
  let n303 : ¬ e303 x := fun p303 => c877 h p95 p303
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n191 : ¬ e191 x := fun p191 => c1915 h p179 p191
  let n304 : ¬ e304 x := fun p304 => c2627 h p95 p179 p304
  c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125

theorem c3365 {x : ℕ → ℤ} (h : OddEvenBad x) : e163 x → (¬ e316 x) → (¬ e308 x) → (¬ e307 x) → (¬ e303 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e125 x) → (¬ e135 x) → (¬ e133 x) → (¬ e127 x) → (¬ e151 x) → e153 x → False :=
  fun p163 n316 n308 n307 n303 n175 n173 n167 n165 n125 n135 n133 n127 n151 p153 =>
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n191 : ¬ e191 x := fun p191 => c1790 h p163 p191
  let n304 : ¬ e304 x := fun p304 => c1791 h p163 p304
  c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125

theorem c3369 {x : ℕ → ℤ} (h : OddEvenBad x) : e133 x → (¬ e99 x) → (¬ e119 x) → (¬ e97 x) → e76 x → (¬ e159 x) → (¬ e117 x) → e153 x → False :=
  fun p133 n99 n119 n97 p76 n159 n117 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n270 : ¬ e270 x := fun p270 => c2589 h p76 p153 p270
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n273 : ¬ e273 x := fun p273 => c2578 h p76 p133 p273
  c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280

theorem c3372 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e121 x) → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e308 x) → (¬ e137 x) → e99 x → False :=
  fun p316 n121 n307 n173 n175 n308 n137 p99 =>
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n123 : ¬ e123 x := fun p123 => c912 h p99 p123
  let n177 : ¬ e177 x := fun p177 => c1912 h p177 p316
  let n309 : ¬ e309 x := fun p309 => c2247 h p309 p316
  c3352 h p316 n308 n309 n177 n175 n173 n137 n123 n121 n307 n135 n133

theorem c3373 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e42 x) → (¬ e95 x) → (¬ e93 x) → (¬ e119 x) → e76 x → (¬ e117 x) → e153 x → False :=
  fun p303 n42 n95 n93 n119 p76 n117 p153 =>
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n39 : ¬ e39 x := fun p39 => c207 h p39 p303
  let n94 : ¬ e94 x := fun p94 => c840 h p94 p303
  let n96 : ¬ e96 x := fun p96 => c901 h p96 p303
  let n102 : ¬ e102 x := fun p102 => c963 h p102 p303
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c3374 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e42 x) → (¬ e135 x) → (¬ e133 x) → (¬ e95 x) → (¬ e93 x) → (¬ e119 x) → e76 x → (¬ e142 x) → (¬ e159 x) → (¬ e75 x) → (¬ e117 x) → e153 x → False :=
  fun p125 n42 n135 n133 n95 n93 n119 p76 n142 n159 n75 n117 p153 =>
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n39 : ¬ e39 x := fun p39 => c191 h p39 p125
  let n96 : ¬ e96 x := fun p96 => c884 h p96 p125
  let n136 : ¬ e136 x := fun p136 => c1247 h p125 p136
  let n102 : ¬ e102 x := fun p102 => c2569 h p76 p102 p125
  let p134 : e134 x := Classical.byContradiction fun n134 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c828 h p94 p134

theorem c3375 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → e304 x → (¬ e121 x) → (¬ e42 x) → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e179 x) → (¬ e163 x) → (¬ e161 x) → (¬ e308 x) → (¬ e137 x) → (¬ e135 x) → (¬ e133 x) → (¬ e123 x) → (¬ e95 x) → (¬ e93 x) → (¬ e119 x) → e76 x → (¬ e142 x) → (¬ e159 x) → (¬ e75 x) → (¬ e117 x) → e153 x → False :=
  fun p94 p304 n121 n42 n307 n173 n175 n179 n163 n161 n308 n137 n135 n133 n123 n95 n93 n119 p76 n142 n159 n75 n117 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let n309 : ¬ e309 x := fun p309 => c842 h p94 p309
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let p177 : e177 x := Classical.byContradiction fun n177 => c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310
  let n136 : ¬ e136 x := fun p136 => c2584 h p76 p136 p271
  let n39 : ¬ e39 x := fun p39 => c198 h p39 p177
  c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158

theorem c3376 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e94 x) → (¬ e42 x) → (¬ e95 x) → (¬ e93 x) → (¬ e119 x) → e76 x → e153 x → False :=
  fun p309 n94 n42 n95 n93 n119 p76 p153 =>
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n96 : ¬ e96 x := fun p96 => c903 h p96 p309
  c3121 h p309 n42 n120 n95 n93 n96 n119 p76 n104 n94

theorem c3377 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e135 x) → (¬ e133 x) → (¬ e95 x) → (¬ e93 x) → (¬ e119 x) → (¬ e268 x) → (¬ e159 x) → (¬ e117 x) → e153 x → False :=
  fun p102 n135 n133 n95 n93 n119 n268 n159 n117 p153 =>
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280

theorem c3378 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e309 x) → (¬ e125 x) → (¬ e303 x) → (¬ e316 x) → (¬ e121 x) → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e191 x) → (¬ e179 x) → (¬ e163 x) → (¬ e161 x) → (¬ e308 x) → (¬ e137 x) → (¬ e135 x) → (¬ e133 x) → (¬ e127 x) → (¬ e123 x) → (¬ e111 x) → (¬ e119 x) → e76 x → (¬ e66 x) → (¬ e151 x) → (¬ e75 x) → (¬ e109 x) → (¬ e117 x) → e153 x → (¬ e63 x) → False :=
  fun p39 n309 n125 n303 n316 n121 n307 n173 n175 n191 n179 n163 n161 n308 n137 n135 n133 n127 n123 n111 n119 p76 n66 n151 n75 n109 n117 p153 n63 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n116 : ¬ e116 x := fun p116 => c1134 h p116 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n177 : ¬ e177 x := fun p177 => c198 h p39 p177
  let n114 : ¬ e114 x := fun p114 => c2444 h p39 p76 p114
  let p112 : e112 x := Classical.byContradiction fun n112 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let n167 : ¬ e167 x := fun p167 => c1083 h p112 p167
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3379 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e94 x) → (¬ e125 x) → (¬ e316 x) → (¬ e121 x) → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e191 x) → (¬ e179 x) → (¬ e163 x) → (¬ e161 x) → (¬ e308 x) → (¬ e137 x) → (¬ e102 x) → (¬ e135 x) → (¬ e133 x) → (¬ e127 x) → (¬ e123 x) → (¬ e111 x) → (¬ e95 x) → (¬ e93 x) → (¬ e119 x) → e76 x → (¬ e66 x) → (¬ e151 x) → (¬ e75 x) → (¬ e109 x) → (¬ e117 x) → e153 x → (¬ e63 x) → False :=
  fun n94 n125 n316 n121 n307 n173 n175 n191 n179 n163 n161 n308 n137 n102 n135 n133 n127 n123 n111 n95 n93 n119 p76 n66 n151 n75 n109 n117 p153 n63 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n42 : ¬ e42 x := fun p42 => c3353 h n308 n191 p42 n307 n135 n133 n151 p153
  let n303 : ¬ e303 x := fun p303 => c3373 h p303 n42 n95 n93 n119 p76 n117 p153
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n309 : ¬ e309 x := fun p309 => c3376 h p309 n94 n42 n95 n93 n119 p76 p153
  let n39 : ¬ e39 x := fun p39 => c3378 h p39 n309 n125 n303 n316 n121 n307 n173 n175 n191 n179 n163 n161 n308 n137 n135 n133 n127 n123 n111 n119 p76 n66 n151 n75 n109 n117 p153 n63
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n165 : ¬ e165 x := fun p165 => c890 h p96 p165
  let n167 : ¬ e167 x := fun p167 => c891 h p96 p167
  let n177 : ¬ e177 x := fun p177 => c894 h p96 p177
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3381 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e95 x) → (¬ e93 x) → (¬ e119 x) → e76 x → e153 x → False :=
  fun p307 n95 n93 n119 p76 p153 =>
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n42 : ¬ e42 x := fun p42 => c299 h p42 p307
  let n94 : ¬ e94 x := fun p94 => c841 h p94 p307
  let n96 : ¬ e96 x := fun p96 => c902 h p96 p307
  c3124 h p307 n42 n120 n96 n95 n93 n119 p76 n104 n94

theorem c3382 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e42 x) → (¬ e135 x) → (¬ e133 x) → (¬ e95 x) → (¬ e93 x) → (¬ e119 x) → e76 x → (¬ e142 x) → (¬ e159 x) → (¬ e75 x) → (¬ e117 x) → e153 x → False :=
  fun p173 n42 n135 n133 n95 n93 n119 p76 n142 n159 n75 n117 p153 =>
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n102 : ¬ e102 x := fun p102 => c3377 h p102 n135 n133 n95 n93 n119 n268 n159 n117 p153
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n39 : ¬ e39 x := fun p39 => c197 h p39 p173
  let n96 : ¬ e96 x := fun p96 => c892 h p96 p173
  let n136 : ¬ e136 x := fun p136 => c1436 h p136 p173
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let p134 : e134 x := Classical.byContradiction fun n134 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  c828 h p94 p134

theorem c3384 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → (¬ e63 x) → (¬ e142 x) → e191 x → (¬ e159 x) → (¬ e42 x) → e99 x → (¬ e119 x) → e76 x → e153 x → False :=
  fun p94 n63 n142 p191 n159 n42 p99 n119 p76 p153 =>
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n111 : ¬ e111 x := fun p111 => c911 h p99 p111
  let n109 : ¬ e109 x := fun p109 => c910 h p99 p109
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n116 : ¬ e116 x := fun p116 => c1134 h p116 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n110 : ¬ e110 x := fun p110 => c825 h p94 p110
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let p114 : e114 x := Classical.byContradiction fun n114 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let n39 : ¬ e39 x := fun p39 => c2444 h p39 p76 p114
  let n136 : ¬ e136 x := fun p136 => c2584 h p76 p136 p271
  c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158

theorem c3385 {x : ℕ → ℤ} (h : OddEvenBad x) : e96 x → (¬ e125 x) → e191 x → (¬ e151 x) → e99 x → (¬ e268 x) → False :=
  fun p96 n125 p191 n151 p99 n268 =>
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n127 : ¬ e127 x := fun p127 => c913 h p99 p127
  let n111 : ¬ e111 x := fun p111 => c911 h p99 p111
  let n109 : ¬ e109 x := fun p109 => c910 h p99 p109
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n87 : ¬ e87 x := fun p87 => c775 h p87 p99
  let n85 : ¬ e85 x := fun p85 => c769 h p85 p96
  let n263 : ¬ e263 x := fun p263 => c898 h p96 p263
  let n267 : ¬ e267 x := fun p267 => c899 h p96 p267
  let n275 : ¬ e275 x := fun p275 => c900 h p96 p275
  let n264 : ¬ e264 x := fun p264 => c2634 h p96 p191 p264
  c3043 h n275 n264 n85 n87 n127 n125 n93 n133 n276 n95 n135 n263 n109 n267 n151 n111 n268

theorem c3386 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e96 x) → (¬ e142 x) → e191 x → (¬ e159 x) → (¬ e42 x) → e99 x → (¬ e119 x) → e76 x → e153 x → False :=
  fun n63 n96 n142 p191 n159 n42 p99 n119 p76 p153 =>
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n102 : ¬ e102 x := fun p102 => c3377 h p102 n135 n133 n95 n93 n119 n268 n159 n117 p153
  let n111 : ¬ e111 x := fun p111 => c911 h p99 p111
  let n109 : ¬ e109 x := fun p109 => c910 h p99 p109
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n116 : ¬ e116 x := fun p116 => c1134 h p116 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n94 : ¬ e94 x := fun p94 => c3384 h p94 n63 n142 p191 n159 n42 p99 n119 p76 p153
  let p39 : e39 x := Classical.byContradiction fun n39 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n114 : ¬ e114 x := fun p114 => c2444 h p39 p76 p114
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c3387 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e142 x) → e191 x → (¬ e151 x) → (¬ e159 x) → (¬ e42 x) → e99 x → (¬ e119 x) → e76 x → e153 x → False :=
  fun n142 p191 n151 n159 n42 p99 n119 p76 p153 =>
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n102 : ¬ e102 x := fun p102 => c3377 h p102 n135 n133 n95 n93 n119 n268 n159 n117 p153
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n125 : ¬ e125 x := fun p125 => c3374 h p125 n42 n135 n133 n95 n93 n119 p76 n142 n159 n75 n117 p153
  let n96 : ¬ e96 x := fun p96 => c3385 h p96 n125 p191 n151 p99 n268
  let p63 : e63 x := Classical.byContradiction fun n63 => c3386 h n63 n96 n142 p191 n159 n42 p99 n119 p76 p153
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let p136 : e136 x := Classical.byContradiction fun n136 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  c2584 h p76 p136 p271

theorem c3388 {x : ℕ → ℤ} (h : OddEvenBad x) : e267 x → (¬ e102 x) → (¬ e42 x) → e99 x → (¬ e119 x) → e76 x → e153 x → False :=
  fun p267 n102 n42 p99 n119 p76 p153 =>
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n39 : ¬ e39 x := fun p39 => c206 h p39 p267
  let n94 : ¬ e94 x := fun p94 => c836 h p94 p267
  let n96 : ¬ e96 x := fun p96 => c899 h p96 p267
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c3389 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → e96 x → (¬ e309 x) → (¬ e191 x) → (¬ e173 x) → (¬ e151 x) → (¬ e125 x) → (¬ e303 x) → (¬ e307 x) → e99 x → e153 x → False :=
  fun n308 p96 n309 n191 n173 n151 n125 n303 n307 p99 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n177 : ¬ e177 x := fun p177 => c894 h p96 p177
  let n175 : ¬ e175 x := fun p175 => c893 h p96 p175
  let n167 : ¬ e167 x := fun p167 => c891 h p96 p167
  let n165 : ¬ e165 x := fun p165 => c890 h p96 p165
  let n137 : ¬ e137 x := fun p137 => c888 h p96 p137
  let n121 : ¬ e121 x := fun p121 => c882 h p96 p121
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n127 : ¬ e127 x := fun p127 => c913 h p99 p127
  let n123 : ¬ e123 x := fun p123 => c912 h p99 p123
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n316 : ¬ e316 x := fun p316 => c3372 h p316 n121 n307 n173 n175 n308 n137 p99
  let n163 : ¬ e163 x := fun p163 => c3365 h p163 n316 n308 n307 n303 n175 n173 n167 n165 n125 n135 n133 n127 n151 p153
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n179 : ¬ e179 x := fun p179 => c2633 h p96 p179 p304
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3390 {x : ℕ → ℤ} (h : OddEvenBad x) : e96 x → (¬ e309 x) → (¬ e191 x) → (¬ e173 x) → (¬ e151 x) → (¬ e125 x) → (¬ e287 x) → (¬ e267 x) → (¬ e303 x) → (¬ e307 x) → e99 x → (¬ e268 x) → e153 x → False :=
  fun p96 n309 n191 n173 n151 n125 n287 n267 n303 n307 p99 n268 p153 =>
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n127 : ¬ e127 x := fun p127 => c913 h p99 p127
  let n111 : ¬ e111 x := fun p111 => c911 h p99 p111
  let n109 : ¬ e109 x := fun p109 => c910 h p99 p109
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n87 : ¬ e87 x := fun p87 => c775 h p87 p99
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n85 : ¬ e85 x := fun p85 => c769 h p85 p96
  let n165 : ¬ e165 x := fun p165 => c890 h p96 p165
  let n167 : ¬ e167 x := fun p167 => c891 h p96 p167
  let n175 : ¬ e175 x := fun p175 => c893 h p96 p175
  let p308 : e308 x := Classical.byContradiction fun n308 => c3389 h n308 p96 n309 n191 n173 n151 n125 n303 n307 p99 p153
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n13 : ¬ e13 x := fun p13 => c2325 h p13 p99 p308
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  c2999 h n13 p296 p308 n109 n111 n127 n125 n267 n268 n133 n135 n93 n95

theorem c3391 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → (¬ e175 x) → (¬ e167 x) → (¬ e165 x) → (¬ e85 x) → (¬ e191 x) → (¬ e173 x) → (¬ e125 x) → (¬ e287 x) → (¬ e267 x) → e99 x → (¬ e268 x) → (¬ e189 x) → False :=
  fun p308 n175 n167 n165 n85 n191 n173 n125 n287 n267 p99 n268 n189 =>
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n127 : ¬ e127 x := fun p127 => c913 h p99 p127
  let n111 : ¬ e111 x := fun p111 => c911 h p99 p111
  let n109 : ¬ e109 x := fun p109 => c910 h p99 p109
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n87 : ¬ e87 x := fun p87 => c775 h p87 p99
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n13 : ¬ e13 x := fun p13 => c2325 h p13 p99 p308
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  c2999 h n13 p296 p308 n109 n111 n127 n125 n267 n268 n133 n135 n93 n95

theorem c3392 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e94 x) → (¬ e159 x) → (¬ e42 x) → e99 x → (¬ e119 x) → e76 x → e153 x → False :=
  fun n94 n159 n42 p99 n119 p76 p153 =>
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n102 : ¬ e102 x := fun p102 => c3377 h p102 n135 n133 n95 n93 n119 n268 n159 n117 p153
  let n267 : ¬ e267 x := fun p267 => c3388 h p267 n102 n42 p99 n119 p76 p153
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let n151 : ¬ e151 x := fun p151 => c2587 h p76 p151 p271
  let n142 : ¬ e142 x := fun p142 => c1559 h p142 p271
  let n191 : ¬ e191 x := fun p191 => c3387 h n142 p191 n151 n159 n42 p99 n119 p76 p153
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n173 : ¬ e173 x := fun p173 => c3382 h p173 n42 n135 n133 n95 n93 n119 p76 n142 n159 n75 n117 p153
  let n125 : ¬ e125 x := fun p125 => c3374 h p125 n42 n135 n133 n95 n93 n119 p76 n142 n159 n75 n117 p153
  let n287 : ¬ e287 x := fun p287 => c2163 h p271 p287
  let n303 : ¬ e303 x := fun p303 => c3373 h p303 n42 n95 n93 n119 p76 n117 p153
  let n307 : ¬ e307 x := fun p307 => c3381 h p307 n95 n93 n119 p76 p153
  let n127 : ¬ e127 x := fun p127 => c913 h p99 p127
  let n123 : ¬ e123 x := fun p123 => c912 h p99 p123
  let n111 : ¬ e111 x := fun p111 => c911 h p99 p111
  let n109 : ¬ e109 x := fun p109 => c910 h p99 p109
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n116 : ¬ e116 x := fun p116 => c1134 h p116 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n309 : ¬ e309 x := fun p309 => c3376 h p309 n94 n42 n95 n93 n119 p76 p153
  let n96 : ¬ e96 x := fun p96 => c3390 h p96 n309 n191 n173 n151 n125 n287 n267 n303 n307 p99 n268 p153
  let p39 : e39 x := Classical.byContradiction fun n39 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n63 : ¬ e63 x := fun p63 => c178 h p39 p63
  let n66 : ¬ e66 x := fun p66 => c181 h p39 p66
  let n85 : ¬ e85 x := fun p85 => c182 h p39 p85
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n121 : ¬ e121 x := fun p121 => c190 h p39 p121
  let n137 : ¬ e137 x := fun p137 => c193 h p39 p137
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n114 : ¬ e114 x := fun p114 => c2444 h p39 p76 p114
  let p112 : e112 x := Classical.byContradiction fun n112 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let n167 : ¬ e167 x := fun p167 => c1083 h p112 p167
  let n175 : ¬ e175 x := fun p175 => c1084 h p112 p175
  let n308 : ¬ e308 x := fun p308 => c3391 h p308 n175 n167 n165 n85 n191 n173 n125 n287 n267 p99 n268 n189
  let n316 : ¬ e316 x := fun p316 => c3372 h p316 n121 n307 n173 n175 n308 n137 p99
  let n163 : ¬ e163 x := fun p163 => c3365 h p163 n316 n308 n307 n303 n175 n173 n167 n165 n125 n135 n133 n127 n151 p153
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n179 : ¬ e179 x := fun p179 => c2449 h p39 p179 p304
  c3379 h n94 n125 n316 n121 n307 n173 n175 n191 n179 n163 n161 n308 n137 n102 n135 n133 n127 n123 n111 n95 n93 n119 p76 n66 n151 n75 n109 n117 p153 n63

theorem c3393 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e159 x) → (¬ e42 x) → e99 x → (¬ e119 x) → e76 x → e153 x → False :=
  fun n159 n42 p99 n119 p76 p153 =>
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n303 : ¬ e303 x := fun p303 => c3373 h p303 n42 n95 n93 n119 p76 n117 p153
  let n307 : ¬ e307 x := fun p307 => c3381 h p307 n95 n93 n119 p76 p153
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n127 : ¬ e127 x := fun p127 => c913 h p99 p127
  let n123 : ¬ e123 x := fun p123 => c912 h p99 p123
  let n111 : ¬ e111 x := fun p111 => c911 h p99 p111
  let n109 : ¬ e109 x := fun p109 => c910 h p99 p109
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n116 : ¬ e116 x := fun p116 => c1134 h p116 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n102 : ¬ e102 x := fun p102 => c3377 h p102 n135 n133 n95 n93 n119 n268 n159 n117 p153
  let n267 : ¬ e267 x := fun p267 => c3388 h p267 n102 n42 p99 n119 p76 p153
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let n142 : ¬ e142 x := fun p142 => c1559 h p142 p271
  let n287 : ¬ e287 x := fun p287 => c2163 h p271 p287
  let n136 : ¬ e136 x := fun p136 => c2584 h p76 p136 p271
  let n125 : ¬ e125 x := fun p125 => c3374 h p125 n42 n135 n133 n95 n93 n119 p76 n142 n159 n75 n117 p153
  let n151 : ¬ e151 x := fun p151 => c2587 h p76 p151 p271
  let n173 : ¬ e173 x := fun p173 => c3382 h p173 n42 n135 n133 n95 n93 n119 p76 n142 n159 n75 n117 p153
  let n191 : ¬ e191 x := fun p191 => c3387 h n142 p191 n151 n159 n42 p99 n119 p76 p153
  let p94 : e94 x := Classical.byContradiction fun n94 => c3392 h n94 n159 n42 p99 n119 p76 p153
  let n66 : ¬ e66 x := fun p66 => c566 h p66 p94
  let n110 : ¬ e110 x := fun p110 => c825 h p94 p110
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let p39 : e39 x := Classical.byContradiction fun n39 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let n63 : ¬ e63 x := fun p63 => c178 h p39 p63
  let n85 : ¬ e85 x := fun p85 => c182 h p39 p85
  let n121 : ¬ e121 x := fun p121 => c190 h p39 p121
  let n137 : ¬ e137 x := fun p137 => c193 h p39 p137
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n114 : ¬ e114 x := fun p114 => c2444 h p39 p76 p114
  let p112 : e112 x := Classical.byContradiction fun n112 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let n167 : ¬ e167 x := fun p167 => c1083 h p112 p167
  let n175 : ¬ e175 x := fun p175 => c1084 h p112 p175
  let n308 : ¬ e308 x := fun p308 => c3391 h p308 n175 n167 n165 n85 n191 n173 n125 n287 n267 p99 n268 n189
  let n316 : ¬ e316 x := fun p316 => c3372 h p316 n121 n307 n173 n175 n308 n137 p99
  let n163 : ¬ e163 x := fun p163 => c3365 h p163 n316 n308 n307 n303 n175 n173 n167 n165 n125 n135 n133 n127 n151 p153
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n179 : ¬ e179 x := fun p179 => c2449 h p39 p179 p304
  c3375 h p94 p304 n121 n42 n307 n173 n175 n179 n163 n161 n308 n137 n135 n133 n123 n95 n93 n119 p76 n142 n159 n75 n117 p153

theorem c3396 {x : ℕ → ℤ} (h : OddEvenBad x) : e267 x → (¬ e42 x) → e99 x → (¬ e119 x) → e76 x → e153 x → False :=
  fun p267 n42 p99 n119 p76 p153 =>
  let n102 : ¬ e102 x := fun p102 => c957 h p102 p267
  c3388 h p267 n102 n42 p99 n119 p76 p153

theorem c3397 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → (¬ e267 x) → (¬ e191 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e125 x) → e99 x → (¬ e268 x) → (¬ e189 x) → False :=
  fun p308 n267 n191 n175 n173 n167 n165 n125 p99 n268 n189 =>
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  c3391 h p308 n175 n167 n165 n85 n191 n173 n125 n287 n267 p99 n268 n189

theorem c3398 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e42 x) → e99 x → (¬ e119 x) → e76 x → e153 x → False :=
  fun n42 p99 n119 p76 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n307 : ¬ e307 x := fun p307 => c3381 h p307 n95 n93 n119 p76 p153
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n127 : ¬ e127 x := fun p127 => c913 h p99 p127
  let n123 : ¬ e123 x := fun p123 => c912 h p99 p123
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n303 : ¬ e303 x := fun p303 => c3373 h p303 n42 n95 n93 n119 p76 n117 p153
  let p159 : e159 x := Classical.byContradiction fun n159 => c3393 h n159 n42 p99 n119 p76 p153
  let n121 : ¬ e121 x := fun p121 => c1200 h p121 p159
  let n125 : ¬ e125 x := fun p125 => c1255 h p125 p159
  let n137 : ¬ e137 x := fun p137 => c1450 h p137 p159
  let n151 : ¬ e151 x := fun p151 => c1646 h p151 p159
  let n165 : ¬ e165 x := fun p165 => c1761 h p159 p165
  let n167 : ¬ e167 x := fun p167 => c1762 h p159 p167
  let n173 : ¬ e173 x := fun p173 => c1763 h p159 p173
  let n175 : ¬ e175 x := fun p175 => c1764 h p159 p175
  let n177 : ¬ e177 x := fun p177 => c1765 h p159 p177
  let n179 : ¬ e179 x := fun p179 => c1766 h p159 p179
  let n191 : ¬ e191 x := fun p191 => c1769 h p159 p191
  let n309 : ¬ e309 x := fun p309 => c1772 h p159 p309
  let n267 : ¬ e267 x := fun p267 => c3396 h p267 n42 p99 n119 p76 p153
  let n308 : ¬ e308 x := fun p308 => c3397 h p308 n267 n191 n175 n173 n167 n165 n125 p99 n268 n189
  let n316 : ¬ e316 x := fun p316 => c3372 h p316 n121 n307 n173 n175 n308 n137 p99
  let n163 : ¬ e163 x := fun p163 => c3365 h p163 n316 n308 n307 n303 n175 n173 n167 n165 n125 n135 n133 n127 n151 p153
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3399 {x : ℕ → ℤ} (h : OddEvenBad x) : e99 x → (¬ e119 x) → e76 x → e153 x → False :=
  fun p99 n119 p76 p153 =>
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n62 : ¬ e62 x := fun p62 => c541 h p62 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n87 : ¬ e87 x := fun p87 => c775 h p87 p99
  let n93 : ¬ e93 x := fun p93 => c790 h p93 p99
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n109 : ¬ e109 x := fun p109 => c910 h p99 p109
  let n111 : ¬ e111 x := fun p111 => c911 h p99 p111
  let n133 : ¬ e133 x := fun p133 => c914 h p99 p133
  let n135 : ¬ e135 x := fun p135 => c915 h p99 p135
  let n307 : ¬ e307 x := fun p307 => c3381 h p307 n95 n93 n119 p76 p153
  let p42 : e42 x := Classical.byContradiction fun n42 => c3398 h n42 p99 n119 p76 p153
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
  let n125 : ¬ e125 x := fun p125 => c282 h p42 p125
  let n165 : ¬ e165 x := fun p165 => c288 h p42 p165
  let n167 : ¬ e167 x := fun p167 => c289 h p42 p167
  let n173 : ¬ e173 x := fun p173 => c290 h p42 p173
  let n175 : ¬ e175 x := fun p175 => c291 h p42 p175
  let n53 : ¬ e53 x := fun p53 => c2462 h p42 p53 p76
  let n59 : ¬ e59 x := fun p59 => c2463 h p42 p59 p76
  let n71 : ¬ e71 x := fun p71 => c2464 h p42 p71 p76
  let p26 : e26 x := Classical.byContradiction fun n26 => c3018 h n21 n23 n60 n22 n62 n24 n25 n26 n52 n53 n54 n55 n56 n57 n58 n59 n61
  let n32 : ¬ e32 x := fun p32 => c109 h p26 p32
  let p74 : e74 x := Classical.byContradiction fun n74 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n151 : ¬ e151 x := fun p151 => c681 h p74 p151
  let n191 : ¬ e191 x := fun p191 => c683 h p74 p191
  let p308 : e308 x := Classical.byContradiction fun n308 => c3353 h n308 n191 p42 n307 n135 n133 n151 p153
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n13 : ¬ e13 x := fun p13 => c2325 h p13 p99 p308
  let p267 : e267 x := Classical.byContradiction fun n267 => c3397 h p308 n267 n191 n175 n173 n167 n165 n125 p99 n268 n189
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n10 : ¬ e10 x := fun p10 => c2291 h p10 p267 p308
  let n11 : ¬ e11 x := fun p11 => c2858 h p11 p296 n85 n87 p308
  c2773 h n11 n10 n13

theorem c3400 {x : ℕ → ℤ} (h : OddEvenBad x) : e267 x → e308 x → (¬ e191 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e109 x) → (¬ e97 x) → (¬ e95 x) → (¬ e93 x) → (¬ e87 x) → (¬ e85 x) → (¬ e99 x) → (¬ e189 x) → False :=
  fun p267 p308 n191 n177 n175 n173 n167 n165 n109 n97 n95 n93 n87 n85 n99 n189 =>
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n111 : ¬ e111 x := fun p111 => c1071 h p111 p267
  let n10 : ¬ e10 x := fun p10 => c2291 h p10 p267 p308
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n179 : ¬ e179 x := fun p179 => c1930 h p179 p296
  let n290 : ¬ e290 x := fun p290 => c2193 h p290 p296
  let n11 : ¬ e11 x := fun p11 => c2858 h p11 p296 n85 n87 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290

theorem c3401 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → e308 x → (¬ e191 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e135 x) → (¬ e133 x) → (¬ e127 x) → (¬ e125 x) → (¬ e109 x) → (¬ e97 x) → (¬ e95 x) → (¬ e93 x) → (¬ e87 x) → (¬ e85 x) → (¬ e99 x) → (¬ e268 x) → (¬ e189 x) → False :=
  fun n111 p308 n191 n177 n175 n173 n167 n165 n135 n133 n127 n125 n109 n97 n95 n93 n87 n85 n99 n268 n189 =>
  let n267 : ¬ e267 x := fun p267 => c3400 h p267 p308 n191 n177 n175 n173 n167 n165 n109 n97 n95 n93 n87 n85 n99 n189
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n179 : ¬ e179 x := fun p179 => c1930 h p179 p296
  let n290 : ¬ e290 x := fun p290 => c2193 h p290 p296
  let p13 : e13 x := Classical.byContradiction fun n13 => c2999 h n13 p296 p308 n109 n111 n127 n125 n267 n268 n133 n135 n93 n95
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290

theorem c3402 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → (¬ e99 x) → e76 x → e153 x → False :=
  fun p42 n99 p76 p153 =>
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n62 : ¬ e62 x := fun p62 => c541 h p62 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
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
  let n125 : ¬ e125 x := fun p125 => c282 h p42 p125
  let n127 : ¬ e127 x := fun p127 => c283 h p42 p127
  let n133 : ¬ e133 x := fun p133 => c284 h p42 p133
  let n135 : ¬ e135 x := fun p135 => c285 h p42 p135
  let n165 : ¬ e165 x := fun p165 => c288 h p42 p165
  let n167 : ¬ e167 x := fun p167 => c289 h p42 p167
  let n173 : ¬ e173 x := fun p173 => c290 h p42 p173
  let n175 : ¬ e175 x := fun p175 => c291 h p42 p175
  let n177 : ¬ e177 x := fun p177 => c292 h p42 p177
  let n307 : ¬ e307 x := fun p307 => c299 h p42 p307
  let n53 : ¬ e53 x := fun p53 => c2462 h p42 p53 p76
  let n59 : ¬ e59 x := fun p59 => c2463 h p42 p59 p76
  let n71 : ¬ e71 x := fun p71 => c2464 h p42 p71 p76
  let p26 : e26 x := Classical.byContradiction fun n26 => c3018 h n21 n23 n60 n22 n62 n24 n25 n26 n52 n53 n54 n55 n56 n57 n58 n59 n61
  let n32 : ¬ e32 x := fun p32 => c109 h p26 p32
  let p74 : e74 x := Classical.byContradiction fun n74 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n151 : ¬ e151 x := fun p151 => c681 h p74 p151
  let n191 : ¬ e191 x := fun p191 => c683 h p74 p191
  let p308 : e308 x := Classical.byContradiction fun n308 => c3353 h n308 n191 p42 n307 n135 n133 n151 p153
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n285 : ¬ e285 x := fun p285 => c2181 h p285 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let p111 : e111 x := Classical.byContradiction fun n111 => c3401 h n111 p308 n191 n177 n175 n173 n167 n165 n135 n133 n127 n125 n109 n97 n95 n93 n87 n85 n99 n268 n189
  let n81 : ¬ e81 x := fun p81 => c761 h p81 p111
  let n83 : ¬ e83 x := fun p83 => c765 h p83 p111
  let n89 : ¬ e89 x := fun p89 => c782 h p89 p111
  let n91 : ¬ e91 x := fun p91 => c783 h p91 p111
  let n171 : ¬ e171 x := fun p171 => c1062 h p111 p171
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let p290 : e290 x := Classical.byContradiction fun n290 => c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290
  let p286 : e286 x := Classical.byContradiction fun n286 => c66 h n81 n161 n281 n83 n163 n282 n85 n165 n283 n87 n167 n284 n89 n169 n285 n91 n171 n286
  c2182 h p286 p290

theorem c3403 {x : ℕ → ℤ} (h : OddEvenBad x) : e111 x → (¬ e93 x) → e308 x → (¬ e99 x) → False :=
  fun p111 n93 p308 n99 =>
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n285 : ¬ e285 x := fun p285 => c2181 h p285 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n173 : ¬ e173 x := fun p173 => c1864 h p173 p308
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n81 : ¬ e81 x := fun p81 => c761 h p81 p111
  let n83 : ¬ e83 x := fun p83 => c765 h p83 p111
  let n89 : ¬ e89 x := fun p89 => c782 h p89 p111
  let n91 : ¬ e91 x := fun p91 => c783 h p91 p111
  let n97 : ¬ e97 x := fun p97 => c906 h p97 p111
  let n171 : ¬ e171 x := fun p171 => c1062 h p111 p171
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let p290 : e290 x := Classical.byContradiction fun n290 => c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290
  let p286 : e286 x := Classical.byContradiction fun n286 => c66 h n81 n161 n281 n83 n163 n282 n85 n165 n283 n87 n167 n284 n89 n169 n285 n91 n171 n286
  c2182 h p286 p290

theorem c3404 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → (¬ e267 x) → (¬ e264 x) → (¬ e276 x) → (¬ e111 x) → (¬ e93 x) → (¬ e151 x) → (¬ e133 x) → (¬ e135 x) → e308 x → (¬ e268 x) → False :=
  fun p10 n267 n264 n276 n111 n93 n151 n133 n135 p308 n268 =>
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n109 : ¬ e109 x := fun p109 => c3067 h p109 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n263 : ¬ e263 x := fun p263 => c2290 h p10 p263 p308
  let n127 : ¬ e127 x := fun p127 => c2280 h p10 p127 p308
  let n275 : ¬ e275 x := fun p275 => c2292 h p10 p275 p308
  let n125 : ¬ e125 x := fun p125 => c2279 h p10 p125 p308
  c3043 h n275 n264 n85 n87 n127 n125 n93 n133 n276 n95 n135 n263 n109 n267 n151 n111 n268

theorem c3405 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e97 x) → (¬ e93 x) → (¬ e151 x) → (¬ e133 x) → (¬ e135 x) → e308 x → (¬ e191 x) → (¬ e99 x) → (¬ e268 x) → (¬ e189 x) → False :=
  fun n97 n93 n151 n133 n135 p308 n191 n99 n268 n189 =>
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n109 : ¬ e109 x := fun p109 => c3067 h p109 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n173 : ¬ e173 x := fun p173 => c1864 h p173 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n111 : ¬ e111 x := fun p111 => c3403 h p111 n93 p308 n99
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n11 : ¬ e11 x := fun p11 => c2858 h p11 p296 n85 n87 p308
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n290 : ¬ e290 x := fun p290 => c2193 h p290 p296
  let n276 : ¬ e276 x := fun p276 => c2169 h p276 p296
  let n179 : ¬ e179 x := fun p179 => c1930 h p179 p296
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n267 : ¬ e267 x := fun p267 => c3400 h p267 p308 n191 n177 n175 n173 n167 n165 n109 n97 n95 n93 n87 n85 n99 n189
  let n10 : ¬ e10 x := fun p10 => c3404 h p10 n267 n264 n276 n111 n93 n151 n133 n135 p308 n268
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290

theorem c3406 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e151 x) → (¬ e133 x) → (¬ e135 x) → e308 x → (¬ e191 x) → (¬ e99 x) → (¬ e268 x) → (¬ e189 x) → False :=
  fun n93 n151 n133 n135 p308 n191 n99 n268 n189 =>
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n109 : ¬ e109 x := fun p109 => c3067 h p109 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n173 : ¬ e173 x := fun p173 => c1864 h p173 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n111 : ¬ e111 x := fun p111 => c3403 h p111 n93 p308 n99
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n276 : ¬ e276 x := fun p276 => c2169 h p276 p296
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n11 : ¬ e11 x := fun p11 => c2858 h p11 p296 n85 n87 p308
  let p97 : e97 x := Classical.byContradiction fun n97 => c3405 h n97 n93 n151 n133 n135 p308 n191 n99 n268 n189
  let n13 : ¬ e13 x := fun p13 => c2324 h p13 p97 p308
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let n267 : ¬ e267 x := fun p267 => c2291 h p10 p267 p308
  c3404 h p10 n267 n264 n276 n111 n93 n151 n133 n135 p308 n268

theorem c3407 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e187 x) → (¬ e183 x) → e13 x → (¬ e293 x) → (¬ e121 x) → (¬ e81 x) → e308 x → e153 x → False :=
  fun n187 n183 p13 n293 n121 n81 p308 p153 =>
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n311 : ¬ e311 x := fun p311 => c2709 h p153 p308 p311
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n185 : ¬ e185 x := fun p185 => c2700 h p153 p185 p308
  let n181 : ¬ e181 x := fun p181 => c2697 h p153 p181 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let p313 : e313 x := Classical.byContradiction fun n313 => c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141
  let p294 : e294 x := Classical.byContradiction fun n294 => c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294
  c2203 h p294 p313

theorem c3408 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → e13 x → (¬ e293 x) → (¬ e121 x) → (¬ e81 x) → e308 x → e153 x → False :=
  fun n183 p13 n293 n121 n81 p308 p153 =>
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n181 : ¬ e181 x := fun p181 => c2697 h p153 p181 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let p187 : e187 x := Classical.byContradiction fun n187 => c3407 h n187 n183 p13 n293 n121 n81 p308 p153
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n298 : ¬ e298 x := fun p298 => c2016 h p187 p298
  c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298

theorem c3409 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → e308 x → (¬ e99 x) → e76 x → e153 x → False :=
  fun p93 p308 n99 p76 p153 =>
  let n185 : ¬ e185 x := fun p185 => c2700 h p153 p185 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n293 : ¬ e293 x := fun p293 => c2563 h p76 p93 p293
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n119 : ¬ e119 x := fun p119 => c2330 h p13 p119 p308
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let p183 : e183 x := Classical.byContradiction fun n183 => c3408 h n183 p13 n293 n121 n81 p308 p153
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n290 : ¬ e290 x := fun p290 => c2596 h p76 p183 p290
  c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300

theorem c3410 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → (¬ e290 x) → (¬ e179 x) → (¬ e93 x) → e308 x → (¬ e99 x) → False :=
  fun p13 n290 n179 n93 p308 n99 =>
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n173 : ¬ e173 x := fun p173 => c1864 h p173 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n97 : ¬ e97 x := fun p97 => c2324 h p13 p97 p308
  c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290

theorem c3411 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → (¬ e99 x) → e76 x → e153 x → False :=
  fun p308 n99 p76 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n42 : ¬ e42 x := fun p42 => c3402 h p42 n99 p76 p153
  let n270 : ¬ e270 x := fun p270 => c2589 h p76 p153 p270
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n194 : ¬ e194 x := fun p194 => c1700 h p153 p194
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n173 : ¬ e173 x := fun p173 => c1864 h p173 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let n109 : ¬ e109 x := fun p109 => c3067 h p109 p308
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n181 : ¬ e181 x := fun p181 => c2697 h p153 p181 p308
  let n185 : ¬ e185 x := fun p185 => c2700 h p153 p185 p308
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n311 : ¬ e311 x := fun p311 => c2709 h p153 p308 p311
  let n93 : ¬ e93 x := fun p93 => c3409 h p93 p308 n99 p76 p153
  let n111 : ¬ e111 x := fun p111 => c3403 h p111 n93 p308 n99
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n179 : ¬ e179 x := fun p179 => c1930 h p179 p296
  let n276 : ¬ e276 x := fun p276 => c2169 h p276 p296
  let n290 : ¬ e290 x := fun p290 => c2193 h p290 p296
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n11 : ¬ e11 x := fun p11 => c2858 h p11 p296 n85 n87 p308
  let n183 : ¬ e183 x := fun p183 => c2597 h p76 p183 p296
  let n13 : ¬ e13 x := fun p13 => c3410 h p13 n290 n179 n93 p308 n99
  let n151 : ¬ e151 x := fun p151 => c2851 h p296 p151 n13 p308
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let n267 : ¬ e267 x := fun p267 => c2291 h p10 p267 p308
  let n133 : ¬ e133 x := fun p133 => c2282 h p10 p133 p308
  let p135 : e135 x := Classical.byContradiction fun n135 => c3404 h p10 n267 n264 n276 n111 n93 n151 n133 n135 p308 n268
  let n96 : ¬ e96 x := fun p96 => c887 h p96 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n166 : ¬ e166 x := fun p166 => c1392 h p135 p166
  let n269 : ¬ e269 x := fun p269 => c1421 h p135 p269
  let n273 : ¬ e273 x := fun p273 => c2581 h p76 p135 p273
  let p97 : e97 x := Classical.byContradiction fun n97 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n313 : ¬ e313 x := fun p313 => c2567 h p76 p97 p313
  let n102 : ¬ e102 x := fun p102 => c2566 h p76 p97 p102
  let p187 : e187 x := Classical.byContradiction fun n187 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n182 : ¬ e182 x := fun p182 => c1959 h p182 p187
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n196 : ¬ e196 x := fun p196 => c2014 h p187 p196
  let n298 : ¬ e298 x := fun p298 => c2016 h p187 p298
  let n27 : ¬ e27 x := fun p27 => c2410 h p27 p94 p97
  let n30 : ¬ e30 x := fun p30 => c2429 h p30 p94 p97
  let p292 : e292 x := Classical.byContradiction fun n292 => c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298
  let n168 : ¬ e168 x := fun p168 => c1836 h p168 p292
  let n184 : ¬ e184 x := fun p184 => c1999 h p184 p292
  c3033 h n194 n27 n195 n196 n167 n165 n69 n166 n168 n72 n181 n182 n54 n183 n184 n30 n193

theorem c3419 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → (¬ e133 x) → (¬ e121 x) → (¬ e165 x) → (¬ e135 x) → (¬ e303 x) → (¬ e307 x) → (¬ e304 x) → (¬ e173 x) → (¬ e175 x) → (¬ e308 x) → e153 x → False :=
  fun p159 n133 n121 n165 n135 n303 n307 n304 n173 n175 n308 p153 =>
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n123 : ¬ e123 x := fun p123 => c1223 h p123 p159
  let n125 : ¬ e125 x := fun p125 => c1255 h p125 p159
  let n127 : ¬ e127 x := fun p127 => c1285 h p127 p159
  let n137 : ¬ e137 x := fun p137 => c1450 h p137 p159
  let n151 : ¬ e151 x := fun p151 => c1646 h p151 p159
  let n167 : ¬ e167 x := fun p167 => c1762 h p159 p167
  let n177 : ¬ e177 x := fun p177 => c1765 h p159 p177
  let n191 : ¬ e191 x := fun p191 => c1769 h p159 p191
  let n309 : ¬ e309 x := fun p309 => c1772 h p159 p309
  let p316 : e316 x := Classical.byContradiction fun n316 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  c3352 h p316 n308 n309 n177 n175 n173 n137 n123 n121 n307 n135 n133

theorem c3420 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e177 x) → (¬ e123 x) → (¬ e137 x) → (¬ e121 x) → (¬ e307 x) → (¬ e133 x) → (¬ e135 x) → (¬ e173 x) → (¬ e175 x) → (¬ e308 x) → False :=
  fun p316 n177 n123 n137 n121 n307 n133 n135 n173 n175 n308 =>
  let n309 : ¬ e309 x := fun p309 => c2247 h p309 p316
  c3352 h p316 n308 n309 n177 n175 n173 n137 n123 n121 n307 n135 n133

theorem c3421 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → e127 x → (¬ e95 x) → (¬ e159 x) → (¬ e133 x) → (¬ e135 x) → (¬ e119 x) → (¬ e93 x) → (¬ e42 x) → e76 x → e153 x → False :=
  fun n39 p127 n95 n159 n133 n135 n119 n93 n42 p76 p153 =>
  let n136 : ¬ e136 x := fun p136 => c1276 h p127 p136
  let n96 : ¬ e96 x := fun p96 => c885 h p96 p127
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n102 : ¬ e102 x := fun p102 => c3377 h p102 n135 n133 n95 n93 n119 n268 n159 n117 p153
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let p142 : e142 x := Classical.byContradiction fun n142 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  c1559 h p142 p271

theorem c3422 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e95 x) → (¬ e159 x) → (¬ e133 x) → (¬ e135 x) → (¬ e119 x) → (¬ e93 x) → (¬ e42 x) → e76 x → e153 x → False :=
  fun p127 n95 n159 n133 n135 n119 n93 n42 p76 p153 =>
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n116 : ¬ e116 x := fun p116 => c1134 h p116 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n66 : ¬ e66 x := fun p66 => c568 h p66 p127
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n112 : ¬ e112 x := fun p112 => c1077 h p112 p127
  let p39 : e39 x := Classical.byContradiction fun n39 => c3421 h n39 p127 n95 n159 n133 n135 n119 n93 n42 p76 p153
  let n63 : ¬ e63 x := fun p63 => c178 h p39 p63
  let n109 : ¬ e109 x := fun p109 => c188 h p39 p109
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n114 : ¬ e114 x := fun p114 => c2444 h p39 p76 p114
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c3423 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e95 x) → (¬ e159 x) → (¬ e119 x) → (¬ e93 x) → (¬ e133 x) → (¬ e135 x) → (¬ e99 x) → e76 x → e153 x → False :=
  fun p39 n95 n159 n119 n93 n133 n135 n99 p76 p153 =>
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n97 : ¬ e97 x := fun p97 => c186 h p39 p97
  let n267 : ¬ e267 x := fun p267 => c206 h p39 p267
  let p142 : e142 x := Classical.byContradiction fun n142 => c3351 h n267 n95 n135 n93 n133 n99 n119 n97 p76 n142 n159 n75 n117 p153
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  c1559 h p142 p271

theorem c3424 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e267 x) → (¬ e97 x) → (¬ e95 x) → (¬ e159 x) → (¬ e119 x) → (¬ e93 x) → (¬ e133 x) → (¬ e135 x) → (¬ e99 x) → e76 x → e153 x → False :=
  fun n267 n97 n95 n159 n119 n93 n133 n135 n99 p76 p153 =>
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let p142 : e142 x := Classical.byContradiction fun n142 => c3351 h n267 n95 n135 n93 n133 n99 n119 n97 p76 n142 n159 n75 n117 p153
  c1559 h p142 p271

theorem c3425 {x : ℕ → ℤ} (h : OddEvenBad x) : e267 x → (¬ e39 x) → (¬ e102 x) → (¬ e95 x) → (¬ e119 x) → (¬ e93 x) → (¬ e42 x) → e76 x → e153 x → False :=
  fun p267 n39 n102 n95 n119 n93 n42 p76 p153 =>
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n94 : ¬ e94 x := fun p94 => c836 h p94 p267
  let n96 : ¬ e96 x := fun p96 => c899 h p96 p267
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c3426 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e159 x) → (¬ e119 x) → (¬ e93 x) → (¬ e163 x) → e304 x → (¬ e307 x) → (¬ e133 x) → (¬ e135 x) → (¬ e173 x) → (¬ e175 x) → (¬ e99 x) → e76 x → e153 x → False :=
  fun n95 n159 n119 n93 n163 p304 n307 n133 n135 n173 n175 n99 p76 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n308 : ¬ e308 x := fun p308 => c3411 h p308 n99 p76 p153
  let n42 : ¬ e42 x := fun p42 => c3402 h p42 n99 p76 p153
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n102 : ¬ e102 x := fun p102 => c3377 h p102 n135 n133 n95 n93 n119 n268 n159 n117 p153
  let n39 : ¬ e39 x := fun p39 => c3423 h p39 n95 n159 n119 n93 n133 n135 n99 p76 p153
  let n267 : ¬ e267 x := fun p267 => c3425 h p267 n39 n102 n95 n119 n93 n42 p76 p153
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let n142 : ¬ e142 x := fun p142 => c1559 h p142 p271
  let n136 : ¬ e136 x := fun p136 => c2584 h p76 p136 p271
  let p134 : e134 x := Classical.byContradiction fun n134 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let n94 : ¬ e94 x := fun p94 => c828 h p94 p134
  let n309 : ¬ e309 x := fun p309 => c3376 h p309 n94 n42 n95 n93 n119 p76 p153
  let p96 : e96 x := Classical.byContradiction fun n96 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n121 : ¬ e121 x := fun p121 => c882 h p96 p121
  let n123 : ¬ e123 x := fun p123 => c883 h p96 p123
  let n137 : ¬ e137 x := fun p137 => c888 h p96 p137
  let n177 : ¬ e177 x := fun p177 => c894 h p96 p177
  let n179 : ¬ e179 x := fun p179 => c2633 h p96 p179 p304
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3427 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e302 x) → (¬ e161 x) → (¬ e163 x) → (¬ e127 x) → (¬ e151 x) → (¬ e191 x) → (¬ e133 x) → (¬ e135 x) → e153 x → False :=
  fun p95 n302 n161 n163 n127 n151 n191 n133 n135 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n179 : ¬ e179 x := fun p179 => c3364 h p179 p95 n135 n133 n127 n151 p153
  c3161 h n139 n163 n161 n151 n179 n191 n302 p95

theorem c3428 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e159 x) → (¬ e119 x) → (¬ e93 x) → (¬ e133 x) → (¬ e135 x) → (¬ e99 x) → e76 x → e153 x → False :=
  fun n95 n159 n119 n93 n133 n135 n99 p76 p153 =>
  let n308 : ¬ e308 x := fun p308 => c3411 h p308 n99 p76 p153
  let n42 : ¬ e42 x := fun p42 => c3402 h p42 n99 p76 p153
  let n268 : ¬ e268 x := fun p268 => c2588 h p76 p153 p268
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n307 : ¬ e307 x := fun p307 => c3381 h p307 n95 n93 n119 p76 p153
  let n303 : ¬ e303 x := fun p303 => c3373 h p303 n42 n95 n93 n119 p76 n117 p153
  let n127 : ¬ e127 x := fun p127 => c3422 h p127 n95 n159 n133 n135 n119 n93 n42 p76 p153
  let n102 : ¬ e102 x := fun p102 => c3377 h p102 n135 n133 n95 n93 n119 n268 n159 n117 p153
  let n39 : ¬ e39 x := fun p39 => c3423 h p39 n95 n159 n119 n93 n133 n135 n99 p76 p153
  let n267 : ¬ e267 x := fun p267 => c3425 h p267 n39 n102 n95 n119 n93 n42 p76 p153
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let p97 : e97 x := Classical.byContradiction fun n97 => c3424 h n267 n97 n95 n159 n119 n93 n133 n135 n99 p76 p153
  let n142 : ¬ e142 x := fun p142 => c1559 h p142 p271
  let n136 : ¬ e136 x := fun p136 => c2584 h p76 p136 p271
  let n151 : ¬ e151 x := fun p151 => c2587 h p76 p151 p271
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n111 : ¬ e111 x := fun p111 => c906 h p97 p111
  let n125 : ¬ e125 x := fun p125 => c3374 h p125 n42 n135 n133 n95 n93 n119 p76 n142 n159 n75 n117 p153
  let n173 : ¬ e173 x := fun p173 => c3382 h p173 n42 n135 n133 n95 n93 n119 p76 n142 n159 n75 n117 p153
  let p134 : e134 x := Classical.byContradiction fun n134 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let n94 : ¬ e94 x := fun p94 => c828 h p94 p134
  let p96 : e96 x := Classical.byContradiction fun n96 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n85 : ¬ e85 x := fun p85 => c769 h p85 p96
  let n87 : ¬ e87 x := fun p87 => c774 h p87 p96
  let n121 : ¬ e121 x := fun p121 => c882 h p96 p121
  let n123 : ¬ e123 x := fun p123 => c883 h p96 p123
  let n137 : ¬ e137 x := fun p137 => c888 h p96 p137
  let n165 : ¬ e165 x := fun p165 => c890 h p96 p165
  let n167 : ¬ e167 x := fun p167 => c891 h p96 p167
  let n175 : ¬ e175 x := fun p175 => c893 h p96 p175
  let n177 : ¬ e177 x := fun p177 => c894 h p96 p177
  let n263 : ¬ e263 x := fun p263 => c898 h p96 p263
  let n275 : ¬ e275 x := fun p275 => c900 h p96 p275
  let n316 : ¬ e316 x := fun p316 => c3420 h p316 n177 n123 n137 n121 n307 n133 n135 n173 n175 n308
  let n163 : ¬ e163 x := fun p163 => c3365 h p163 n316 n308 n307 n303 n175 n173 n167 n165 n125 n135 n133 n127 n151 p153
  let n304 : ¬ e304 x := fun p304 => c3426 h n95 n159 n119 n93 n163 p304 n307 n133 n135 n173 n175 n99 p76 p153
  let p191 : e191 x := Classical.byContradiction fun n191 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n264 : ¬ e264 x := fun p264 => c2634 h p96 p191 p264
  c3043 h n275 n264 n85 n87 n127 n125 n93 n133 n276 n95 n135 n263 n109 n267 n151 n111 n268

theorem c3429 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e159 x) → (¬ e119 x) → (¬ e93 x) → (¬ e133 x) → (¬ e135 x) → (¬ e99 x) → e76 x → e153 x → False :=
  fun n159 n119 n93 n133 n135 n99 p76 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n308 : ¬ e308 x := fun p308 => c3411 h p308 n99 p76 p153
  let n270 : ¬ e270 x := fun p270 => c2589 h p76 p153 p270
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let p95 : e95 x := Classical.byContradiction fun n95 => c3428 h n95 n159 n119 n93 n133 n135 n99 p76 p153
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n123 : ¬ e123 x := fun p123 => c854 h p95 p123
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  let n137 : ¬ e137 x := fun p137 => c859 h p95 p137
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n173 : ¬ e173 x := fun p173 => c863 h p95 p173
  let n175 : ¬ e175 x := fun p175 => c865 h p95 p175
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n303 : ¬ e303 x := fun p303 => c877 h p95 p303
  let n307 : ¬ e307 x := fun p307 => c878 h p95 p307
  let n273 : ¬ e273 x := fun p273 => c2625 h p95 p153 p273
  let n316 : ¬ e316 x := fun p316 => c3420 h p316 n177 n123 n137 n121 n307 n133 n135 n173 n175 n308
  let p269 : e269 x := Classical.byContradiction fun n269 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let n151 : ¬ e151 x := fun p151 => c1675 h p151 p269
  let n179 : ¬ e179 x := fun p179 => c3364 h p179 p95 n135 n133 n127 n151 p153
  let n163 : ¬ e163 x := fun p163 => c3365 h p163 n316 n308 n307 n303 n175 n173 n167 n165 n125 n135 n133 n127 n151 p153
  let p161 : e161 x := Classical.byContradiction fun n161 => c3363 h n179 n163 n161 p95 n135 n133 n127 p76 n159 n151 p153
  let n191 : ¬ e191 x := fun p191 => c1785 h p161 p191
  let n304 : ¬ e304 x := fun p304 => c1786 h p161 p304
  c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125

theorem c3430 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → (¬ e133 x) → (¬ e135 x) → (¬ e308 x) → e153 x → False :=
  fun p159 n133 n135 n308 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n121 : ¬ e121 x := fun p121 => c1200 h p121 p159
  let n123 : ¬ e123 x := fun p123 => c1223 h p123 p159
  let n137 : ¬ e137 x := fun p137 => c1450 h p137 p159
  let n165 : ¬ e165 x := fun p165 => c1761 h p159 p165
  let n173 : ¬ e173 x := fun p173 => c1763 h p159 p173
  let n175 : ¬ e175 x := fun p175 => c1764 h p159 p175
  let n177 : ¬ e177 x := fun p177 => c1765 h p159 p177
  let n179 : ¬ e179 x := fun p179 => c1766 h p159 p179
  let n303 : ¬ e303 x := fun p303 => c1770 h p159 p303
  let n307 : ¬ e307 x := fun p307 => c1771 h p159 p307
  let n309 : ¬ e309 x := fun p309 => c1772 h p159 p309
  let p304 : e304 x := Classical.byContradiction fun n304 => c3419 h p159 n133 n121 n165 n135 n303 n307 n304 n173 n175 n308 p153
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3431 {x : ℕ → ℤ} (h : OddEvenBad x) : e119 x → (¬ e133 x) → (¬ e135 x) → (¬ e308 x) → e153 x → False :=
  fun p119 n133 n135 n308 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n121 : ¬ e121 x := fun p121 => c1146 h p119 p121
  let n123 : ¬ e123 x := fun p123 => c1147 h p119 p123
  let n125 : ¬ e125 x := fun p125 => c1148 h p119 p125
  let n127 : ¬ e127 x := fun p127 => c1149 h p119 p127
  let n137 : ¬ e137 x := fun p137 => c1152 h p119 p137
  let n151 : ¬ e151 x := fun p151 => c1155 h p119 p151
  let n165 : ¬ e165 x := fun p165 => c1156 h p119 p165
  let n167 : ¬ e167 x := fun p167 => c1157 h p119 p167
  let n173 : ¬ e173 x := fun p173 => c1158 h p119 p173
  let n175 : ¬ e175 x := fun p175 => c1159 h p119 p175
  let n177 : ¬ e177 x := fun p177 => c1160 h p119 p177
  let n179 : ¬ e179 x := fun p179 => c1161 h p119 p179
  let n191 : ¬ e191 x := fun p191 => c1163 h p119 p191
  let n303 : ¬ e303 x := fun p303 => c1164 h p119 p303
  let n307 : ¬ e307 x := fun p307 => c1165 h p119 p307
  let n309 : ¬ e309 x := fun p309 => c1166 h p119 p309
  let n316 : ¬ e316 x := fun p316 => c3420 h p316 n177 n123 n137 n121 n307 n133 n135 n173 n175 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n163 : ¬ e163 x := fun p163 => c3365 h p163 n316 n308 n307 n303 n175 n173 n167 n165 n125 n135 n133 n127 n151 p153
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3432 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e133 x) → (¬ e135 x) → (¬ e99 x) → e76 x → e153 x → False :=
  fun n133 n135 n99 p76 p153 =>
  let n308 : ¬ e308 x := fun p308 => c3411 h p308 n99 p76 p153
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n159 : ¬ e159 x := fun p159 => c3430 h p159 n133 n135 n308 p153
  let n119 : ¬ e119 x := fun p119 => c3431 h p119 n133 n135 n308 p153
  let p93 : e93 x := Classical.byContradiction fun n93 => c3429 h n159 n119 n93 n133 n135 n99 p76 p153
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  c3359 h p93 n99 n119 n97 p76 n159 n117 p153

theorem c3436 {x : ℕ → ℤ} (h : OddEvenBad x) : e182 x → (¬ e183 x) → (¬ e296 x) → (¬ e195 x) → (¬ e191 x) → (¬ e199 x) → (¬ e181 x) → (¬ e175 x) → (¬ e109 x) → (¬ e291 x) → (¬ e295 x) → (¬ e287 x) → (¬ e173 x) → (¬ e119 x) → (¬ e111 x) → (¬ e95 x) → (¬ e93 x) → (¬ e117 x) → e153 x → False :=
  fun p182 n183 n296 n195 n191 n199 n181 n175 n109 n291 n295 n287 n173 n119 n111 n95 n93 n117 p153 =>
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n292 : ¬ e292 x := fun p292 => c1961 h p182 p292
  let n300 : ¬ e300 x := fun p300 => c1963 h p182 p300
  let p288 : e288 x := Classical.byContradiction fun n288 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let p298 : e298 x := Classical.byContradiction fun n298 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  c2187 h p288 p298

theorem c3440 {x : ℕ → ℤ} (h : OddEvenBad x) : e310 x → e191 x → False :=
  fun p310 p191 =>
  let n13 : ¬ e13 x := fun p13 => c2347 h p13 p191 p310
  let n10 : ¬ e10 x := fun p10 => c2289 h p10 p191 p310
  let n11 : ¬ e11 x := fun p11 => c2315 h p11 p191 p310
  c2773 h n11 n10 n13

theorem c3441 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → e133 x → e76 x → e153 x → False :=
  fun p183 p133 p76 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n102 : ¬ e102 x := fun p102 => c2570 h p76 p102 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n309 : ¬ e309 x := fun p309 => c842 h p94 p309
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let p97 : e97 x := Classical.byContradiction fun n97 => c3369 h p133 n99 n119 n97 p76 n159 n117 p153
  let n313 : ¬ e313 x := fun p313 => c2567 h p76 p97 p313
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n295 : ¬ e295 x := fun p295 => c1367 h p133 p295
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n296 : ¬ e296 x := fun p296 => c2597 h p76 p183 p296
  let p191 : e191 x := Classical.byContradiction fun n191 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n314 : ¬ e314 x := fun p314 => c2664 h p133 p191 p314
  let p310 : e310 x := Classical.byContradiction fun n310 => c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310
  c3440 h p310 p191

theorem c3442 {x : ℕ → ℤ} (h : OddEvenBad x) : e288 x → e133 x → False :=
  fun p288 p133 =>
  let n10 : ¬ e10 x := fun p10 => c2281 h p10 p133 p288
  let n11 : ¬ e11 x := fun p11 => c2309 h p11 p133 p288
  let n13 : ¬ e13 x := fun p13 => c2334 h p13 p133 p288
  c2773 h n11 n10 n13

theorem c3443 {x : ℕ → ℤ} (h : OddEvenBad x) : e187 x → e191 x → (¬ e175 x) → e133 x → e76 x → e153 x → False :=
  fun p187 p191 n175 p133 p76 p153 =>
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n183 : ¬ e183 x := fun p183 => c3441 h p183 p133 p76 p153
  let n291 : ¬ e291 x := fun p291 => c2579 h p76 p133 p291
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n181 : ¬ e181 x := fun p181 => c1937 h p181 p187
  let n182 : ¬ e182 x := fun p182 => c1959 h p182 p187
  let n176 : ¬ e176 x := fun p176 => c2591 h p76 p176 p187
  let p292 : e292 x := Classical.byContradiction fun n292 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let p184 : e184 x := Classical.byContradiction fun n184 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  c1999 h p184 p292

theorem c3444 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e175 x) → e133 x → e76 x → e153 x → False :=
  fun p191 n175 p133 p76 p153 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n183 : ¬ e183 x := fun p183 => c3441 h p183 p133 p76 p153
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let p97 : e97 x := Classical.byContradiction fun n97 => c3369 h p133 n99 n119 n97 p76 n159 n117 p153
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n102 : ¬ e102 x := fun p102 => c2570 h p76 p102 p133
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n30 : ¬ e30 x := fun p30 => c2429 h p30 p94 p97
  let n27 : ¬ e27 x := fun p27 => c2410 h p27 p94 p97
  let n309 : ¬ e309 x := fun p309 => c842 h p94 p309
  let n313 : ¬ e313 x := fun p313 => c2567 h p76 p97 p313
  let n291 : ¬ e291 x := fun p291 => c2579 h p76 p133 p291
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n166 : ¬ e166 x := fun p166 => c1333 h p133 p166
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n194 : ¬ e194 x := fun p194 => c1700 h p153 p194
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n167 : ¬ e167 x := fun p167 => c1813 h p167 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n195 : ¬ e195 x := fun p195 => c2030 h p191 p195
  let n196 : ¬ e196 x := fun p196 => c2031 h p191 p196
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let n314 : ¬ e314 x := fun p314 => c2664 h p133 p191 p314
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n187 : ¬ e187 x := fun p187 => c3443 h p187 p191 n175 p133 p76 p153
  let p185 : e185 x := Classical.byContradiction fun n185 => c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310
  let n181 : ¬ e181 x := fun p181 => c1935 h p181 p185
  let n184 : ¬ e184 x := fun p184 => c1994 h p184 p185
  let p292 : e292 x := Classical.byContradiction fun n292 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n168 : ¬ e168 x := fun p168 => c1836 h p168 p292
  let n182 : ¬ e182 x := fun p182 => c1961 h p182 p292
  c3033 h n194 n27 n195 n196 n167 n165 n69 n166 n168 n72 n181 n182 n54 n183 n184 n30 n193

theorem c3445 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → e185 x → (¬ e300 x) → (¬ e199 x) → e76 x → e153 x → e133 x → False :=
  fun n175 p185 n300 n199 p76 p153 p133 =>
  let n184 : ¬ e184 x := fun p184 => c1994 h p184 p185
  let n181 : ¬ e181 x := fun p181 => c1935 h p181 p185
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n102 : ¬ e102 x := fun p102 => c2570 h p76 p102 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n183 : ¬ e183 x := fun p183 => c3441 h p183 p133 p76 p153
  let n291 : ¬ e291 x := fun p291 => c2579 h p76 p133 p291
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let p292 : e292 x := Classical.byContradiction fun n292 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n176 : ¬ e176 x := fun p176 => c1896 h p176 p292
  let n182 : ¬ e182 x := fun p182 => c1961 h p182 p292
  let n200 : ¬ e200 x := fun p200 => c2623 h p94 p200 p292
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c3446 {x : ℕ → ℤ} (h : OddEvenBad x) : e185 x → (¬ e300 x) → (¬ e199 x) → e76 x → e153 x → (¬ e191 x) → e133 x → False :=
  fun p185 n300 n199 p76 p153 n191 p133 =>
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let p97 : e97 x := Classical.byContradiction fun n97 => c3369 h p133 n99 n119 n97 p76 n159 n117 p153
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n295 : ¬ e295 x := fun p295 => c1367 h p133 p295
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n195 : ¬ e195 x := fun p195 => c2004 h p185 p195
  let p175 : e175 x := Classical.byContradiction fun n175 => c3445 h n175 p185 n300 n199 p76 p153 p133
  let n296 : ¬ e296 x := fun p296 => c1886 h p175 p296
  let n298 : ¬ e298 x := fun p298 => c1887 h p175 p298
  c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300

theorem c3447 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e300 x) → (¬ e199 x) → e76 x → e153 x → (¬ e191 x) → e133 x → False :=
  fun p175 n300 n199 p76 p153 n191 p133 =>
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let p97 : e97 x := Classical.byContradiction fun n97 => c3369 h p133 n99 n119 n97 p76 n159 n117 p153
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n295 : ¬ e295 x := fun p295 => c1367 h p133 p295
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n296 : ¬ e296 x := fun p296 => c1886 h p175 p296
  let n298 : ¬ e298 x := fun p298 => c1887 h p175 p298
  c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300

theorem c3448 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e296 x) → (¬ e195 x) → (¬ e300 x) → (¬ e199 x) → e76 x → e153 x → (¬ e191 x) → e133 x → False :=
  fun n296 n195 n300 n199 p76 p153 n191 p133 =>
  let n175 : ¬ e175 x := fun p175 => c3447 h p175 n300 n199 p76 p153 n191 p133
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let p97 : e97 x := Classical.byContradiction fun n97 => c3369 h p133 n99 n119 n97 p76 n159 n117 p153
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n102 : ¬ e102 x := fun p102 => c2570 h p76 p102 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n183 : ¬ e183 x := fun p183 => c3441 h p183 p133 p76 p153
  let n291 : ¬ e291 x := fun p291 => c2579 h p76 p133 p291
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n295 : ¬ e295 x := fun p295 => c1367 h p133 p295
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n115 : ¬ e115 x := fun p115 => c1115 h p115 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let p298 : e298 x := Classical.byContradiction fun n298 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  let n181 : ¬ e181 x := fun p181 => c1949 h p181 p298
  let p292 : e292 x := Classical.byContradiction fun n292 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n182 : ¬ e182 x := fun p182 => c3436 h p182 n183 n296 n195 n191 n199 n181 n175 n109 n291 n295 n287 n173 n119 n111 n95 n93 n117 p153
  let n176 : ¬ e176 x := fun p176 => c1896 h p176 p292
  let n184 : ¬ e184 x := fun p184 => c1999 h p184 p292
  let n200 : ¬ e200 x := fun p200 => c2623 h p94 p200 p292
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c3449 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e181 x) → (¬ e175 x) → (¬ e300 x) → (¬ e199 x) → e76 x → e153 x → e133 x → False :=
  fun n181 n175 n300 n199 p76 p153 p133 =>
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n102 : ¬ e102 x := fun p102 => c2570 h p76 p102 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n183 : ¬ e183 x := fun p183 => c3441 h p183 p133 p76 p153
  let n291 : ¬ e291 x := fun p291 => c2579 h p76 p133 p291
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n288 : ¬ e288 x := fun p288 => c3442 h p288 p133
  let n287 : ¬ e287 x := fun p287 => c1366 h p133 p287
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let p292 : e292 x := Classical.byContradiction fun n292 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n176 : ¬ e176 x := fun p176 => c1896 h p176 p292
  let n182 : ¬ e182 x := fun p182 => c1961 h p182 p292
  let n184 : ¬ e184 x := fun p184 => c1999 h p184 p292
  let n200 : ¬ e200 x := fun p200 => c2623 h p94 p200 p292
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c3450 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e300 x) → (¬ e199 x) → e76 x → e153 x → (¬ e310 x) → (¬ e191 x) → e133 x → False :=
  fun n300 n199 p76 p153 n310 n191 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n102 : ¬ e102 x := fun p102 => c2570 h p76 p102 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n309 : ¬ e309 x := fun p309 => c842 h p94 p309
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let p97 : e97 x := Classical.byContradiction fun n97 => c3369 h p133 n99 n119 n97 p76 n159 n117 p153
  let n313 : ¬ e313 x := fun p313 => c2567 h p76 p97 p313
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n185 : ¬ e185 x := fun p185 => c3446 h p185 n300 n199 p76 p153 n191 p133
  let n175 : ¬ e175 x := fun p175 => c3447 h p175 n300 n199 p76 p153 n191 p133
  let p181 : e181 x := Classical.byContradiction fun n181 => c3449 h n181 n175 n300 n199 p76 p153 p133
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n195 : ¬ e195 x := fun p195 => c1940 h p181 p195
  let n314 : ¬ e314 x := fun p314 => c1954 h p181 p314
  let p179 : e179 x := Classical.byContradiction fun n179 => c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310
  let p296 : e296 x := Classical.byContradiction fun n296 => c3448 h n296 n195 n300 n199 p76 p153 n191 p133
  c1930 h p179 p296

theorem c3451 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e199 x) → e76 x → e153 x → (¬ e310 x) → (¬ e191 x) → e133 x → False :=
  fun n199 p76 p153 n310 n191 p133 =>
  let n183 : ¬ e183 x := fun p183 => c3441 h p183 p133 p76 p153
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let p300 : e300 x := Classical.byContradiction fun n300 => c3450 h n300 n199 p76 p153 n310 n191 p133
  let n175 : ¬ e175 x := fun p175 => c1888 h p175 p300
  let n176 : ¬ e176 x := fun p176 => c1897 h p176 p300
  let n181 : ¬ e181 x := fun p181 => c1950 h p181 p300
  let n182 : ¬ e182 x := fun p182 => c1963 h p182 p300
  let n184 : ¬ e184 x := fun p184 => c2000 h p184 p300
  let n200 : ¬ e200 x := fun p200 => c2088 h p200 p300
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c3452 {x : ℕ → ℤ} (h : OddEvenBad x) : e76 x → e153 x → (¬ e310 x) → (¬ e191 x) → e133 x → False :=
  fun p76 p153 n310 n191 p133 =>
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n243 : ¬ e243 x := fun p243 => c1355 h p133 p243
  let n190 : ¬ e190 x := fun p190 => c1340 h p133 p190
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n166 : ¬ e166 x := fun p166 => c1333 h p133 p166
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n120 : ¬ e120 x := fun p120 => c1172 h p120 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n96 : ¬ e96 x := fun p96 => c886 h p96 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n66 : ¬ e66 x := fun p66 => c569 h p66 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n102 : ¬ e102 x := fun p102 => c2570 h p76 p102 p133
  let n251 : ¬ e251 x := fun p251 => c2577 h p76 p133 p251
  let p97 : e97 x := Classical.byContradiction fun n97 => c3369 h p133 n99 n119 n97 p76 n159 n117 p153
  let n183 : ¬ e183 x := fun p183 => c3441 h p183 p133 p76 p153
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n27 : ¬ e27 x := fun p27 => c2410 h p27 p94 p97
  let n30 : ¬ e30 x := fun p30 => c2429 h p30 p94 p97
  let p199 : e199 x := Classical.byContradiction fun n199 => c3451 h n199 p76 p153 n310 n191 p133
  let n167 : ¬ e167 x := fun p167 => c1815 h p167 p199
  let n175 : ¬ e175 x := fun p175 => c1871 h p175 p199
  let n181 : ¬ e181 x := fun p181 => c1942 h p181 p199
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let n244 : ¬ e244 x := fun p244 => c2603 h p76 p199 p244
  let n168 : ¬ e168 x := fun p168 => c2590 h p76 p168 p199
  let n176 : ¬ e176 x := fun p176 => c2593 h p76 p176 p199
  let n192 : ¬ e192 x := fun p192 => c2602 h p76 p192 p199
  let n252 : ¬ e252 x := fun p252 => c2622 h p94 p199 p252
  let p63 : e63 x := Classical.byContradiction fun n63 => c30 h n27 n165 n166 n30 n167 n168 n39 n173 n174 n42 n175 n176 n63 n189 n190 n66 n191 n192
  let n28 : ¬ e28 x := fun p28 => c2418 h p28 p63 p94
  let n31 : ¬ e31 x := fun p31 => c2435 h p31 p63 p94
  let n258 : ¬ e258 x := fun p258 => c2520 h p63 p199 p258
  c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258

theorem c3453 {x : ℕ → ℤ} (h : OddEvenBad x) : e97 x → (¬ e76 x) → (¬ e239 x) → (¬ e158 x) → (¬ e157 x) → (¬ e145 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → e133 x → False :=
  fun p97 n76 n239 n158 n157 n145 n60 n58 n57 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n148 : ¬ e148 x := fun p148 => c1321 h p133 p148
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n140 : ¬ e140 x := fun p140 => c1316 h p133 p140
  let n138 : ¬ e138 x := fun p138 => c1314 h p133 p138
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let n45 : ¬ e45 x := fun p45 => c366 h p45 p97
  let n46 : ¬ e46 x := fun p46 => c373 h p46 p97
  let p233 : e233 x := Classical.byContradiction fun n233 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n146 : ¬ e146 x := fun p146 => c1615 h p146 p233
  let n75 : ¬ e75 x := fun p75 => c2544 h p75 p133 p233
  c26 h n45 n137 n138 n48 n139 n140 n57 n145 n146 n60 n147 n148 n75 n157 n158 n78 n159 n160

theorem c3454 {x : ℕ → ℤ} (h : OddEvenBad x) : e273 x → (¬ e76 x) → e153 x → e133 x → False :=
  fun p273 n76 p153 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let n146 : ¬ e146 x := fun p146 => c1617 h p146 p273
  let n233 : ¬ e233 x := fun p233 => c2121 h p233 p273
  let n75 : ¬ e75 x := fun p75 => c2546 h p75 p133 p273
  let p46 : e46 x := Classical.byContradiction fun n46 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let p45 : e45 x := Classical.byContradiction fun n45 => c3350 h p133 n48 n45 n146 n159 n75 p153
  c361 h p45 p46

theorem c3455 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e37 x) → e45 x → (¬ e97 x) → e133 x → False :=
  fun n37 p45 n97 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n226 : ¬ e226 x := fun p226 => c2487 h p45 p133 p226
  let n206 : ¬ e206 x := fun p206 => c2486 h p45 p133 p206
  let n215 : ¬ e215 x := fun p215 => c370 h p45 p215
  let n209 : ¬ e209 x := fun p209 => c369 h p45 p209
  let n205 : ¬ e205 x := fun p205 => c368 h p45 p205
  let n109 : ¬ e109 x := fun p109 => c367 h p45 p109
  let n89 : ¬ e89 x := fun p89 => c365 h p45 p89
  let n64 : ¬ e64 x := fun p64 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c361 h p45 p46
  let n34 : ¬ e34 x := fun p34 => c161 h p34 p45
  let n236 : ¬ e236 x := fun p236 => c1352 h p133 p236
  let n235 : ¬ e235 x := fun p235 => c1351 h p133 p235
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n225 : ¬ e225 x := fun p225 => c1346 h p133 p225
  let n216 : ¬ e216 x := fun p216 => c1343 h p133 p216
  let n210 : ¬ e210 x := fun p210 => c1342 h p133 p210
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n129 : ¬ e129 x := fun p129 => c1305 h p129 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let p91 : e91 x := Classical.byContradiction fun n91 => c3036 h n205 n206 n215 n34 n210 n89 n37 n97 n46 n49 n91 n99 n209 n109 n64 n111 n216
  let p131 : e131 x := Classical.byContradiction fun n131 => c3039 h n34 n226 n235 n230 n225 n229 n129 n137 n131 n46 n139 n37 n64 n49 n151 n236
  c786 h p91 p131

theorem c3456 {x : ℕ → ℤ} (h : OddEvenBad x) : e45 x → (¬ e76 x) → e153 x → e133 x → False :=
  fun p45 n76 p153 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n280 : ¬ e280 x := fun p280 => c1365 h p133 p280
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n274 : ¬ e274 x := fun p274 => c1362 h p133 p274
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n97 : ¬ e97 x := fun p97 => c3453 h p97 n76 n239 n158 n157 n145 n60 n58 n57 p133
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n273 : ¬ e273 x := fun p273 => c3454 h p273 n76 p153 p133
  let p117 : e117 x := Classical.byContradiction fun n117 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let n53 : ¬ e53 x := fun p53 => c2499 h p53 p117 p133
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n240 : ¬ e240 x := fun p240 => c1354 h p133 p240
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n230 : ¬ e230 x := fun p230 => c1348 h p133 p230
  let n229 : ¬ e229 x := fun p229 => c1347 h p133 p229
  let n80 : ¬ e80 x := fun p80 => c748 h p80 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n74 : ¬ e74 x := fun p74 => c679 h p74 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n72 : ¬ e72 x := fun p72 => c646 h p72 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n56 : ¬ e56 x := fun p56 => c484 h p56 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n44 : ¬ e44 x := fun p44 => c344 h p44 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n46 : ¬ e46 x := fun p46 => c361 h p45 p46
  let p233 : e233 x := Classical.byContradiction fun n233 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n27 : ¬ e27 x := fun p27 => c2417 h p27 p153 p233
  let n28 : ¬ e28 x := fun p28 => c2421 h p28 p153 p233
  let n30 : ¬ e30 x := fun p30 => c2433 h p30 p153 p233
  let n31 : ¬ e31 x := fun p31 => c2437 h p31 p153 p233
  let n32 : ¬ e32 x := fun p32 => c2440 h p32 p153 p233
  let p37 : e37 x := Classical.byContradiction fun n37 => c3455 h n37 p45 n97 p133
  let n29 : ¬ e29 x := fun p29 => c127 h p29 p37
  let n41 : ¬ e41 x := fun p41 => c2443 h p37 p41 p45
  let p71 : e71 x := Classical.byContradiction fun n71 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  c636 h p71 p77

theorem c3457 {x : ℕ → ℤ} (h : OddEvenBad x) : e25 x → e46 x → e117 x → (¬ e20 x) → (¬ e19 x) → e153 x → False :=
  fun p25 p46 p117 n20 n19 p153 =>
  let n16 : ¬ e16 x := fun p16 => c2353 h p16 p25 p46
  let n17 : ¬ e17 x := fun p17 => c2362 h p17 p25 p153
  let n18 : ¬ e18 x := fun p18 => c2372 h p18 p25 p117
  c6 h n16 n17 n18 n19 n20

theorem c3458 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e83 x) → (¬ e82 x) → (¬ e81 x) → (¬ e24 x) → (¬ e21 x) → (¬ e123 x) → (¬ e262 x) → e146 x → (¬ e102 x) → (¬ e273 x) → (¬ e272 x) → (¬ e145 x) → (¬ e105 x) → (¬ e60 x) → (¬ e57 x) → e133 x → False :=
  fun n83 n82 n81 n24 n21 n123 n262 p146 n102 n273 n272 n145 n105 n60 n57 p133 =>
  let n106 : ¬ e106 x := fun p106 => c1026 h p106 p146
  let n274 : ¬ e274 x := fun p274 => c1362 h p133 p274
  let n261 : ¬ e261 x := fun p261 => c1358 h p133 p261
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n143 : ¬ e143 x := fun p143 => c1318 h p133 p143
  let n141 : ¬ e141 x := fun p141 => c1317 h p133 p141
  let n121 : ¬ e121 x := fun p121 => c1191 h p121 p133
  let n108 : ¬ e108 x := fun p108 => c1039 h p108 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n104 : ¬ e104 x := fun p104 => c998 h p104 p133
  let n103 : ¬ e103 x := fun p103 => c973 h p103 p133
  let n101 : ¬ e101 x := fun p101 => c926 h p101 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let p271 : e271 x := Classical.byContradiction fun n271 => c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274
  let p84 : e84 x := Classical.byContradiction fun n84 => c3024 h n24 n84 n106 n21 n81 n82 n83 n108 n54 n101 n102 n57 n103 n104 n60 n105 n107
  c2609 h p84 p146 p271

theorem c3459 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e176 x) → e199 x → (¬ e25 x) → (¬ e266 x) → (¬ e262 x) → (¬ e222 x) → (¬ e275 x) → (¬ e109 x) → (¬ e89 x) → (¬ e64 x) → e146 x → (¬ e45 x) → (¬ e102 x) → (¬ e231 x) → (¬ e273 x) → (¬ e97 x) → (¬ e272 x) → (¬ e255 x) → (¬ e145 x) → (¬ e105 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e191 x) → e133 x → False :=
  fun n123 n176 p199 n25 n266 n262 n222 n275 n109 n89 n64 p146 n45 n102 n231 n273 n97 n272 n255 n145 n105 n60 n58 n57 n191 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n179 : ¬ e179 x := fun p179 => c1919 h p179 p199
  let n175 : ¬ e175 x := fun p175 => c1871 h p175 p199
  let n167 : ¬ e167 x := fun p167 => c1815 h p167 p199
  let n233 : ¬ e233 x := fun p233 => c1615 h p146 p233
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n265 : ¬ e265 x := fun p265 => c1359 h p133 p265
  let n247 : ¬ e247 x := fun p247 => c1356 h p133 p247
  let n243 : ¬ e243 x := fun p243 => c1355 h p133 p243
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n232 : ¬ e232 x := fun p232 => c1349 h p133 p232
  let n221 : ¬ e221 x := fun p221 => c1344 h p133 p221
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n178 : ¬ e178 x := fun p178 => c1338 h p133 p178
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n174 : ¬ e174 x := fun p174 => c1336 h p133 p174
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n162 : ¬ e162 x := fun p162 => c1331 h p133 p162
  let n161 : ¬ e161 x := fun p161 => c1330 h p133 p161
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n143 : ¬ e143 x := fun p143 => c1318 h p133 p143
  let n141 : ¬ e141 x := fun p141 => c1317 h p133 p141
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n129 : ¬ e129 x := fun p129 => c1305 h p129 p133
  let n121 : ¬ e121 x := fun p121 => c1191 h p121 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let p22 : e22 x := Classical.byContradiction fun n22 => c42 h n22 n121 n221 n25 n123 n222 n52 n141 n231 n55 n143 n232 n58 n145 n233 n61 n147 n234
  let n21 : ¬ e21 x := fun p21 => c98 h p21 p22
  let n24 : ¬ e24 x := fun p24 => c100 h p22 p24
  let n28 : ¬ e28 x := fun p28 => c101 h p22 p28
  let n31 : ¬ e31 x := fun p31 => c102 h p22 p31
  let n81 : ¬ e81 x := fun p81 => c104 h p22 p81
  let n82 : ¬ e82 x := fun p82 => c105 h p22 p82
  let p83 : e83 x := Classical.byContradiction fun n83 => c3458 h n83 n82 n81 n24 n21 n123 n262 p146 n102 n273 n272 n145 n105 n60 n57 p133
  let n91 : ¬ e91 x := fun p91 => c763 h p83 p91
  let n163 : ¬ e163 x := fun p163 => c766 h p83 p163
  let p131 : e131 x := Classical.byContradiction fun n131 => c3044 h n89 n265 n111 n91 n99 n270 n276 n137 n97 n131 n266 n129 n109 n139 n269 n151 n275
  let n244 : ¬ e244 x := fun p244 => c2404 h p22 p131 p244
  let n164 : ¬ e164 x := fun p164 => c2403 h p22 p131 p164
  let p180 : e180 x := Classical.byContradiction fun n180 => c28 h n21 n161 n162 n24 n163 n164 n39 n173 n174 n42 n175 n176 n45 n177 n178 n48 n179 n180
  let n256 : ¬ e256 x := fun p256 => c1934 h p180 p256
  let n248 : ¬ e248 x := fun p248 => c2406 h p22 p180 p248
  c3041 h n248 n247 n191 n256 n167 n165 n40 n173 n28 n31 n175 n64 n189 n243 n244 n255 n43

theorem c3460 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e266 x) → (¬ e275 x) → (¬ e109 x) → (¬ e89 x) → (¬ e97 x) → e133 x → False :=
  fun p123 n266 n275 n109 n89 n97 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  let n276 : ¬ e276 x := fun p276 => c1363 h p133 p276
  let n270 : ¬ e270 x := fun p270 => c1361 h p133 p270
  let n269 : ¬ e269 x := fun p269 => c1360 h p133 p269
  let n265 : ¬ e265 x := fun p265 => c1359 h p133 p265
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n129 : ¬ e129 x := fun p129 => c1305 h p129 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n91 : ¬ e91 x := fun p91 => c784 h p91 p123
  let n131 : ¬ e131 x := fun p131 => c1213 h p123 p131
  c3044 h n89 n265 n111 n91 n99 n270 n276 n137 n97 n131 n266 n129 n109 n139 n269 n151 n275

theorem c3461 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → (¬ e25 x) → (¬ e266 x) → (¬ e262 x) → (¬ e222 x) → (¬ e275 x) → (¬ e109 x) → (¬ e89 x) → (¬ e64 x) → e146 x → (¬ e45 x) → (¬ e102 x) → (¬ e231 x) → (¬ e273 x) → (¬ e97 x) → (¬ e272 x) → (¬ e255 x) → (¬ e145 x) → (¬ e105 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e191 x) → e133 x → False :=
  fun p199 n25 n266 n262 n222 n275 n109 n89 n64 p146 n45 n102 n231 n273 n97 n272 n255 n145 n105 n60 n58 n57 n191 p133 =>
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n143 : ¬ e143 x := fun p143 => c1318 h p133 p143
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n221 : ¬ e221 x := fun p221 => c1344 h p133 p221
  let n141 : ¬ e141 x := fun p141 => c1317 h p133 p141
  let n121 : ¬ e121 x := fun p121 => c1191 h p121 p133
  let n234 : ¬ e234 x := fun p234 => c1350 h p133 p234
  let n232 : ¬ e232 x := fun p232 => c1349 h p133 p232
  let n233 : ¬ e233 x := fun p233 => c1615 h p146 p233
  let n123 : ¬ e123 x := fun p123 => c3460 h p123 n266 n275 n109 n89 n97 p133
  let p22 : e22 x := Classical.byContradiction fun n22 => c42 h n22 n121 n221 n25 n123 n222 n52 n141 n231 n55 n143 n232 n58 n145 n233 n61 n147 n234
  let p176 : e176 x := Classical.byContradiction fun n176 => c3459 h n123 n176 p199 n25 n266 n262 n222 n275 n109 n89 n64 p146 n45 n102 n231 n273 n97 n272 n255 n145 n105 n60 n58 n57 n191 p133
  c2405 h p22 p176 p199

theorem c3462 {x : ℕ → ℤ} (h : OddEvenBad x) : e180 x → (¬ e175 x) → (¬ e244 x) → (¬ e167 x) → e22 x → (¬ e64 x) → (¬ e255 x) → (¬ e191 x) → e133 x → False :=
  fun p180 n175 n244 n167 p22 n64 n255 n191 p133 =>
  let n31 : ¬ e31 x := fun p31 => c102 h p22 p31
  let n28 : ¬ e28 x := fun p28 => c101 h p22 p28
  let n247 : ¬ e247 x := fun p247 => c1356 h p133 p247
  let n243 : ¬ e243 x := fun p243 => c1355 h p133 p243
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n173 : ¬ e173 x := fun p173 => c1335 h p133 p173
  let n165 : ¬ e165 x := fun p165 => c1332 h p133 p165
  let n43 : ¬ e43 x := fun p43 => c312 h p43 p133
  let n40 : ¬ e40 x := fun p40 => c230 h p40 p133
  let n256 : ¬ e256 x := fun p256 => c1934 h p180 p256
  let n248 : ¬ e248 x := fun p248 => c2406 h p22 p180 p248
  c3041 h n248 n247 n191 n256 n167 n165 n40 n173 n28 n31 n175 n64 n189 n243 n244 n255 n43

theorem c3463 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → (¬ e199 x) → (¬ e64 x) → (¬ e76 x) → (¬ e259 x) → (¬ e257 x) → (¬ e255 x) → (¬ e197 x) → (¬ e193 x) → (¬ e70 x) → (¬ e191 x) → e133 x → False :=
  fun p179 n199 n64 n76 n259 n257 n255 n197 n193 n70 n191 p133 =>
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n195 : ¬ e195 x := fun p195 => c1917 h p179 p195
  let n256 : ¬ e256 x := fun p256 => c1924 h p179 p256
  let n258 : ¬ e258 x := fun p258 => c1925 h p179 p258
  let n260 : ¬ e260 x := fun p260 => c1926 h p179 p260
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c3464 {x : ℕ → ℤ} (h : OddEvenBad x) : e180 x → (¬ e244 x) → (¬ e167 x) → (¬ e199 x) → e22 x → (¬ e64 x) → (¬ e76 x) → (¬ e259 x) → (¬ e257 x) → (¬ e255 x) → (¬ e197 x) → (¬ e193 x) → (¬ e70 x) → (¬ e191 x) → e133 x → False :=
  fun p180 n244 n167 n199 p22 n64 n76 n259 n257 n255 n197 n193 n70 n191 p133 =>
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n256 : ¬ e256 x := fun p256 => c1934 h p180 p256
  let p175 : e175 x := Classical.byContradiction fun n175 => c3462 h p180 n175 n244 n167 p22 n64 n255 n191 p133
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n258 : ¬ e258 x := fun p258 => c1879 h p175 p258
  let n260 : ¬ e260 x := fun p260 => c1880 h p175 p260
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c3465 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e256 x) → (¬ e199 x) → (¬ e64 x) → (¬ e76 x) → (¬ e259 x) → (¬ e257 x) → (¬ e255 x) → (¬ e197 x) → (¬ e193 x) → (¬ e70 x) → (¬ e191 x) → e133 x → False :=
  fun p175 n256 n199 n64 n76 n259 n257 n255 n197 n193 n70 n191 p133 =>
  let n189 : ¬ e189 x := fun p189 => c1339 h p133 p189
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n73 : ¬ e73 x := fun p73 => c660 h p73 p133
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n258 : ¬ e258 x := fun p258 => c1879 h p175 p258
  let n260 : ¬ e260 x := fun p260 => c1880 h p175 p260
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c3466 {x : ℕ → ℤ} (h : OddEvenBad x) : e176 x → (¬ e180 x) → (¬ e179 x) → e18 x → (¬ e199 x) → (¬ e186 x) → (¬ e45 x) → e117 x → (¬ e198 x) → (¬ e197 x) → (¬ e60 x) → (¬ e57 x) → e133 x → False :=
  fun p176 n180 n179 p18 n199 n186 n45 p117 n198 n197 n60 n57 p133 =>
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n178 : ¬ e178 x := fun p178 => c1338 h p133 p178
  let n177 : ¬ e177 x := fun p177 => c1337 h p133 p177
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let n188 : ¬ e188 x := fun p188 => c1893 h p176 p188
  let n187 : ¬ e187 x := fun p187 => c2658 h p117 p176 p187
  let n185 : ¬ e185 x := fun p185 => c2381 h p18 p176 p185
  let n200 : ¬ e200 x := fun p200 => c1894 h p176 p200
  c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200

theorem c3467 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e310 x) → (¬ e191 x) → e133 x → False :=
  fun p153 n310 n191 p133 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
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
  let n160 : ¬ e160 x := fun p160 => c1329 h p133 p160
  let n159 : ¬ e159 x := fun p159 => c1328 h p133 p159
  let n151 : ¬ e151 x := fun p151 => c1324 h p133 p151
  let n148 : ¬ e148 x := fun p148 => c1321 h p133 p148
  let n147 : ¬ e147 x := fun p147 => c1320 h p133 p147
  let n143 : ¬ e143 x := fun p143 => c1318 h p133 p143
  let n141 : ¬ e141 x := fun p141 => c1317 h p133 p141
  let n140 : ¬ e140 x := fun p140 => c1316 h p133 p140
  let n138 : ¬ e138 x := fun p138 => c1314 h p133 p138
  let n137 : ¬ e137 x := fun p137 => c1313 h p133 p137
  let n129 : ¬ e129 x := fun p129 => c1305 h p129 p133
  let n121 : ¬ e121 x := fun p121 => c1191 h p121 p133
  let n119 : ¬ e119 x := fun p119 => c1150 h p119 p133
  let n111 : ¬ e111 x := fun p111 => c1052 h p111 p133
  let n107 : ¬ e107 x := fun p107 => c1030 h p107 p133
  let n99 : ¬ e99 x := fun p99 => c914 h p99 p133
  let n79 : ¬ e79 x := fun p79 => c727 h p79 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  let n61 : ¬ e61 x := fun p61 => c530 h p61 p133
  let n55 : ¬ e55 x := fun p55 => c467 h p55 p133
  let n52 : ¬ e52 x := fun p52 => c422 h p52 p133
  let n49 : ¬ e49 x := fun p49 => c391 h p49 p133
  let n48 : ¬ e48 x := fun p48 => c384 h p48 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n19 : ¬ e19 x := fun p19 => c2388 h p19 p133 p153
  let n20 : ¬ e20 x := fun p20 => c2396 h p20 p133 p153
  let n76 : ¬ e76 x := fun p76 => c3452 h p76 p153 n310 n191 p133
  let n97 : ¬ e97 x := fun p97 => c3453 h p97 n76 n239 n158 n157 n145 n60 n58 n57 p133
  let n273 : ¬ e273 x := fun p273 => c3454 h p273 n76 p153 p133
  let p117 : e117 x := Classical.byContradiction fun n117 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n231 : ¬ e231 x := fun p231 => c2652 h p117 p133 p231
  let n102 : ¬ e102 x := fun p102 => c2639 h p102 p117 p133
  let n45 : ¬ e45 x := fun p45 => c3456 h p45 n76 p153 p133
  let p146 : e146 x := Classical.byContradiction fun n146 => c26 h n45 n137 n138 n48 n139 n140 n57 n145 n146 n60 n147 n148 n75 n157 n158 n78 n159 n160
  let n186 : ¬ e186 x := fun p186 => c1614 h p146 p186
  let n233 : ¬ e233 x := fun p233 => c1615 h p146 p233
  let p46 : e46 x := Classical.byContradiction fun n46 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n64 : ¬ e64 x := fun p64 => c371 h p46 p64
  let n89 : ¬ e89 x := fun p89 => c372 h p46 p89
  let n109 : ¬ e109 x := fun p109 => c374 h p46 p109
  let n275 : ¬ e275 x := fun p275 => c378 h p46 p275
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
  let n199 : ¬ e199 x := fun p199 => c3461 h p199 n25 n266 n262 n222 n275 n109 n89 n64 p146 n45 n102 n231 n273 n97 n272 n255 n145 n105 n60 n58 n57 n191 p133
  let p83 : e83 x := Classical.byContradiction fun n83 => c3458 h n83 n82 n81 n24 n21 n123 n262 p146 n102 n273 n272 n145 n105 n60 n57 p133
  let n91 : ¬ e91 x := fun p91 => c763 h p83 p91
  let n163 : ¬ e163 x := fun p163 => c766 h p83 p163
  let n17 : ¬ e17 x := fun p17 => c2363 h p17 p83 p153
  let n16 : ¬ e16 x := fun p16 => c2357 h p16 p46 p83
  let p131 : e131 x := Classical.byContradiction fun n131 => c3044 h n89 n265 n111 n91 n99 n270 n276 n137 n97 n131 n266 n129 n109 n139 n269 n151 n275
  let p18 : e18 x := Classical.byContradiction fun n18 => c6 h n16 n17 n18 n19 n20
  let n167 : ¬ e167 x := fun p167 => c1312 h p131 p167
  let n244 : ¬ e244 x := fun p244 => c2404 h p22 p131 p244
  let n164 : ¬ e164 x := fun p164 => c2403 h p22 p131 p164
  let n179 : ¬ e179 x := fun p179 => c3463 h p179 n199 n64 n76 n259 n257 n255 n197 n193 n70 n191 p133
  let n180 : ¬ e180 x := fun p180 => c3464 h p180 n244 n167 n199 p22 n64 n76 n259 n257 n255 n197 n193 n70 n191 p133
  let n176 : ¬ e176 x := fun p176 => c3466 h p176 n180 n179 p18 n199 n186 n45 p117 n198 n197 n60 n57 p133
  let p175 : e175 x := Classical.byContradiction fun n175 => c28 h n21 n161 n162 n24 n163 n164 n39 n173 n174 n42 n175 n176 n45 n177 n178 n48 n179 n180
  let n256 : ¬ e256 x := fun p256 => c1878 h p175 p256
  c3465 h p175 n256 n199 n64 n76 n259 n257 n255 n197 n193 n70 n191 p133

theorem c3468 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e259 x) → (¬ e257 x) → (¬ e193 x) → (¬ e70 x) → (¬ e76 x) → (¬ e197 x) → (¬ e255 x) → (¬ e199 x) → (¬ e64 x) → (¬ e191 x) → e133 x → False :=
  fun p175 n259 n257 n193 n70 n76 n197 n255 n199 n64 n191 p133 =>
  let n256 : ¬ e256 x := fun p256 => c1878 h p175 p256
  c3465 h p175 n256 n199 n64 n76 n259 n257 n255 n197 n193 n70 n191 p133


end Erdos789.Ten
