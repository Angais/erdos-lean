import ErdosNotes.P789.Ten.Deduce11

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c5205 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e97 x) → e113 x → e123 x → (¬ e43 x) → e76 x → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e117 x) → False :=
  fun n93 n97 p113 p123 n43 p76 n157 n119 n159 p63 n137 n135 n117 =>
  let n101 : ¬ e101 x := fun p101 => c922 h p101 p113
  let n280 : ¬ e280 x := fun p280 => c1243 h p123 p280
  let n272 : ¬ e272 x := fun p272 => c1240 h p123 p272
  let n268 : ¬ e268 x := fun p268 => c1238 h p123 p268
  let n143 : ¬ e143 x := fun p143 => c1217 h p123 p143
  let n120 : ¬ e120 x := fun p120 => c1169 h p120 p123
  let n104 : ¬ e104 x := fun p104 => c995 h p104 p123
  let n103 : ¬ e103 x := fun p103 => c970 h p103 p123
  let n99 : ¬ e99 x := fun p99 => c912 h p99 p123
  let n96 : ¬ e96 x := fun p96 => c883 h p96 p123
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n141 : ¬ e141 x := fun p141 => c5204 h p141 n93 n97 p113 n280 n120 n104 n103 n99 n96 n95 p76 n157 n119 n159 n42 n39 n137 n117
  let n102 : ¬ e102 x := fun p102 => c5200 h p102 n141 n93 n101 n280 n272 n268 n143 n103 n95 n279 n157 n119 n159 n135 n117
  let p40 : e40 x := Classical.byContradiction fun n40 => c5201 h n141 n40 n93 p113 p123 n43 p76 n157 n119 n159 p63 n135 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  c224 h p40 p94

theorem c5206 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e43 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n173 n43 n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5165 h n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p123 : e123 x := Classical.byContradiction fun n123 => c5198 h n123 n173 n43 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n91 : ¬ e91 x := fun p91 => c784 h p91 p123
  let n99 : ¬ e99 x := fun p99 => c912 h p99 p123
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  let n131 : ¬ e131 x := fun p131 => c1213 h p123 p131
  let n266 : ¬ e266 x := fun p266 => c1237 h p123 p266
  let n270 : ¬ e270 x := fun p270 => c1239 h p123 p270
  let n276 : ¬ e276 x := fun p276 => c1241 h p123 p276
  let n278 : ¬ e278 x := fun p278 => c1242 h p123 p278
  let n280 : ¬ e280 x := fun p280 => c1243 h p123 p280
  let n18 : ¬ e18 x := fun p18 => c2374 h p18 p76 p123
  let n16 : ¬ e16 x := fun p16 => c4392 h p123 n277 n275 n109 n119 n159 n279 n115 n151 n157 n117 n153 p16
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n17 : ¬ e17 x := fun p17 => c2365 h p17 p113 p123
  let n97 : ¬ e97 x := fun p97 => c5203 h p97 n17 p113 n16 n18
  let p93 : e93 x := Classical.byContradiction fun n93 => c5205 h n93 n97 p113 p123 n43 p76 n157 n119 n159 p63 n137 n135 n117
  let n89 : ¬ e89 x := fun p89 => c780 h p89 p93
  let n129 : ¬ e129 x := fun p129 => c801 h p93 p129
  let n265 : ¬ e265 x := fun p265 => c816 h p93 p265
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  c3633 h n265 n270 n269 n111 n99 n266 n276 n137 n131 n97 n89 n129 n109 n91 n151 n275

theorem c5207 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → e76 x → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e54 x) → (¬ e42 x) → (¬ e39 x) → (¬ e135 x) → (¬ e117 x) → False :=
  fun p173 p76 n157 n119 n159 n54 n42 n39 n135 n117 =>
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n93 : ¬ e93 x := fun p93 => c807 h p93 p173
  let n95 : ¬ e95 x := fun p95 => c863 h p95 p173
  let n96 : ¬ e96 x := fun p96 => c892 h p96 p173
  let n101 : ¬ e101 x := fun p101 => c934 h p101 p173
  let n103 : ¬ e103 x := fun p103 => c982 h p103 p173
  let n104 : ¬ e104 x := fun p104 => c1010 h p104 p173
  let n120 : ¬ e120 x := fun p120 => c1181 h p120 p173
  let n136 : ¬ e136 x := fun p136 => c1436 h p136 p173
  let n141 : ¬ e141 x := fun p141 => c1522 h p141 p173
  let n143 : ¬ e143 x := fun p143 => c1571 h p143 p173
  let n144 : ¬ e144 x := fun p144 => c1590 h p144 p173
  let n160 : ¬ e160 x := fun p160 => c1776 h p160 p173
  let n268 : ¬ e268 x := fun p268 => c1859 h p173 p268
  let n272 : ¬ e272 x := fun p272 => c1860 h p173 p272
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let n102 : ¬ e102 x := fun p102 => c5200 h p102 n141 n93 n101 n280 n272 n268 n143 n103 n95 n279 n157 n119 n159 n135 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let p142 : e142 x := Classical.byContradiction fun n142 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let p271 : e271 x := Classical.byContradiction fun n271 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c1559 h p142 p271

theorem c5208 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → e63 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n175 n157 n151 p63 n137 n135 n309 n308 n117 =>
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n307 : ¬ e307 x := fun p307 => c5083 h n64 p307 n109 n157 n151 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let p76 : e76 x := Classical.byContradiction fun n76 => c5165 h n76 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n173 : ¬ e173 x := fun p173 => c5207 h p173 p76 n157 n119 n159 n54 n42 n39 n135 n117
  let p43 : e43 x := Classical.byContradiction fun n43 => c5206 h n173 n43 n175 n157 n151 p63 n137 n135 n309 n308 n117
  let n127 : ¬ e127 x := fun p127 => c311 h p43 p127
  let n302 : ¬ e302 x := fun p302 => c4990 h p43 n127 p302 n175 n109 n151 n135 n308
  c5053 h p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308

theorem c5209 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e300 x) → (¬ e298 x) → (¬ e296 x) → (¬ e295 x) → (¬ e199 x) → (¬ e195 x) → (¬ e191 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e189 x) → (¬ e109 x) → (¬ e117 x) → False :=
  fun p153 n300 n298 n296 n295 n199 n195 n191 n115 n111 n119 n189 n109 n117 =>
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300

theorem c5210 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e153 x) → e175 x → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e64 x) → (¬ e42 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n76 n153 p175 n157 n119 n159 n151 n64 n42 n39 n137 n135 n79 n117 =>
  let n239 : ¬ e239 x := fun p239 => c5086 h p239 n39 n76 p175 n119 n157 n42 n159 n135 n79
  c5085 h n239 n64 n153 n76 p175 n119 n157 n159 n151 n137 n79 n117

theorem c5211 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun n137 n135 n309 n308 n117 p1 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p63 : e63 x := Classical.byContradiction fun n63 => c5096 h n63 n137 n135 n309 n308 n117 p1
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n42 : ¬ e42 x := fun p42 => c271 h p42 p63
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n275 : ¬ e275 x := fun p275 => c549 h p63 p275
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n151 : ¬ e151 x := fun p151 => c5106 h p151 n137 n135 n309 n308 n117 p1
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n157 : ¬ e157 x := fun p157 => c5131 h p157 n137 n135 n309 n308 n117 p1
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
  let n295 : ¬ e295 x := fun p295 => c1885 h p175 p295
  let n296 : ¬ e296 x := fun p296 => c1886 h p175 p296
  let n298 : ¬ e298 x := fun p298 => c1887 h p175 p298
  let n300 : ¬ e300 x := fun p300 => c1888 h p175 p300
  let n316 : ¬ e316 x := fun p316 => c1890 h p175 p316
  let n318 : ¬ e318 x := fun p318 => c1891 h p175 p318
  let n153 : ¬ e153 x := fun p153 => c5209 h p153 n300 n298 n296 n295 n199 n195 n191 n115 n111 n119 n189 n109 n117
  let p76 : e76 x := Classical.byContradiction fun n76 => c5210 h n76 n153 p175 n157 n119 n159 n151 n64 n42 n39 n137 n135 n79 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n277 : ¬ e277 x := fun p277 => c2505 h p63 p76 p277
  let n113 : ¬ e113 x := fun p113 => c4848 h p113 n318 n199 n195 n191 n316 n155 n153 n319 n197 n157 n159 n151 n315 n189
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c5212 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e137 x → (¬ e79 x) → (¬ e117 x) → e1 x → False :=
  fun p157 p137 n79 n117 p1 =>
  let n220 : ¬ e220 x := fun p220 => c1454 h p137 p220
  let n212 : ¬ e212 x := fun p212 => c1453 h p137 p212
  let n208 : ¬ e208 x := fun p208 => c1452 h p137 p208
  let n120 : ¬ e120 x := fun p120 => c1174 h p120 p137
  let n119 : ¬ e119 x := fun p119 => c1152 h p119 p137
  let n104 : ¬ e104 x := fun p104 => c1002 h p104 p137
  let n103 : ¬ e103 x := fun p103 => c975 h p103 p137
  let n101 : ¬ e101 x := fun p101 => c927 h p101 p137
  let n96 : ¬ e96 x := fun p96 => c888 h p96 p137
  let n95 : ¬ e95 x := fun p95 => c859 h p95 p137
  let n93 : ¬ e93 x := fun p93 => c803 h p93 p137
  let n78 : ¬ e78 x := fun p78 => c712 h p78 p137
  let n55 : ¬ e55 x := fun p55 => c469 h p55 p137
  let n54 : ¬ e54 x := fun p54 => c451 h p54 p137
  let n52 : ¬ e52 x := fun p52 => c423 h p52 p137
  let n44 : ¬ e44 x := fun p44 => c346 h p44 p137
  let n43 : ¬ e43 x := fun p43 => c314 h p43 p137
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  let n40 : ¬ e40 x := fun p40 => c231 h p40 p137
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n77 : ¬ e77 x := fun p77 => c2257 h p1 p77 p157
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n102 : ¬ e102 x := fun p102 => c2460 h p41 p102 p157
  c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117

theorem c5214 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e41 x) → (¬ e75 x) → (¬ e76 x) → e137 x → (¬ e79 x) → False :=
  fun p239 n41 n75 n76 p137 n79 =>
  let n78 : ¬ e78 x := fun p78 => c712 h p78 p137
  let n55 : ¬ e55 x := fun p55 => c469 h p55 p137
  let n54 : ¬ e54 x := fun p54 => c451 h p54 p137
  let n52 : ¬ e52 x := fun p52 => c423 h p52 p137
  let n44 : ¬ e44 x := fun p44 => c346 h p44 p137
  let n43 : ¬ e43 x := fun p43 => c314 h p43 p137
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  let n40 : ¬ e40 x := fun p40 => c231 h p40 p137
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  c4140 h p239 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42

theorem c5215 {x : ℕ → ℤ} (h : OddEvenBad x) : e279 x → (¬ e153 x) → (¬ e63 x) → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → e137 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun p279 n153 n63 n75 n76 n157 p137 n79 n117 =>
  let n276 : ¬ e276 x := fun p276 => c1463 h p137 p276
  let n151 : ¬ e151 x := fun p151 => c1446 h p137 p151
  let n115 : ¬ e115 x := fun p115 => c1117 h p115 p137
  let n280 : ¬ e280 x := fun p280 => c1465 h p137 p280
  let n155 : ¬ e155 x := fun p155 => c1448 h p137 p155
  let n119 : ¬ e119 x := fun p119 => c1152 h p119 p137
  let n278 : ¬ e278 x := fun p278 => c1464 h p137 p278
  let n159 : ¬ e159 x := fun p159 => c1450 h p137 p159
  let n111 : ¬ e111 x := fun p111 => c1054 h p111 p137
  let n70 : ¬ e70 x := fun p70 => c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153
  let n240 : ¬ e240 x := fun p240 => c1460 h p137 p240
  let n238 : ¬ e238 x := fun p238 => c1459 h p137 p238
  let n236 : ¬ e236 x := fun p236 => c1458 h p137 p236
  let n235 : ¬ e235 x := fun p235 => c1457 h p137 p235
  let n220 : ¬ e220 x := fun p220 => c1454 h p137 p220
  let n212 : ¬ e212 x := fun p212 => c1453 h p137 p212
  let n208 : ¬ e208 x := fun p208 => c1452 h p137 p208
  let n160 : ¬ e160 x := fun p160 => c1451 h p137 p160
  let n156 : ¬ e156 x := fun p156 => c1449 h p137 p156
  let n152 : ¬ e152 x := fun p152 => c1447 h p137 p152
  let n120 : ¬ e120 x := fun p120 => c1174 h p120 p137
  let n104 : ¬ e104 x := fun p104 => c1002 h p104 p137
  let n103 : ¬ e103 x := fun p103 => c975 h p103 p137
  let n101 : ¬ e101 x := fun p101 => c927 h p101 p137
  let n96 : ¬ e96 x := fun p96 => c888 h p96 p137
  let n95 : ¬ e95 x := fun p95 => c859 h p95 p137
  let n93 : ¬ e93 x := fun p93 => c803 h p93 p137
  let n78 : ¬ e78 x := fun p78 => c712 h p78 p137
  let n73 : ¬ e73 x := fun p73 => c662 h p73 p137
  let n66 : ¬ e66 x := fun p66 => c571 h p66 p137
  let n55 : ¬ e55 x := fun p55 => c469 h p55 p137
  let n54 : ¬ e54 x := fun p54 => c451 h p54 p137
  let n52 : ¬ e52 x := fun p52 => c423 h p52 p137
  let n44 : ¬ e44 x := fun p44 => c346 h p44 p137
  let n43 : ¬ e43 x := fun p43 => c314 h p43 p137
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  let n40 : ¬ e40 x := fun p40 => c231 h p40 p137
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n102 : ¬ e102 x := fun p102 => c962 h p102 p279
  let n154 : ¬ e154 x := fun p154 => c1724 h p154 p279
  let n41 : ¬ e41 x := fun p41 => c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  let n239 : ¬ e239 x := fun p239 => c5214 h p239 n41 n75 n76 p137 n79
  let p64 : e64 x := Classical.byContradiction fun n64 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  c4163 h n75 n154 n160 n159 n156 n155 n152 n150 n80 n78 n72 n69 n66 n56 n55 n54 n52 n44 n40 n39 n79 n151 n157 n41 n43 n76 n153 n63 n42

theorem c5216 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e63 x) → (¬ e76 x) → (¬ e157 x) → e137 x → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n153 n63 n76 n157 p137 n135 n79 n117 =>
  let n212 : ¬ e212 x := fun p212 => c1453 h p137 p212
  let n232 : ¬ e232 x := fun p232 => c1456 h p137 p232
  let n119 : ¬ e119 x := fun p119 => c1152 h p119 p137
  let n159 : ¬ e159 x := fun p159 => c1450 h p137 p159
  let n228 : ¬ e228 x := fun p228 => c1455 h p137 p228
  let n43 : ¬ e43 x := fun p43 => c314 h p43 p137
  let n103 : ¬ e103 x := fun p103 => c975 h p103 p137
  let n55 : ¬ e55 x := fun p55 => c469 h p55 p137
  let n268 : ¬ e268 x := fun p268 => c1461 h p137 p268
  let n240 : ¬ e240 x := fun p240 => c1460 h p137 p240
  let n143 : ¬ e143 x := fun p143 => c1443 h p137 p143
  let n52 : ¬ e52 x := fun p52 => c423 h p52 p137
  let n272 : ¬ e272 x := fun p272 => c1462 h p137 p272
  let n101 : ¬ e101 x := fun p101 => c927 h p101 p137
  let n220 : ¬ e220 x := fun p220 => c1454 h p137 p220
  let n141 : ¬ e141 x := fun p141 => c1442 h p137 p141
  let n208 : ¬ e208 x := fun p208 => c1452 h p137 p208
  let n280 : ¬ e280 x := fun p280 => c1465 h p137 p280
  let n95 : ¬ e95 x := fun p95 => c859 h p95 p137
  let n40 : ¬ e40 x := fun p40 => c231 h p40 p137
  let n75 : ¬ e75 x := fun p75 => c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let n278 : ¬ e278 x := fun p278 => c1464 h p137 p278
  let n276 : ¬ e276 x := fun p276 => c1463 h p137 p276
  let n238 : ¬ e238 x := fun p238 => c1459 h p137 p238
  let n236 : ¬ e236 x := fun p236 => c1458 h p137 p236
  let n235 : ¬ e235 x := fun p235 => c1457 h p137 p235
  let n160 : ¬ e160 x := fun p160 => c1451 h p137 p160
  let n156 : ¬ e156 x := fun p156 => c1449 h p137 p156
  let n155 : ¬ e155 x := fun p155 => c1448 h p137 p155
  let n152 : ¬ e152 x := fun p152 => c1447 h p137 p152
  let n151 : ¬ e151 x := fun p151 => c1446 h p137 p151
  let n120 : ¬ e120 x := fun p120 => c1174 h p120 p137
  let n115 : ¬ e115 x := fun p115 => c1117 h p115 p137
  let n111 : ¬ e111 x := fun p111 => c1054 h p111 p137
  let n104 : ¬ e104 x := fun p104 => c1002 h p104 p137
  let n96 : ¬ e96 x := fun p96 => c888 h p96 p137
  let n93 : ¬ e93 x := fun p93 => c803 h p93 p137
  let n78 : ¬ e78 x := fun p78 => c712 h p78 p137
  let n73 : ¬ e73 x := fun p73 => c662 h p73 p137
  let n66 : ¬ e66 x := fun p66 => c571 h p66 p137
  let n54 : ¬ e54 x := fun p54 => c451 h p54 p137
  let n44 : ¬ e44 x := fun p44 => c346 h p44 p137
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n70 : ¬ e70 x := fun p70 => c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153
  let n279 : ¬ e279 x := fun p279 => c5215 h p279 n153 n63 n75 n76 n157 p137 n79 n117
  let n102 : ¬ e102 x := fun p102 => c5200 h p102 n141 n93 n101 n280 n272 n268 n143 n103 n95 n279 n157 n119 n159 n135 n117
  let n41 : ¬ e41 x := fun p41 => c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  let n239 : ¬ e239 x := fun p239 => c5214 h p239 n41 n75 n76 p137 n79
  let p64 : e64 x := Classical.byContradiction fun n64 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let p154 : e154 x := Classical.byContradiction fun n154 => c4163 h n75 n154 n160 n159 n156 n155 n152 n150 n80 n78 n72 n69 n66 n56 n55 n54 n52 n44 n40 n39 n79 n151 n157 n41 n43 n76 n153 n63 n42
  c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153

theorem c5217 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → (¬ e280 x) → (¬ e272 x) → (¬ e268 x) → (¬ e240 x) → (¬ e232 x) → (¬ e228 x) → (¬ e160 x) → (¬ e159 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e119 x) → (¬ e103 x) → (¬ e101 x) → (¬ e95 x) → (¬ e93 x) → (¬ e78 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e43 x) → (¬ e42 x) → (¬ e40 x) → (¬ e39 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p153 n75 n76 n157 n280 n272 n268 n240 n232 n228 n160 n159 n144 n143 n141 n119 n103 n101 n95 n93 n78 n55 n54 n52 n43 n42 n40 n39 n135 n79 n117 =>
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let n267 : ¬ e267 x := fun p267 => c2115 h p231 p267
  let n271 : ¬ e271 x := fun p271 => c2116 h p231 p271
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c5218 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e157 x) → e137 x → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n76 n157 p137 n135 n79 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1465 h p137 p280
  let n278 : ¬ e278 x := fun p278 => c1464 h p137 p278
  let n276 : ¬ e276 x := fun p276 => c1463 h p137 p276
  let n272 : ¬ e272 x := fun p272 => c1462 h p137 p272
  let n268 : ¬ e268 x := fun p268 => c1461 h p137 p268
  let n240 : ¬ e240 x := fun p240 => c1460 h p137 p240
  let n238 : ¬ e238 x := fun p238 => c1459 h p137 p238
  let n236 : ¬ e236 x := fun p236 => c1458 h p137 p236
  let n235 : ¬ e235 x := fun p235 => c1457 h p137 p235
  let n232 : ¬ e232 x := fun p232 => c1456 h p137 p232
  let n228 : ¬ e228 x := fun p228 => c1455 h p137 p228
  let n220 : ¬ e220 x := fun p220 => c1454 h p137 p220
  let n212 : ¬ e212 x := fun p212 => c1453 h p137 p212
  let n208 : ¬ e208 x := fun p208 => c1452 h p137 p208
  let n160 : ¬ e160 x := fun p160 => c1451 h p137 p160
  let n159 : ¬ e159 x := fun p159 => c1450 h p137 p159
  let n155 : ¬ e155 x := fun p155 => c1448 h p137 p155
  let n151 : ¬ e151 x := fun p151 => c1446 h p137 p151
  let n144 : ¬ e144 x := fun p144 => c1444 h p137 p144
  let n143 : ¬ e143 x := fun p143 => c1443 h p137 p143
  let n141 : ¬ e141 x := fun p141 => c1442 h p137 p141
  let n120 : ¬ e120 x := fun p120 => c1174 h p120 p137
  let n119 : ¬ e119 x := fun p119 => c1152 h p119 p137
  let n115 : ¬ e115 x := fun p115 => c1117 h p115 p137
  let n111 : ¬ e111 x := fun p111 => c1054 h p111 p137
  let n104 : ¬ e104 x := fun p104 => c1002 h p104 p137
  let n103 : ¬ e103 x := fun p103 => c975 h p103 p137
  let n101 : ¬ e101 x := fun p101 => c927 h p101 p137
  let n96 : ¬ e96 x := fun p96 => c888 h p96 p137
  let n95 : ¬ e95 x := fun p95 => c859 h p95 p137
  let n93 : ¬ e93 x := fun p93 => c803 h p93 p137
  let n78 : ¬ e78 x := fun p78 => c712 h p78 p137
  let n73 : ¬ e73 x := fun p73 => c662 h p73 p137
  let n55 : ¬ e55 x := fun p55 => c469 h p55 p137
  let n54 : ¬ e54 x := fun p54 => c451 h p54 p137
  let n52 : ¬ e52 x := fun p52 => c423 h p52 p137
  let n43 : ¬ e43 x := fun p43 => c314 h p43 p137
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  let n40 : ¬ e40 x := fun p40 => c231 h p40 p137
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n75 : ¬ e75 x := fun p75 => c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let n153 : ¬ e153 x := fun p153 => c5217 h p153 n75 n76 n157 n280 n272 n268 n240 n232 n228 n160 n159 n144 n143 n141 n119 n103 n101 n95 n93 n78 n55 n54 n52 n43 n42 n40 n39 n135 n79 n117
  let p63 : e63 x := Classical.byContradiction fun n63 => c5216 h n153 n63 n76 n157 p137 n135 n79 n117
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let p239 : e239 x := Classical.byContradiction fun n239 => c4836 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n235 n76 n157 n119 n240 n159 n151 n64 n117 n79
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let p41 : e41 x := Classical.byContradiction fun n41 => c5214 h p239 n41 n75 n76 p137 n79
  c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117

theorem c5219 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun n135 n309 n308 n117 p1 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p137 : e137 x := Classical.byContradiction fun n137 => c5211 h n137 n135 n309 n308 n117 p1
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  let n54 : ¬ e54 x := fun p54 => c451 h p54 p137
  let n78 : ¬ e78 x := fun p78 => c712 h p78 p137
  let n93 : ¬ e93 x := fun p93 => c803 h p93 p137
  let n95 : ¬ e95 x := fun p95 => c859 h p95 p137
  let n96 : ¬ e96 x := fun p96 => c888 h p96 p137
  let n101 : ¬ e101 x := fun p101 => c927 h p101 p137
  let n103 : ¬ e103 x := fun p103 => c975 h p103 p137
  let n104 : ¬ e104 x := fun p104 => c1002 h p104 p137
  let n119 : ¬ e119 x := fun p119 => c1152 h p119 p137
  let n120 : ¬ e120 x := fun p120 => c1174 h p120 p137
  let n136 : ¬ e136 x := fun p136 => c1433 h p136 p137
  let n141 : ¬ e141 x := fun p141 => c1442 h p137 p141
  let n143 : ¬ e143 x := fun p143 => c1443 h p137 p143
  let n144 : ¬ e144 x := fun p144 => c1444 h p137 p144
  let n159 : ¬ e159 x := fun p159 => c1450 h p137 p159
  let n160 : ¬ e160 x := fun p160 => c1451 h p137 p160
  let n268 : ¬ e268 x := fun p268 => c1461 h p137 p268
  let n272 : ¬ e272 x := fun p272 => c1462 h p137 p272
  let n280 : ¬ e280 x := fun p280 => c1465 h p137 p280
  let n157 : ¬ e157 x := fun p157 => c5212 h p157 p137 n79 n117 p1
  let p76 : e76 x := Classical.byContradiction fun n76 => c5218 h n76 n157 p137 n135 n79 n117
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n102 : ¬ e102 x := fun p102 => c5200 h p102 n141 n93 n101 n280 n272 n268 n143 n103 n95 n279 n157 n119 n159 n135 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let p142 : e142 x := Classical.byContradiction fun n142 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let p271 : e271 x := Classical.byContradiction fun n271 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c1559 h p142 p271

theorem c5220 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e64 x) → (¬ e109 x) → (¬ e77 x) → (¬ e53 x) → (¬ e113 x) → (¬ e80 x) → (¬ e76 x) → (¬ e75 x) → (¬ e74 x) → (¬ e70 x) → (¬ e69 x) → (¬ e52 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun n63 n64 n109 n77 n53 n113 n80 n76 n75 n74 n70 n69 n52 p135 n79 n117 =>
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n116 : ¬ e116 x := fun p116 => c1131 h p116 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n112 : ¬ e112 x := fun p112 => c1079 h p112 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n68 : ¬ e68 x := fun p68 => c603 h p68 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n41 : ¬ e41 x := fun p41 => c4957 h n72 n69 n116 n112 n120 p41 n113 n73 n80 n70 n78 n75 n115 n111 n64 n119 n77 n76 n109 n63 n79 n117
  c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63

theorem c5221 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e294 x) → (¬ e292 x) → (¬ e187 x) → (¬ e183 x) → (¬ e282 x) → (¬ e83 x) → (¬ e293 x) → (¬ e291 x) → (¬ e81 x) → (¬ e105 x) → (¬ e101 x) → e135 x → False :=
  fun p193 n294 n292 n187 n183 n282 n83 n293 n291 n81 n105 n101 p135 =>
  let n281 : ¬ e281 x := fun p281 => c1428 h p135 p281
  let n163 : ¬ e163 x := fun p163 => c1390 h p135 p163
  let n161 : ¬ e161 x := fun p161 => c1389 h p135 p161
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n181 : ¬ e181 x := fun p181 => c1939 h p181 p193
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c5222 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → (¬ e195 x) → (¬ e304 x) → (¬ e199 x) → (¬ e191 x) → (¬ e83 x) → (¬ e317 x) → (¬ e311 x) → (¬ e293 x) → (¬ e291 x) → (¬ e81 x) → (¬ e257 x) → (¬ e189 x) → (¬ e45 x) → (¬ e64 x) → e157 x → e135 x → (¬ e79 x) → False :=
  fun p302 n195 n304 n199 n191 n83 n317 n311 n293 n291 n81 n257 n189 n45 n64 p157 p135 n79 =>
  let n259 : ¬ e259 x := fun p259 => c1757 h p157 p259
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n303 : ¬ e303 x := fun p303 => c1432 h p135 p303
  let n255 : ¬ e255 x := fun p255 => c1419 h p135 p255
  let n178 : ¬ e178 x := fun p178 => c1399 h p135 p178
  let n177 : ¬ e177 x := fun p177 => c1398 h p135 p177
  let n167 : ¬ e167 x := fun p167 => c1393 h p135 p167
  let n165 : ¬ e165 x := fun p165 => c1391 h p135 p165
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n127 : ¬ e127 x := fun p127 => c1275 h p127 p135
  let n125 : ¬ e125 x := fun p125 => c1246 h p125 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n183 : ¬ e183 x := fun p183 => c2712 h p157 p183 p302
  let n187 : ¬ e187 x := fun p187 => c2713 h p157 p187 p302
  let n292 : ¬ e292 x := fun p292 => c2718 h p157 p292 p302
  let n294 : ¬ e294 x := fun p294 => c2719 h p157 p294 p302
  let n193 : ¬ e193 x := fun p193 => c5221 h p193 n294 n292 n187 n183 n282 n83 n293 n291 n81 n105 n101 p135
  let p181 : e181 x := Classical.byContradiction fun n181 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n186 : ¬ e186 x := fun p186 => c1936 h p181 p186
  let n188 : ¬ e188 x := fun p188 => c1938 h p181 p188
  let n200 : ¬ e200 x := fun p200 => c1943 h p181 p200
  let n258 : ¬ e258 x := fun p258 => c1945 h p181 p258
  let n260 : ¬ e260 x := fun p260 => c1946 h p181 p260
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n180 : ¬ e180 x := fun p180 => c1934 h p180 p256
  let n179 : ¬ e179 x := fun p179 => c1924 h p179 p256
  c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200

theorem c5223 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e183 x) → (¬ e302 x) → (¬ e311 x) → (¬ e301 x) → (¬ e313 x) → (¬ e145 x) → (¬ e141 x) → e135 x → False :=
  fun p193 n183 n302 n311 n301 n313 n145 n141 p135 =>
  let n163 : ¬ e163 x := fun p163 => c1390 h p135 p163
  let n161 : ¬ e161 x := fun p161 => c1389 h p135 p161
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n181 : ¬ e181 x := fun p181 => c1939 h p181 p193
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n187 : ¬ e187 x := fun p187 => c2012 h p187 p193
  let n312 : ¬ e312 x := fun p312 => c2060 h p193 p312
  let n314 : ¬ e314 x := fun p314 => c2061 h p193 p314
  c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314

theorem c5224 {x : ℕ → ℤ} (h : OddEvenBad x) : e318 x → (¬ e181 x) → (¬ e193 x) → (¬ e183 x) → (¬ e195 x) → (¬ e30 x) → (¬ e27 x) → (¬ e168 x) → (¬ e194 x) → (¬ e69 x) → e135 x → False :=
  fun p318 n181 n193 n183 n195 n30 n27 n168 n194 n69 p135 =>
  let n167 : ¬ e167 x := fun p167 => c1393 h p135 p167
  let n166 : ¬ e166 x := fun p166 => c1392 h p135 p166
  let n165 : ¬ e165 x := fun p165 => c1391 h p135 p165
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n182 : ¬ e182 x := fun p182 => c1965 h p182 p318
  let n184 : ¬ e184 x := fun p184 => c2001 h p184 p318
  let n196 : ¬ e196 x := fun p196 => c2075 h p196 p318
  c3033 h n194 n27 n195 n196 n167 n165 n69 n166 n168 n72 n181 n182 n54 n183 n184 n30 n193

theorem c5225 {x : ℕ → ℤ} (h : OddEvenBad x) : e312 x → e93 x → False :=
  fun p312 p93 =>
  let n13 : ¬ e13 x := fun p13 => c2322 h p13 p93 p312
  let n10 : ¬ e10 x := fun p10 => c2276 h p10 p93 p312
  let n11 : ¬ e11 x := fun p11 => c2305 h p11 p93 p312
  c2773 h n11 n10 n13

theorem c5226 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e181 x) → (¬ e193 x) → (¬ e183 x) → (¬ e195 x) → (¬ e304 x) → (¬ e312 x) → (¬ e317 x) → (¬ e311 x) → (¬ e30 x) → (¬ e27 x) → (¬ e168 x) → (¬ e194 x) → (¬ e153 x) → (¬ e141 x) → (¬ e69 x) → e135 x → False :=
  fun n181 n193 n183 n195 n304 n312 n317 n311 n30 n27 n168 n194 n153 n141 n69 p135 =>
  let n303 : ¬ e303 x := fun p303 => c1432 h p135 p303
  let n167 : ¬ e167 x := fun p167 => c1393 h p135 p167
  let n165 : ¬ e165 x := fun p165 => c1391 h p135 p165
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n127 : ¬ e127 x := fun p127 => c1275 h p127 p135
  let n125 : ¬ e125 x := fun p125 => c1246 h p125 p135
  let n318 : ¬ e318 x := fun p318 => c5224 h p318 n181 n193 n183 n195 n30 n27 n168 n194 n69 p135
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c5227 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → (¬ e302 x) → (¬ e195 x) → (¬ e304 x) → (¬ e199 x) → (¬ e191 x) → (¬ e312 x) → (¬ e317 x) → (¬ e311 x) → (¬ e301 x) → (¬ e30 x) → (¬ e27 x) → (¬ e168 x) → (¬ e257 x) → (¬ e194 x) → (¬ e189 x) → (¬ e45 x) → (¬ e64 x) → (¬ e313 x) → (¬ e259 x) → (¬ e198 x) → (¬ e197 x) → (¬ e153 x) → (¬ e145 x) → (¬ e141 x) → (¬ e76 x) → (¬ e75 x) → (¬ e70 x) → (¬ e69 x) → (¬ e57 x) → e135 x → (¬ e79 x) → False :=
  fun n183 n302 n195 n304 n199 n191 n312 n317 n311 n301 n30 n27 n168 n257 n194 n189 n45 n64 n313 n259 n198 n197 n153 n145 n141 n76 n75 n70 n69 n57 p135 n79 =>
  let n255 : ¬ e255 x := fun p255 => c1419 h p135 p255
  let n178 : ¬ e178 x := fun p178 => c1399 h p135 p178
  let n177 : ¬ e177 x := fun p177 => c1398 h p135 p177
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n193 : ¬ e193 x := fun p193 => c5223 h p193 n183 n302 n311 n301 n313 n145 n141 p135
  let p181 : e181 x := Classical.byContradiction fun n181 => c5226 h n181 n193 n183 n195 n304 n312 n317 n311 n30 n27 n168 n194 n153 n141 n69 p135
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n186 : ¬ e186 x := fun p186 => c1936 h p181 p186
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n188 : ¬ e188 x := fun p188 => c1938 h p181 p188
  let n200 : ¬ e200 x := fun p200 => c1943 h p181 p200
  let n258 : ¬ e258 x := fun p258 => c1945 h p181 p258
  let n260 : ¬ e260 x := fun p260 => c1946 h p181 p260
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n179 : ¬ e179 x := fun p179 => c1924 h p179 p256
  let n180 : ¬ e180 x := fun p180 => c1934 h p180 p256
  c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200

theorem c5228 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e195 x) → (¬ e304 x) → (¬ e199 x) → (¬ e191 x) → (¬ e312 x) → (¬ e83 x) → (¬ e317 x) → (¬ e311 x) → (¬ e293 x) → (¬ e291 x) → (¬ e301 x) → (¬ e81 x) → (¬ e30 x) → (¬ e27 x) → (¬ e168 x) → (¬ e257 x) → (¬ e194 x) → (¬ e189 x) → (¬ e45 x) → (¬ e64 x) → e157 x → e135 x → (¬ e79 x) → False :=
  fun n195 n304 n199 n191 n312 n83 n317 n311 n293 n291 n301 n81 n30 n27 n168 n257 n194 n189 n45 n64 p157 p135 n79 =>
  let n313 : ¬ e313 x := fun p313 => c2665 h p135 p157 p313
  let n259 : ¬ e259 x := fun p259 => c1757 h p157 p259
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n145 : ¬ e145 x := fun p145 => c1597 h p145 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n255 : ¬ e255 x := fun p255 => c1419 h p135 p255
  let n178 : ¬ e178 x := fun p178 => c1399 h p135 p178
  let n177 : ¬ e177 x := fun p177 => c1398 h p135 p177
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n302 : ¬ e302 x := fun p302 => c5222 h p302 n195 n304 n199 n191 n83 n317 n311 n293 n291 n81 n257 n189 n45 n64 p157 p135 n79
  let p183 : e183 x := Classical.byContradiction fun n183 => c5227 h n183 n302 n195 n304 n199 n191 n312 n317 n311 n301 n30 n27 n168 n257 n194 n189 n45 n64 n313 n259 n198 n197 n153 n145 n141 n76 n75 n70 n69 n57 p135 n79
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n186 : ¬ e186 x := fun p186 => c1968 h p183 p186
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n188 : ¬ e188 x := fun p188 => c1970 h p183 p188
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n200 : ¬ e200 x := fun p200 => c1975 h p183 p200
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n179 : ¬ e179 x := fun p179 => c1924 h p179 p256
  let n180 : ¬ e180 x := fun p180 => c1934 h p180 p256
  c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200

theorem c5229 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → (¬ e199 x) → e28 x → (¬ e39 x) → e157 x → e135 x → False :=
  fun p195 n199 p28 n39 p157 p135 =>
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n175 : ¬ e175 x := fun p175 => c1397 h p135 p175
  let n174 : ¬ e174 x := fun p174 => c1396 h p135 p174
  let n173 : ¬ e173 x := fun p173 => c1395 h p135 p173
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n181 : ¬ e181 x := fun p181 => c1940 h p181 p195
  let n182 : ¬ e182 x := fun p182 => c1960 h p182 p195
  let n183 : ¬ e183 x := fun p183 => c1972 h p183 p195
  let n200 : ¬ e200 x := fun p200 => c2067 h p195 p200
  let n176 : ¬ e176 x := fun p176 => c2710 h p157 p176 p195
  let n184 : ¬ e184 x := fun p184 => c2424 h p28 p184 p195
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c5230 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e181 x) → (¬ e248 x) → (¬ e183 x) → (¬ e251 x) → (¬ e260 x) → (¬ e314 x) → (¬ e302 x) → (¬ e195 x) → (¬ e199 x) → (¬ e312 x) → (¬ e311 x) → (¬ e301 x) → (¬ e247 x) → (¬ e30 x) → (¬ e27 x) → (¬ e40 x) → (¬ e168 x) → (¬ e194 x) → (¬ e313 x) → (¬ e259 x) → (¬ e197 x) → (¬ e145 x) → (¬ e141 x) → (¬ e76 x) → (¬ e69 x) → (¬ e52 x) → e135 x → (¬ e79 x) → False :=
  fun n181 n248 n183 n251 n260 n314 n302 n195 n199 n312 n311 n301 n247 n30 n27 n40 n168 n194 n313 n259 n197 n145 n141 n76 n69 n52 p135 n79 =>
  let n193 : ¬ e193 x := fun p193 => c5223 h p193 n183 n302 n311 n301 n313 n145 n141 p135
  let n175 : ¬ e175 x := fun p175 => c1397 h p135 p175
  let n173 : ¬ e173 x := fun p173 => c1395 h p135 p173
  let n167 : ¬ e167 x := fun p167 => c1393 h p135 p167
  let n166 : ¬ e166 x := fun p166 => c1392 h p135 p166
  let n165 : ¬ e165 x := fun p165 => c1391 h p135 p165
  let n163 : ¬ e163 x := fun p163 => c1390 h p135 p163
  let n161 : ¬ e161 x := fun p161 => c1389 h p135 p161
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let p252 : e252 x := Classical.byContradiction fun n252 => c53 h n40 n173 n247 n43 n175 n248 n52 n181 n251 n55 n183 n252 n76 n197 n259 n79 n199 n260
  let n184 : ¬ e184 x := fun p184 => c1998 h p184 p252
  let n185 : ¬ e185 x := fun p185 => c2007 h p185 p252
  let p187 : e187 x := Classical.byContradiction fun n187 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  let n182 : ¬ e182 x := fun p182 => c1959 h p182 p187
  let n196 : ¬ e196 x := fun p196 => c2014 h p187 p196
  c3033 h n194 n27 n195 n196 n167 n165 n69 n166 n168 n72 n181 n182 n54 n183 n184 n30 n193

theorem c5231 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → (¬ e251 x) → (¬ e179 x) → (¬ e260 x) → (¬ e258 x) → (¬ e314 x) → (¬ e302 x) → (¬ e195 x) → (¬ e199 x) → (¬ e191 x) → (¬ e311 x) → (¬ e30 x) → (¬ e27 x) → e93 x → (¬ e40 x) → (¬ e168 x) → (¬ e257 x) → (¬ e194 x) → (¬ e189 x) → (¬ e45 x) → (¬ e64 x) → (¬ e313 x) → (¬ e259 x) → (¬ e198 x) → (¬ e197 x) → (¬ e145 x) → (¬ e141 x) → (¬ e76 x) → (¬ e75 x) → (¬ e70 x) → (¬ e69 x) → (¬ e57 x) → (¬ e52 x) → e135 x → (¬ e79 x) → False :=
  fun n183 n251 n179 n260 n258 n314 n302 n195 n199 n191 n311 n30 n27 p93 n40 n168 n257 n194 n189 n45 n64 n313 n259 n198 n197 n145 n141 n76 n75 n70 n69 n57 n52 p135 n79 =>
  let n312 : ¬ e312 x := fun p312 => c5225 h p312 p93
  let n301 : ¬ e301 x := fun p301 => c819 h p93 p301
  let n247 : ¬ e247 x := fun p247 => c815 h p93 p247
  let n255 : ¬ e255 x := fun p255 => c1419 h p135 p255
  let n178 : ¬ e178 x := fun p178 => c1399 h p135 p178
  let n177 : ¬ e177 x := fun p177 => c1398 h p135 p177
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n193 : ¬ e193 x := fun p193 => c5223 h p193 n183 n302 n311 n301 n313 n145 n141 p135
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n180 : ¬ e180 x := fun p180 => c1934 h p180 p256
  let n248 : ¬ e248 x := fun p248 => c2621 h p93 p248 p256
  let p181 : e181 x := Classical.byContradiction fun n181 => c5230 h n181 n248 n183 n251 n260 n314 n302 n195 n199 n312 n311 n301 n247 n30 n27 n40 n168 n194 n313 n259 n197 n145 n141 n76 n69 n52 p135 n79
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n186 : ¬ e186 x := fun p186 => c1936 h p181 p186
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n188 : ¬ e188 x := fun p188 => c1938 h p181 p188
  let n200 : ¬ e200 x := fun p200 => c1943 h p181 p200
  c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200

theorem c5232 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e199 x) → (¬ e191 x) → e217 x → (¬ e83 x) → e28 x → (¬ e30 x) → (¬ e27 x) → e93 x → (¬ e40 x) → (¬ e168 x) → (¬ e257 x) → (¬ e194 x) → (¬ e189 x) → (¬ e45 x) → (¬ e39 x) → (¬ e64 x) → e157 x → e135 x → (¬ e79 x) → False :=
  fun n199 n191 p217 n83 p28 n30 n27 p93 n40 n168 n257 n194 n189 n45 n39 n64 p157 p135 n79 =>
  let n312 : ¬ e312 x := fun p312 => c5225 h p312 p93
  let n317 : ¬ e317 x := fun p317 => c2616 h p93 p157 p317
  let n311 : ¬ e311 x := fun p311 => c2615 h p93 p157 p311
  let n293 : ¬ e293 x := fun p293 => c2614 h p93 p157 p293
  let n291 : ¬ e291 x := fun p291 => c2613 h p93 p157 p291
  let n301 : ¬ e301 x := fun p301 => c819 h p93 p301
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n313 : ¬ e313 x := fun p313 => c2665 h p135 p157 p313
  let n259 : ¬ e259 x := fun p259 => c1757 h p157 p259
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n145 : ¬ e145 x := fun p145 => c1597 h p145 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n255 : ¬ e255 x := fun p255 => c1419 h p135 p255
  let n178 : ¬ e178 x := fun p178 => c1399 h p135 p178
  let n177 : ¬ e177 x := fun p177 => c1398 h p135 p177
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n195 : ¬ e195 x := fun p195 => c5229 h p195 n199 p28 n39 p157 p135
  let p304 : e304 x := Classical.byContradiction fun n304 => c5228 h n195 n304 n199 n191 n312 n83 n317 n311 n293 n291 n301 n81 n30 n27 n168 n257 n194 n189 n45 n64 p157 p135 n79
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n314 : ¬ e314 x := fun p314 => c2229 h p304 p314
  let n258 : ¬ e258 x := fun p258 => c2716 h p157 p258 p304
  let n260 : ¬ e260 x := fun p260 => c2717 h p157 p260 p304
  let n179 : ¬ e179 x := fun p179 => c2617 h p93 p179 p304
  let n251 : ¬ e251 x := fun p251 => c2723 h p217 p251 p304
  let p183 : e183 x := Classical.byContradiction fun n183 => c5231 h n183 n251 n179 n260 n258 n314 n302 n195 n199 n191 n311 n30 n27 p93 n40 n168 n257 n194 n189 n45 n64 n313 n259 n198 n197 n145 n141 n76 n75 n70 n69 n57 n52 p135 n79
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n186 : ¬ e186 x := fun p186 => c1968 h p183 p186
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n188 : ¬ e188 x := fun p188 => c1970 h p183 p188
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n200 : ¬ e200 x := fun p200 => c1975 h p183 p200
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let p180 : e180 x := Classical.byContradiction fun n180 => c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200
  c1934 h p180 p256

theorem c5233 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → (¬ e312 x) → (¬ e317 x) → (¬ e311 x) → (¬ e301 x) → (¬ e30 x) → (¬ e27 x) → (¬ e168 x) → (¬ e194 x) → e157 x → e135 x → False :=
  fun p199 n312 n317 n311 n301 n30 n27 n168 n194 p157 p135 =>
  let n313 : ¬ e313 x := fun p313 => c2665 h p135 p157 p313
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n145 : ¬ e145 x := fun p145 => c1597 h p145 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n163 : ¬ e163 x := fun p163 => c1390 h p135 p163
  let n161 : ¬ e161 x := fun p161 => c1389 h p135 p161
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n181 : ¬ e181 x := fun p181 => c1942 h p181 p199
  let n183 : ¬ e183 x := fun p183 => c1974 h p183 p199
  let n185 : ¬ e185 x := fun p185 => c2005 h p185 p199
  let n187 : ¬ e187 x := fun p187 => c2015 h p187 p199
  let n193 : ¬ e193 x := fun p193 => c2056 h p193 p199
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let n302 : ¬ e302 x := fun p302 => c2715 h p157 p199 p302
  let p314 : e314 x := Classical.byContradiction fun n314 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  let p304 : e304 x := Classical.byContradiction fun n304 => c5226 h n181 n193 n183 n195 n304 n312 n317 n311 n30 n27 n168 n194 n153 n141 n69 p135
  c2229 h p304 p314

theorem c5234 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e135 x → (¬ e79 x) → (¬ e117 x) → e1 x → False :=
  fun p157 p135 n79 n117 p1 =>
  let n303 : ¬ e303 x := fun p303 => c1432 h p135 p303
  let n289 : ¬ e289 x := fun p289 => c1430 h p135 p289
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n218 : ¬ e218 x := fun p218 => c1406 h p135 p218
  let n216 : ¬ e216 x := fun p216 => c1405 h p135 p216
  let n212 : ¬ e212 x := fun p212 => c1403 h p135 p212
  let n208 : ¬ e208 x := fun p208 => c1401 h p135 p208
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
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n116 : ¬ e116 x := fun p116 => c1131 h p116 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n108 : ¬ e108 x := fun p108 => c1040 h p108 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n104 : ¬ e104 x := fun p104 => c1000 h p104 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n100 : ¬ e100 x := fun p100 => c920 h p100 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n96 : ¬ e96 x := fun p96 => c887 h p96 p135
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n77 : ¬ e77 x := fun p77 => c2257 h p1 p77 p157
  let n17 : ¬ e17 x := fun p17 => c2368 h p17 p135 p157
  let n18 : ¬ e18 x := fun p18 => c2377 h p18 p135 p157
  let n19 : ¬ e19 x := fun p19 => c2389 h p19 p135 p157
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n64 : ¬ e64 x := fun p64 => c4947 h p64 n77 p157 n42 n79
  let p63 : e63 x := Classical.byContradiction fun n63 => c5220 h n63 n64 n109 n77 n53 n113 n80 n76 n75 n74 n70 n69 n52 p135 n79 n117
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n189 : ¬ e189 x := fun p189 => c547 h p63 p189
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n194 : ¬ e194 x := fun p194 => c2517 h p63 p157 p194
  let n257 : ¬ e257 x := fun p257 => c2518 h p63 p157 p257
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let n168 : ¬ e168 x := fun p168 => c2514 h p63 p135 p168
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let p46 : e46 x := Classical.byContradiction fun n46 => c4803 h n46 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n43 n80 n78 p63 n42 n79
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let n97 : ¬ e97 x := fun p97 => c373 h p46 p97
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n29 : ¬ e29 x := fun p29 => c128 h p29 p41
  let n86 : ¬ e86 x := fun p86 => c257 h p41 p86
  let p93 : e93 x := Classical.byContradiction fun n93 => c5130 h n93 p41 n40 n208 n96 n95 n43 n102 n220 n212 n120 n104 n103 n101 n78 n76 n75 n55 n52 n119 n54 n42 n39 n79 n117
  let n32 : ¬ e32 x := fun p32 => c2438 h p32 p41 p63
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let n31 : ¬ e31 x := fun p31 => c2434 h p31 p41 p63
  let n85 : ¬ e85 x := fun p85 => c768 h p85 p93
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n301 : ¬ e301 x := fun p301 => c819 h p93 p301
  let n311 : ¬ e311 x := fun p311 => c2615 h p93 p157 p311
  let n317 : ¬ e317 x := fun p317 => c2616 h p93 p157 p317
  let n88 : ¬ e88 x := fun p88 => c2507 h p63 p88 p93
  let p28 : e28 x := Classical.byContradiction fun n28 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let p118 : e118 x := Classical.byContradiction fun n118 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  let p87 : e87 x := Classical.byContradiction fun n87 => c3025 h n88 n114 n27 n30 n86 n116 n85 n87 n54 n101 n102 n69 n103 n104 n72 n113 n115
  let n16 : ¬ e16 x := fun p16 => c2355 h p16 p28 p46
  let n219 : ¬ e219 x := fun p219 => c1144 h p118 p219
  let n83 : ¬ e83 x := fun p83 => c762 h p83 p87
  let p20 : e20 x := Classical.byContradiction fun n20 => c6 h n16 n17 n18 n19 n20
  let p217 : e217 x := Classical.byContradiction fun n217 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let n312 : ¬ e312 x := fun p312 => c5225 h p312 p93
  let n199 : ¬ e199 x := fun p199 => c5233 h p199 n312 n317 n311 n301 n30 n27 n168 n194 p157 p135
  let n195 : ¬ e195 x := fun p195 => c5229 h p195 n199 p28 n39 p157 p135
  let p191 : e191 x := Classical.byContradiction fun n191 => c5232 h n199 n191 p217 n83 p28 n30 n27 p93 n40 n168 n257 n194 n189 n45 n39 n64 p157 p135 n79
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let n318 : ¬ e318 x := fun p318 => c2050 h p191 p318
  let n304 : ¬ e304 x := fun p304 => c2666 h p135 p191 p304
  let n290 : ¬ e290 x := fun p290 => c2618 h p93 p191 p290
  let n294 : ¬ e294 x := fun p294 => c2619 h p93 p191 p294
  let n176 : ¬ e176 x := fun p176 => c2422 h p28 p176 p191
  let n181 : ¬ e181 x := fun p181 => c2400 h p20 p181 p191
  let n183 : ¬ e183 x := fun p183 => c5192 h p183 n105 n294 n290 n300 n289 n199 n179 n107 n99 n97 n177 n299 n197 n119 n117
  let p193 : e193 x := Classical.byContradiction fun n193 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n184 : ¬ e184 x := fun p184 => c1996 h p184 p193
  let n182 : ¬ e182 x := fun p182 => c2423 h p28 p182 p193
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c5235 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e75 x) → (¬ e45 x) → (¬ e157 x) → (¬ e160 x) → (¬ e159 x) → (¬ e148 x) → (¬ e147 x) → (¬ e140 x) → (¬ e138 x) → (¬ e137 x) → (¬ e78 x) → (¬ e60 x) → (¬ e48 x) → False :=
  fun p239 n75 n45 n157 n160 n159 n148 n147 n140 n138 n137 n78 n60 n48 =>
  let n57 : ¬ e57 x := fun p57 => c500 h p57 p239
  let n145 : ¬ e145 x := fun p145 => c1606 h p145 p239
  let n146 : ¬ e146 x := fun p146 => c1616 h p146 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  c3625 h n146 n138 n147 n158 n140 n60 n137 n48 n57 n145 n148 n75 n157 n45 n78 n159 n160

theorem c5236 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e97 x) → e63 x → (¬ e76 x) → (¬ e157 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun n75 n97 p63 n76 n157 p135 n79 n117 =>
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n278 : ¬ e278 x := fun p278 => c1426 h p135 p278
  let n276 : ¬ e276 x := fun p276 => c1425 h p135 p276
  let n274 : ¬ e274 x := fun p274 => c1423 h p135 p274
  let n270 : ¬ e270 x := fun p270 => c1422 h p135 p270
  let n269 : ¬ e269 x := fun p269 => c1421 h p135 p269
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n148 : ¬ e148 x := fun p148 => c1380 h p135 p148
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n140 : ¬ e140 x := fun p140 => c1376 h p135 p140
  let n138 : ¬ e138 x := fun p138 => c1374 h p135 p138
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n239 : ¬ e239 x := fun p239 => c5235 h p239 n75 n45 n157 n160 n159 n148 n147 n140 n138 n137 n78 n60 n48
  let p153 : e153 x := Classical.byContradiction fun n153 => c4836 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n235 n76 n157 n119 n240 n159 n151 n64 n117 n79
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let p146 : e146 x := Classical.byContradiction fun n146 => c3357 h p135 n48 n45 n146 n159 n75 p153
  let p273 : e273 x := Classical.byContradiction fun n273 => c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280
  c1617 h p146 p273

theorem c5237 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e97 x) → e63 x → (¬ e76 x) → (¬ e157 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun n97 p63 n76 n157 p135 n79 n117 =>
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n278 : ¬ e278 x := fun p278 => c1426 h p135 p278
  let n276 : ¬ e276 x := fun p276 => c1425 h p135 p276
  let n274 : ¬ e274 x := fun p274 => c1423 h p135 p274
  let n270 : ¬ e270 x := fun p270 => c1422 h p135 p270
  let n269 : ¬ e269 x := fun p269 => c1421 h p135 p269
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let p75 : e75 x := Classical.byContradiction fun n75 => c5236 h n75 n97 p63 n76 n157 p135 n79 n117
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n273 : ¬ e273 x := fun p273 => c2551 h p75 p135 p273
  let p153 : e153 x := Classical.byContradiction fun n153 => c4836 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n235 n76 n157 n119 n240 n159 n151 n64 n117 n79
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280

theorem c5238 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → e63 x → (¬ e76 x) → (¬ e157 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun n75 p63 n76 n157 p135 n79 n117 =>
  let p97 : e97 x := Classical.byContradiction fun n97 => c5237 h n97 p63 n76 n157 p135 n79 n117
  let n46 : ¬ e46 x := fun p46 => c373 h p46 p97
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n278 : ¬ e278 x := fun p278 => c1426 h p135 p278
  let n276 : ¬ e276 x := fun p276 => c1425 h p135 p276
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n148 : ¬ e148 x := fun p148 => c1380 h p135 p148
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n140 : ¬ e140 x := fun p140 => c1376 h p135 p140
  let n138 : ¬ e138 x := fun p138 => c1374 h p135 p138
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n239 : ¬ e239 x := fun p239 => c5235 h p239 n75 n45 n157 n160 n159 n148 n147 n140 n138 n137 n78 n60 n48
  let p153 : e153 x := Classical.byContradiction fun n153 => c4836 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n235 n76 n157 n119 n240 n159 n151 n64 n117 n79
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let p146 : e146 x := Classical.byContradiction fun n146 => c3357 h p135 n48 n45 n146 n159 n75 p153
  let p233 : e233 x := Classical.byContradiction fun n233 => c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147
  c1615 h p146 p233

theorem c5239 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → (¬ e76 x) → (¬ e157 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun p63 n76 n157 p135 n79 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n278 : ¬ e278 x := fun p278 => c1426 h p135 p278
  let n276 : ¬ e276 x := fun p276 => c1425 h p135 p276
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let p97 : e97 x := Classical.byContradiction fun n97 => c5237 h n97 p63 n76 n157 p135 n79 n117
  let n46 : ¬ e46 x := fun p46 => c373 h p46 p97
  let p75 : e75 x := Classical.byContradiction fun n75 => c5238 h n75 p63 n76 n157 p135 n79 n117
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n233 : ¬ e233 x := fun p233 => c2549 h p75 p135 p233
  let p153 : e153 x := Classical.byContradiction fun n153 => c4836 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n235 n76 n157 n119 n240 n159 n151 n64 n117 n79
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c5240 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e75 x) → (¬ e64 x) → (¬ e63 x) → (¬ e76 x) → (¬ e157 x) → (¬ e280 x) → (¬ e278 x) → (¬ e276 x) → (¬ e240 x) → (¬ e238 x) → (¬ e236 x) → (¬ e235 x) → (¬ e160 x) → (¬ e159 x) → (¬ e156 x) → (¬ e155 x) → (¬ e152 x) → (¬ e151 x) → (¬ e150 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e78 x) → (¬ e73 x) → (¬ e72 x) → (¬ e66 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n153 n75 n64 n63 n76 n157 n280 n278 n276 n240 n238 n236 n235 n160 n159 n156 n155 n152 n151 n150 n119 n115 n111 n78 n73 n72 n66 n79 n117 =>
  let p239 : e239 x := Classical.byContradiction fun n239 => c4836 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n235 n76 n157 n119 n240 n159 n151 n64 n117 n79
  c4193 h p239 n75 n157 n160 n159 n156 n155 n152 n151 n150 n78 n72 n66 n153 n63

theorem c5241 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e113 x) → (¬ e80 x) → (¬ e70 x) → (¬ e69 x) → (¬ e52 x) → (¬ e75 x) → (¬ e64 x) → (¬ e63 x) → (¬ e76 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun p93 n113 n80 n70 n69 n52 n75 n64 n63 n76 p135 n79 n117 =>
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n218 : ¬ e218 x := fun p218 => c1406 h p135 p218
  let n216 : ¬ e216 x := fun p216 => c1405 h p135 p216
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n116 : ¬ e116 x := fun p116 => c1131 h p116 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n112 : ¬ e112 x := fun p112 => c1079 h p112 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n39 : ¬ e39 x := fun p39 => c185 h p39 p93
  let n40 : ¬ e40 x := fun p40 => c223 h p40 p93
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n110 : ¬ e110 x := fun p110 => c795 h p93 p110
  let n215 : ¬ e215 x := fun p215 => c811 h p93 p215
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let n41 : ¬ e41 x := fun p41 => c4195 h n109 n64 n113 n70 n69 n75 n220 n218 n216 n120 n119 n116 n115 n112 n111 n80 n78 n72 n79 p41 n76 n117 n63
  let p118 : e118 x := Classical.byContradiction fun n118 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let n53 : ¬ e53 x := fun p53 => c436 h p53 p118
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c5242 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e101 x) → (¬ e113 x) → (¬ e80 x) → (¬ e70 x) → (¬ e69 x) → (¬ e52 x) → (¬ e75 x) → (¬ e64 x) → (¬ e63 x) → (¬ e76 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun p41 n101 n113 n80 n70 n69 n52 n75 n64 n63 n76 p135 n79 n117 =>
  let n93 : ¬ e93 x := fun p93 => c5241 h p93 n113 n80 n70 n69 n52 n75 n64 n63 n76 p135 n79 n117
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n218 : ¬ e218 x := fun p218 => c1406 h p135 p218
  let n216 : ¬ e216 x := fun p216 => c1405 h p135 p216
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n116 : ¬ e116 x := fun p116 => c1131 h p116 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n112 : ¬ e112 x := fun p112 => c1079 h p112 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n104 : ¬ e104 x := fun p104 => c1000 h p104 p135
  let n96 : ¬ e96 x := fun p96 => c887 h p96 p135
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let p109 : e109 x := Classical.byContradiction fun n109 => c4195 h n109 n64 n113 n70 n69 n75 n220 n218 n216 n120 n119 n116 n115 n112 n111 n80 n78 n72 n79 p41 n76 n117 n63
  c4872 h n52 n104 n42 n94 n101 n78 n96 n159 n95 n120 p109 n93 n75 n54 n119 n56 n76 n117

theorem c5243 {x : ℕ → ℤ} (h : OddEvenBad x) : e233 x → e153 x → (¬ e75 x) → (¬ e157 x) → e135 x → (¬ e117 x) → False :=
  fun p233 p153 n75 n157 p135 n117 =>
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n274 : ¬ e274 x := fun p274 => c1423 h p135 p274
  let n270 : ¬ e270 x := fun p270 => c1422 h p135 p270
  let n269 : ¬ e269 x := fun p269 => c1421 h p135 p269
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n146 : ¬ e146 x := fun p146 => c1615 h p146 p233
  let n273 : ¬ e273 x := fun p273 => c2121 h p233 p273
  let p45 : e45 x := Classical.byContradiction fun n45 => c3357 h p135 n48 n45 n146 n159 n75 p153
  let p97 : e97 x := Classical.byContradiction fun n97 => c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280
  c366 h p45 p97

theorem c5244 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e64 x) → (¬ e76 x) → (¬ e157 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun n75 n64 n76 n157 p135 n79 n117 =>
  let n63 : ¬ e63 x := fun p63 => c5239 h p63 n76 n157 p135 n79 n117
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n278 : ¬ e278 x := fun p278 => c1426 h p135 p278
  let n276 : ¬ e276 x := fun p276 => c1425 h p135 p276
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n152 : ¬ e152 x := fun p152 => c1384 h p135 p152
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n150 : ¬ e150 x := fun p150 => c1382 h p135 p150
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n116 : ¬ e116 x := fun p116 => c1131 h p116 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n112 : ¬ e112 x := fun p112 => c1079 h p112 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n104 : ¬ e104 x := fun p104 => c1000 h p104 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n96 : ¬ e96 x := fun p96 => c887 h p96 p135
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let p153 : e153 x := Classical.byContradiction fun n153 => c5240 h n153 n75 n64 n63 n76 n157 n280 n278 n276 n240 n238 n236 n235 n160 n159 n156 n155 n152 n151 n150 n119 n115 n111 n78 n73 n72 n66 n79 n117
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n80 : ¬ e80 x := fun p80 => c751 h p80 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n93 : ¬ e93 x := fun p93 => c5241 h p93 n113 n80 n70 n69 n52 n75 n64 n63 n76 p135 n79 n117
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n41 : ¬ e41 x := fun p41 => c5242 h p41 n101 n113 n80 n70 n69 n52 n75 n64 n63 n76 p135 n79 n117
  let n233 : ¬ e233 x := fun p233 => c5243 h p233 p153 n75 n157 p135 n117
  let p46 : e46 x := Classical.byContradiction fun n46 => c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147
  let n39 : ¬ e39 x := fun p39 => c175 h p39 p46
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  c4052 h n39 n40 n96 n93 n113 n104 n103 n101 n69 n56 n55 n54 n52 n75 n43 n95 n44 n220 n159 n120 n119 n116 n115 n112 n111 n80 n78 n72 n66 n79 n41 n76 n117 n63 n42

theorem c5245 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e76 x) → (¬ e157 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun n64 n76 n157 p135 n79 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n278 : ¬ e278 x := fun p278 => c1426 h p135 p278
  let n276 : ¬ e276 x := fun p276 => c1425 h p135 p276
  let n274 : ¬ e274 x := fun p274 => c1423 h p135 p274
  let n270 : ¬ e270 x := fun p270 => c1422 h p135 p270
  let n269 : ¬ e269 x := fun p269 => c1421 h p135 p269
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let p75 : e75 x := Classical.byContradiction fun n75 => c5244 h n75 n64 n76 n157 p135 n79 n117
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n233 : ¬ e233 x := fun p233 => c2549 h p75 p135 p233
  let n273 : ¬ e273 x := fun p273 => c2551 h p75 p135 p273
  let p153 : e153 x := Classical.byContradiction fun n153 => c4836 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n235 n76 n157 n119 n240 n159 n151 n64 n117 n79
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let p46 : e46 x := Classical.byContradiction fun n46 => c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147
  let p97 : e97 x := Classical.byContradiction fun n97 => c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280
  c373 h p46 p97

theorem c5246 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e75 x) → e64 x → (¬ e63 x) → (¬ e76 x) → (¬ e157 x) → (¬ e280 x) → (¬ e278 x) → (¬ e276 x) → (¬ e160 x) → (¬ e159 x) → (¬ e156 x) → (¬ e155 x) → (¬ e152 x) → (¬ e151 x) → (¬ e150 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e78 x) → (¬ e72 x) → (¬ e66 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e44 x) → (¬ e43 x) → (¬ e42 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n153 n75 p64 n63 n76 n157 n280 n278 n276 n160 n159 n156 n155 n152 n151 n150 n119 n115 n111 n78 n72 n66 n56 n55 n54 n44 n43 n42 n79 n117 =>
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n154 : ¬ e154 x := fun p154 => c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153
  let n41 : ¬ e41 x := fun p41 => c4045 h p64 n75 n157 n280 n278 n276 n160 n159 n156 n155 n152 n151 n119 n115 n111 n79 p41 n76 n117 n153 n46 n63
  c4163 h n75 n154 n160 n159 n156 n155 n152 n150 n80 n78 n72 n69 n66 n56 n55 n54 n52 n44 n40 n39 n79 n151 n157 n41 n43 n76 n153 n63 n42

theorem c5247 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun n75 n76 n157 p135 n79 n117 =>
  let p64 : e64 x := Classical.byContradiction fun n64 => c5245 h n64 n76 n157 p135 n79 n117
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n63 : ¬ e63 x := fun p63 => c5239 h p63 n76 n157 p135 n79 n117
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n278 : ¬ e278 x := fun p278 => c1426 h p135 p278
  let n276 : ¬ e276 x := fun p276 => c1425 h p135 p276
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n152 : ¬ e152 x := fun p152 => c1384 h p135 p152
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n150 : ¬ e150 x := fun p150 => c1382 h p135 p150
  let n148 : ¬ e148 x := fun p148 => c1380 h p135 p148
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n140 : ¬ e140 x := fun p140 => c1376 h p135 p140
  let n138 : ¬ e138 x := fun p138 => c1374 h p135 p138
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n56 : ¬ e56 x := fun p56 => c485 h p56 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n44 : ¬ e44 x := fun p44 => c345 h p44 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n239 : ¬ e239 x := fun p239 => c5235 h p239 n75 n45 n157 n160 n159 n148 n147 n140 n138 n137 n78 n60 n48
  let p153 : e153 x := Classical.byContradiction fun n153 => c5246 h n153 n75 p64 n63 n76 n157 n280 n278 n276 n160 n159 n156 n155 n152 n151 n150 n119 n115 n111 n78 n72 n66 n56 n55 n54 n44 n43 n42 n79 n117
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n233 : ¬ e233 x := fun p233 => c5243 h p233 p153 n75 n157 p135 n117
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c5248 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e105 x) → e75 x → (¬ e58 x) → (¬ e46 x) → (¬ e76 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun p93 n105 p75 n58 n46 n76 p135 n79 n117 =>
  let n219 : ¬ e219 x := fun p219 => c688 h p75 p219
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n214 : ¬ e214 x := fun p214 => c1404 h p135 p214
  let n210 : ¬ e210 x := fun p210 => c1402 h p135 p210
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n209 : ¬ e209 x := fun p209 => c810 h p93 p209
  let n213 : ¬ e213 x := fun p213 => c2538 h p75 p93 p213
  c40 h n46 n97 n209 n49 n99 n210 n58 n105 n213 n61 n107 n214 n76 n117 n219 n79 n119 n220

theorem c5249 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → (¬ e20 x) → (¬ e19 x) → (¬ e17 x) → e75 x → e64 x → False :=
  fun p30 n20 n19 n17 p75 p64 =>
  let n16 : ¬ e16 x := fun p16 => c2356 h p16 p30 p64
  let n18 : ¬ e18 x := fun p18 => c2373 h p18 p30 p75
  c6 h n16 n17 n18 n19 n20

theorem c5250 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e157 x) → e135 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun n76 n157 p135 n79 n117 =>
  let n275 : ¬ e275 x := fun p275 => c1424 h p135 p275
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n212 : ¬ e212 x := fun p212 => c1403 h p135 p212
  let n208 : ¬ e208 x := fun p208 => c1401 h p135 p208
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n144 : ¬ e144 x := fun p144 => c1378 h p135 p144
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n127 : ¬ e127 x := fun p127 => c1275 h p127 p135
  let n126 : ¬ e126 x := fun p126 => c1270 h p126 p135
  let n125 : ¬ e125 x := fun p125 => c1246 h p125 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n49 : ¬ e49 x := fun p49 => c392 h p49 p135
  let n43 : ¬ e43 x := fun p43 => c313 h p43 p135
  let p64 : e64 x := Classical.byContradiction fun n64 => c5245 h n64 n76 n157 p135 n79 n117
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n128 : ¬ e128 x := fun p128 => c2525 h p64 p128 p135
  let p75 : e75 x := Classical.byContradiction fun n75 => c5247 h n75 n76 n157 p135 n79 n117
  let n219 : ¬ e219 x := fun p219 => c688 h p75 p219
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n233 : ¬ e233 x := fun p233 => c2549 h p75 p135 p233
  let n142 : ¬ e142 x := fun p142 => c2548 h p75 p135 p142
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let p145 : e145 x := Classical.byContradiction fun n145 => c3860 h p64 n157 n239 n240 n234 n233 n230 n229 n159 n147 n145 n79 n137 n49 n76 n46
  let n101 : ¬ e101 x := fun p101 => c929 h p101 p145
  let n105 : ¬ e105 x := fun p105 => c1019 h p105 p145
  let n141 : ¬ e141 x := fun p141 => c1509 h p141 p145
  let n153 : ¬ e153 x := fun p153 => c1594 h p145 p153
  let n154 : ¬ e154 x := fun p154 => c1595 h p145 p154
  let n17 : ¬ e17 x := fun p17 => c2366 h p17 p135 p145
  let p113 : e113 x := Classical.byContradiction fun n113 => c3050 h n279 n277 n275 p135 n157 n113 n109 n153 n117
  let n19 : ¬ e19 x := fun p19 => c2387 h p19 p113 p135
  let n20 : ¬ e20 x := fun p20 => c2395 h p20 p113 p135
  let n93 : ¬ e93 x := fun p93 => c5248 h p93 n105 p75 n58 n46 n76 p135 n79 n117
  let n30 : ¬ e30 x := fun p30 => c5249 h p30 n20 n19 n17 p75 p64
  let p27 : e27 x := Classical.byContradiction fun n27 => c3029 h n128 n27 n155 n156 n30 n127 n154 n125 n126 n54 n141 n69 n153 n143 n72 n144 n142
  let n207 : ¬ e207 x := fun p207 => c2413 h p27 p113 p207
  let n211 : ¬ e211 x := fun p211 => c2414 h p27 p113 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c5251 {x : ℕ → ℤ} (h : OddEvenBad x) : e181 x → (¬ e195 x) → (¬ e199 x) → (¬ e191 x) → (¬ e185 x) → e93 x → (¬ e315 x) → e113 x → (¬ e153 x) → e76 x → (¬ e157 x) → (¬ e289 x) → (¬ e177 x) → (¬ e159 x) → (¬ e155 x) → (¬ e151 x) → (¬ e119 x) → (¬ e117 x) → False :=
  fun p181 n195 n199 n191 n185 p93 n315 p113 n153 p76 n157 n289 n177 n159 n155 n151 n119 n117 =>
  let n293 : ¬ e293 x := fun p293 => c2563 h p76 p93 p293
  let n189 : ¬ e189 x := fun p189 => c1094 h p113 p189
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n294 : ¬ e294 x := fun p294 => c1948 h p181 p294
  let n300 : ¬ e300 x := fun p300 => c1950 h p181 p300
  let n318 : ¬ e318 x := fun p318 => c1956 h p181 p318
  let n290 : ¬ e290 x := fun p290 => c2595 h p76 p181 p290
  let p179 : e179 x := Classical.byContradiction fun n179 => c4636 h p93 n105 n290 n294 n187 n293 n185 n300 n289 n199 n179 n119 n177 p76 n117
  let p316 : e316 x := Classical.byContradiction fun n316 => c4848 h p113 n318 n199 n195 n191 n316 n155 n153 n319 n197 n157 n159 n151 n315 n189
  c1931 h p179 p316

theorem c5252 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e195 x) → (¬ e304 x) → (¬ e199 x) → (¬ e191 x) → (¬ e30 x) → e93 x → (¬ e153 x) → e76 x → (¬ e157 x) → e135 x → (¬ e117 x) → False :=
  fun n195 n304 n199 n191 n30 p93 n153 p76 n157 p135 n117 =>
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n277 : ¬ e277 x := fun p277 => c2582 h p76 p135 p277
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n109 : ¬ e109 x := fun p109 => c3798 h p76 n119 p109
  let n275 : ¬ e275 x := fun p275 => c1424 h p135 p275
  let p113 : e113 x := Classical.byContradiction fun n113 => c3050 h n279 n277 n275 p135 n157 n113 n109 n153 n117
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n100 : ¬ e100 x := fun p100 => c920 h p100 p135
  let n108 : ¬ e108 x := fun p108 => c1040 h p108 p135
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n152 : ¬ e152 x := fun p152 => c1384 h p135 p152
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let p63 : e63 x := Classical.byContradiction fun n63 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let p106 : e106 x := Classical.byContradiction fun n106 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  let n27 : ¬ e27 x := fun p27 => c2412 h p27 p106 p113
  let n273 : ¬ e273 x := fun p273 => c2581 h p76 p135 p273
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n274 : ¬ e274 x := fun p274 => c1423 h p135 p274
  let n270 : ¬ e270 x := fun p270 => c1422 h p135 p270
  let n269 : ¬ e269 x := fun p269 => c1421 h p135 p269
  let p145 : e145 x := Classical.byContradiction fun n145 => c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n141 : ¬ e141 x := fun p141 => c5190 h p113 p141 n273 n269 n107 n99 n97 n280 n279 n157 n119 n159 n137 n117
  let n312 : ¬ e312 x := fun p312 => c5225 h p312 p93
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let n293 : ¬ e293 x := fun p293 => c2563 h p76 p93 p293
  let n168 : ¬ e168 x := fun p168 => c2514 h p63 p135 p168
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  let n194 : ¬ e194 x := fun p194 => c1096 h p113 p194
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n189 : ¬ e189 x := fun p189 => c1094 h p113 p189
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n289 : ¬ e289 x := fun p289 => c1430 h p135 p289
  let n177 : ¬ e177 x := fun p177 => c1398 h p135 p177
  let n181 : ¬ e181 x := fun p181 => c5251 h p181 n195 n199 n191 n185 p93 n315 p113 n153 p76 n157 n289 n177 n159 n155 n151 n119 n117
  let p183 : e183 x := Classical.byContradiction fun n183 => c5226 h n181 n193 n183 n195 n304 n312 n317 n311 n30 n27 n168 n194 n153 n141 n69 p135
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n318 : ¬ e318 x := fun p318 => c1991 h p183 p318
  let n290 : ¬ e290 x := fun p290 => c2596 h p76 p183 p290
  let p179 : e179 x := Classical.byContradiction fun n179 => c4636 h p93 n105 n290 n294 n187 n293 n185 n300 n289 n199 n179 n119 n177 p76 n117
  let p316 : e316 x := Classical.byContradiction fun n316 => c4848 h p113 n318 n199 n195 n191 n316 n155 n153 n319 n197 n157 n159 n151 n315 n189
  c1931 h p179 p316

theorem c5255 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → (¬ e30 x) → (¬ e27 x) → (¬ e141 x) → e145 x → (¬ e312 x) → (¬ e311 x) → (¬ e168 x) → (¬ e317 x) → (¬ e194 x) → (¬ e193 x) → (¬ e153 x) → (¬ e69 x) → e135 x → False :=
  fun p199 n30 n27 n141 p145 n312 n311 n168 n317 n194 n193 n153 n69 p135 =>
  let n181 : ¬ e181 x := fun p181 => c1942 h p181 p199
  let n183 : ¬ e183 x := fun p183 => c1974 h p183 p199
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let n304 : ¬ e304 x := fun p304 => c2687 h p145 p199 p304
  c5226 h n181 n193 n183 n195 n304 n312 n317 n311 n30 n27 n168 n194 n153 n141 n69 p135

theorem c5257 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → (¬ e199 x) → e145 x → e63 x → e76 x → (¬ e178 x) → (¬ e177 x) → (¬ e175 x) → (¬ e174 x) → (¬ e173 x) → (¬ e78 x) → (¬ e60 x) → (¬ e54 x) → (¬ e48 x) → (¬ e42 x) → False :=
  fun p195 n199 p145 p63 p76 n178 n177 n175 n174 n173 n78 n60 n54 n48 n42 =>
  let n186 : ¬ e186 x := fun p186 => c1599 h p145 p186
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n179 : ¬ e179 x := fun p179 => c1917 h p179 p195
  let n181 : ¬ e181 x := fun p181 => c1940 h p181 p195
  let n182 : ¬ e182 x := fun p182 => c1960 h p182 p195
  let n183 : ¬ e183 x := fun p183 => c1972 h p183 p195
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  let n200 : ¬ e200 x := fun p200 => c2067 h p195 p200
  let n176 : ¬ e176 x := fun p176 => c2592 h p76 p176 p195
  let n180 : ¬ e180 x := fun p180 => c2594 h p76 p180 p195
  let p184 : e184 x := Classical.byContradiction fun n184 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let p188 : e188 x := Classical.byContradiction fun n188 => c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200
  c1995 h p184 p188

theorem c5258 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e30 x) → e93 x → (¬ e153 x) → e76 x → (¬ e157 x) → e135 x → (¬ e117 x) → False :=
  fun n191 n30 p93 n153 p76 n157 p135 n117 =>
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n173 : ¬ e173 x := fun p173 => c1395 h p135 p173
  let n174 : ¬ e174 x := fun p174 => c1396 h p135 p174
  let n175 : ¬ e175 x := fun p175 => c1397 h p135 p175
  let n177 : ¬ e177 x := fun p177 => c1398 h p135 p177
  let n178 : ¬ e178 x := fun p178 => c1399 h p135 p178
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n152 : ¬ e152 x := fun p152 => c1384 h p135 p152
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n277 : ¬ e277 x := fun p277 => c2582 h p76 p135 p277
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n109 : ¬ e109 x := fun p109 => c3798 h p76 n119 p109
  let n275 : ¬ e275 x := fun p275 => c1424 h p135 p275
  let p113 : e113 x := Classical.byContradiction fun n113 => c3050 h n279 n277 n275 p135 n157 n113 n109 n153 n117
  let p63 : e63 x := Classical.byContradiction fun n63 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n273 : ¬ e273 x := fun p273 => c2581 h p76 p135 p273
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n274 : ¬ e274 x := fun p274 => c1423 h p135 p274
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n270 : ¬ e270 x := fun p270 => c1422 h p135 p270
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n269 : ¬ e269 x := fun p269 => c1421 h p135 p269
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let p145 : e145 x := Classical.byContradiction fun n145 => c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n194 : ¬ e194 x := fun p194 => c1096 h p113 p194
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  let n168 : ¬ e168 x := fun p168 => c2514 h p63 p135 p168
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let n312 : ¬ e312 x := fun p312 => c5225 h p312 p93
  let n141 : ¬ e141 x := fun p141 => c5190 h p113 p141 n273 n269 n107 n99 n97 n280 n279 n157 n119 n159 n137 n117
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n100 : ¬ e100 x := fun p100 => c920 h p100 p135
  let n108 : ¬ e108 x := fun p108 => c1040 h p108 p135
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let p106 : e106 x := Classical.byContradiction fun n106 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  let n27 : ¬ e27 x := fun p27 => c2412 h p27 p106 p113
  let n199 : ¬ e199 x := fun p199 => c5255 h p199 n30 n27 n141 p145 n312 n311 n168 n317 n194 n193 n153 n69 p135
  let n195 : ¬ e195 x := fun p195 => c5257 h p195 n199 p145 p63 p76 n178 n177 n175 n174 n173 n78 n60 n54 n48 n42
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n189 : ¬ e189 x := fun p189 => c1094 h p113 p189
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let p304 : e304 x := Classical.byContradiction fun n304 => c5252 h n195 n304 n199 n191 n30 p93 n153 p76 n157 p135 n117
  let n316 : ¬ e316 x := fun p316 => c2230 h p304 p316
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  c4848 h p113 n318 n199 n195 n191 n316 n155 n153 n319 n197 n157 n159 n151 n315 n189

theorem c5259 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e30 x) → e93 x → (¬ e153 x) → e76 x → (¬ e157 x) → e135 x → (¬ e117 x) → False :=
  fun n30 p93 n153 p76 n157 p135 n117 =>
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n277 : ¬ e277 x := fun p277 => c2582 h p76 p135 p277
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n109 : ¬ e109 x := fun p109 => c3798 h p76 n119 p109
  let n275 : ¬ e275 x := fun p275 => c1424 h p135 p275
  let p113 : e113 x := Classical.byContradiction fun n113 => c3050 h n279 n277 n275 p135 n157 n113 n109 n153 n117
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n100 : ¬ e100 x := fun p100 => c920 h p100 p135
  let n108 : ¬ e108 x := fun p108 => c1040 h p108 p135
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n152 : ¬ e152 x := fun p152 => c1384 h p135 p152
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let p63 : e63 x := Classical.byContradiction fun n63 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let p106 : e106 x := Classical.byContradiction fun n106 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  let n27 : ¬ e27 x := fun p27 => c2412 h p27 p106 p113
  let n273 : ¬ e273 x := fun p273 => c2581 h p76 p135 p273
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n274 : ¬ e274 x := fun p274 => c1423 h p135 p274
  let n270 : ¬ e270 x := fun p270 => c1422 h p135 p270
  let n269 : ¬ e269 x := fun p269 => c1421 h p135 p269
  let p145 : e145 x := Classical.byContradiction fun n145 => c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n141 : ¬ e141 x := fun p141 => c5190 h p113 p141 n273 n269 n107 n99 n97 n280 n279 n157 n119 n159 n137 n117
  let n312 : ¬ e312 x := fun p312 => c5225 h p312 p93
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let n293 : ¬ e293 x := fun p293 => c2563 h p76 p93 p293
  let n168 : ¬ e168 x := fun p168 => c2514 h p63 p135 p168
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  let n194 : ¬ e194 x := fun p194 => c1096 h p113 p194
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n289 : ¬ e289 x := fun p289 => c1430 h p135 p289
  let n178 : ¬ e178 x := fun p178 => c1399 h p135 p178
  let n177 : ¬ e177 x := fun p177 => c1398 h p135 p177
  let n175 : ¬ e175 x := fun p175 => c1397 h p135 p175
  let n174 : ¬ e174 x := fun p174 => c1396 h p135 p174
  let n173 : ¬ e173 x := fun p173 => c1395 h p135 p173
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n199 : ¬ e199 x := fun p199 => c5255 h p199 n30 n27 n141 p145 n312 n311 n168 n317 n194 n193 n153 n69 p135
  let n195 : ¬ e195 x := fun p195 => c5257 h p195 n199 p145 p63 p76 n178 n177 n175 n174 n173 n78 n60 n54 n48 n42
  let p191 : e191 x := Classical.byContradiction fun n191 => c5258 h n191 n30 p93 n153 p76 n157 p135 n117
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let n304 : ¬ e304 x := fun p304 => c2666 h p135 p191 p304
  let n290 : ¬ e290 x := fun p290 => c2618 h p93 p191 p290
  let n294 : ¬ e294 x := fun p294 => c2619 h p93 p191 p294
  let n183 : ¬ e183 x := fun p183 => c5192 h p183 n105 n294 n290 n300 n289 n199 n179 n107 n99 n97 n177 n299 n197 n119 n117
  let p187 : e187 x := Classical.byContradiction fun n187 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  let p181 : e181 x := Classical.byContradiction fun n181 => c5226 h n181 n193 n183 n195 n304 n312 n317 n311 n30 n27 n168 n194 n153 n141 n69 p135
  c1937 h p181 p187

theorem c5260 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e153 x) → e76 x → (¬ e157 x) → e135 x → (¬ e117 x) → False :=
  fun p93 n153 p76 n157 p135 n117 =>
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n152 : ¬ e152 x := fun p152 => c1384 h p135 p152
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n277 : ¬ e277 x := fun p277 => c2582 h p76 p135 p277
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n109 : ¬ e109 x := fun p109 => c3798 h p76 n119 p109
  let n275 : ¬ e275 x := fun p275 => c1424 h p135 p275
  let p113 : e113 x := Classical.byContradiction fun n113 => c3050 h n279 n277 n275 p135 n157 n113 n109 n153 n117
  let p63 : e63 x := Classical.byContradiction fun n63 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n224 : ¬ e224 x := fun p224 => c2515 h p63 p135 p224
  let n237 : ¬ e237 x := fun p237 => c1100 h p113 p237
  let n273 : ¬ e273 x := fun p273 => c2581 h p76 p135 p273
  let n231 : ¬ e231 x := fun p231 => c2580 h p76 p135 p231
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n52 : ¬ e52 x := fun p52 => c419 h p52 p76
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n269 : ¬ e269 x := fun p269 => c1421 h p135 p269
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n232 : ¬ e232 x := fun p232 => c1413 h p135 p232
  let n223 : ¬ e223 x := fun p223 => c1409 h p135 p223
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n127 : ¬ e127 x := fun p127 => c1275 h p127 p135
  let n125 : ¬ e125 x := fun p125 => c1246 h p125 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n141 : ¬ e141 x := fun p141 => c5190 h p113 p141 n273 n269 n107 n99 n97 n280 n279 n157 n119 n159 n137 n117
  let p30 : e30 x := Classical.byContradiction fun n30 => c5259 h n30 p93 n153 p76 n157 p135 n117
  let n28 : ¬ e28 x := fun p28 => c115 h p28 p30
  let n31 : ¬ e31 x := fun p31 => c132 h p30 p31
  c44 h n28 n125 n223 n31 n127 n224 n52 n141 n231 n55 n143 n232 n70 n153 n237 n73 n155 n238

theorem c5261 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → (¬ e141 x) → (¬ e224 x) → e63 x → (¬ e237 x) → (¬ e153 x) → (¬ e231 x) → (¬ e70 x) → (¬ e52 x) → (¬ e238 x) → (¬ e232 x) → (¬ e223 x) → (¬ e155 x) → (¬ e143 x) → (¬ e127 x) → (¬ e125 x) → (¬ e73 x) → (¬ e55 x) → False :=
  fun p94 n141 n224 p63 n237 n153 n231 n70 n52 n238 n232 n223 n155 n143 n127 n125 n73 n55 =>
  let n28 : ¬ e28 x := fun p28 => c2418 h p28 p63 p94
  let n31 : ¬ e31 x := fun p31 => c2435 h p31 p63 p94
  c44 h n28 n125 n223 n31 n127 n224 n52 n141 n231 n55 n143 n232 n70 n153 n237 n73 n155 n238

theorem c5262 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e45 x) → (¬ e105 x) → e76 x → (¬ e120 x) → (¬ e119 x) → (¬ e108 x) → (¬ e107 x) → (¬ e100 x) → (¬ e99 x) → (¬ e78 x) → (¬ e60 x) → (¬ e48 x) → (¬ e117 x) → False :=
  fun p102 n45 n105 p76 n120 n119 n108 n107 n100 n99 n78 n60 n48 n117 =>
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n98 : ¬ e98 x := fun p98 => c909 h p98 p102
  let n106 : ¬ e106 x := fun p106 => c949 h p102 p106
  let n97 : ¬ e97 x := fun p97 => c2566 h p76 p97 p102
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c5263 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → e76 x → (¬ e157 x) → e135 x → (¬ e117 x) → False :=
  fun n153 p76 n157 p135 n117 =>
  let n277 : ¬ e277 x := fun p277 => c2582 h p76 p135 p277
  let n231 : ¬ e231 x := fun p231 => c2580 h p76 p135 p231
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n109 : ¬ e109 x := fun p109 => c3798 h p76 n119 p109
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n52 : ¬ e52 x := fun p52 => c419 h p52 p76
  let n275 : ¬ e275 x := fun p275 => c1424 h p135 p275
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n232 : ¬ e232 x := fun p232 => c1413 h p135 p232
  let n223 : ¬ e223 x := fun p223 => c1409 h p135 p223
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n152 : ¬ e152 x := fun p152 => c1384 h p135 p152
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n148 : ¬ e148 x := fun p148 => c1380 h p135 p148
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n143 : ¬ e143 x := fun p143 => c1377 h p135 p143
  let n140 : ¬ e140 x := fun p140 => c1376 h p135 p140
  let n138 : ¬ e138 x := fun p138 => c1374 h p135 p138
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n127 : ¬ e127 x := fun p127 => c1275 h p127 p135
  let n125 : ¬ e125 x := fun p125 => c1246 h p125 p135
  let n120 : ¬ e120 x := fun p120 => c1173 h p120 p135
  let n108 : ¬ e108 x := fun p108 => c1040 h p108 p135
  let n107 : ¬ e107 x := fun p107 => c1031 h p107 p135
  let n104 : ¬ e104 x := fun p104 => c1000 h p104 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n100 : ¬ e100 x := fun p100 => c920 h p100 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let n96 : ¬ e96 x := fun p96 => c887 h p96 p135
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let p113 : e113 x := Classical.byContradiction fun n113 => c3050 h n279 n277 n275 p135 n157 n113 n109 n153 n117
  let n101 : ¬ e101 x := fun p101 => c922 h p101 p113
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n237 : ¬ e237 x := fun p237 => c1100 h p113 p237
  let p63 : e63 x := Classical.byContradiction fun n63 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n224 : ¬ e224 x := fun p224 => c2515 h p63 p135 p224
  let n93 : ¬ e93 x := fun p93 => c5260 h p93 n153 p76 n157 p135 n117
  let n102 : ¬ e102 x := fun p102 => c5262 h p102 n45 n105 p76 n120 n119 n108 n107 n100 n99 n78 n60 n48 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let p141 : e141 x := Classical.byContradiction fun n141 => c5261 h p94 n141 n224 p63 n237 n153 n231 n70 n52 n238 n232 n223 n155 n143 n127 n125 n73 n55
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n146 : ¬ e146 x := fun p146 => c1510 h p141 p146
  c3625 h n146 n138 n147 n158 n140 n60 n137 n48 n57 n145 n148 n75 n157 n45 n78 n159 n160

theorem c5264 {x : ℕ → ℤ} (h : OddEvenBad x) : e176 x → (¬ e300 x) → (¬ e181 x) → (¬ e183 x) → (¬ e199 x) → (¬ e93 x) → (¬ e101 x) → (¬ e291 x) → (¬ e299 x) → (¬ e197 x) → (¬ e287 x) → (¬ e175 x) → (¬ e173 x) → (¬ e119 x) → (¬ e103 x) → (¬ e95 x) → (¬ e117 x) → False :=
  fun p176 n300 n181 n183 n199 n93 n101 n291 n299 n197 n287 n175 n173 n119 n103 n95 n117 =>
  let n288 : ¬ e288 x := fun p288 => c1895 h p176 p288
  let n292 : ¬ e292 x := fun p292 => c1896 h p176 p292
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c5265 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e300 x) → (¬ e168 x) → (¬ e181 x) → (¬ e183 x) → (¬ e195 x) → (¬ e199 x) → (¬ e191 x) → (¬ e63 x) → (¬ e27 x) → (¬ e30 x) → e94 x → (¬ e93 x) → (¬ e39 x) → e153 x → (¬ e291 x) → (¬ e109 x) → (¬ e299 x) → (¬ e198 x) → (¬ e197 x) → (¬ e75 x) → (¬ e295 x) → (¬ e287 x) → (¬ e190 x) → (¬ e175 x) → (¬ e174 x) → (¬ e173 x) → (¬ e167 x) → (¬ e166 x) → (¬ e165 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e103 x) → (¬ e95 x) → (¬ e78 x) → (¬ e66 x) → (¬ e54 x) → (¬ e42 x) → (¬ e117 x) → False :=
  fun n300 n168 n181 n183 n195 n199 n191 n63 n27 n30 p94 n93 n39 p153 n291 n109 n299 n198 n197 n75 n295 n287 n190 n175 n174 n173 n167 n166 n165 n119 n115 n111 n103 n95 n78 n66 n54 n42 n117 =>
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n176 : ¬ e176 x := fun p176 => c5264 h p176 n300 n181 n183 n199 n93 n101 n291 n299 n197 n287 n175 n173 n119 n103 n95 n117
  let p192 : e192 x := Classical.byContradiction fun n192 => c30 h n27 n165 n166 n30 n167 n168 n39 n173 n174 n42 n175 n176 n63 n189 n190 n66 n191 n192
  let n296 : ¬ e296 x := fun p296 => c2053 h p192 p296
  let p298 : e298 x := Classical.byContradiction fun n298 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  let n182 : ¬ e182 x := fun p182 => c3436 h p182 n183 n296 n195 n191 n199 n181 n175 n109 n291 n295 n287 n173 n119 n111 n95 n93 n117 p153
  let n288 : ¬ e288 x := fun p288 => c2187 h p288 p298
  let p292 : e292 x := Classical.byContradiction fun n292 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n184 : ¬ e184 x := fun p184 => c1999 h p184 p292
  let n200 : ¬ e200 x := fun p200 => c2623 h p94 p200 p292
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c5266 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e168 x) → (¬ e181 x) → (¬ e183 x) → (¬ e195 x) → (¬ e199 x) → (¬ e191 x) → (¬ e63 x) → (¬ e27 x) → (¬ e30 x) → e94 x → (¬ e93 x) → (¬ e39 x) → e153 x → (¬ e291 x) → (¬ e109 x) → (¬ e299 x) → (¬ e198 x) → (¬ e197 x) → (¬ e75 x) → (¬ e295 x) → (¬ e287 x) → (¬ e190 x) → (¬ e175 x) → (¬ e174 x) → (¬ e173 x) → (¬ e167 x) → (¬ e166 x) → (¬ e165 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e103 x) → (¬ e95 x) → (¬ e78 x) → (¬ e66 x) → (¬ e54 x) → (¬ e42 x) → (¬ e117 x) → False :=
  fun n168 n181 n183 n195 n199 n191 n63 n27 n30 p94 n93 n39 p153 n291 n109 n299 n198 n197 n75 n295 n287 n190 n175 n174 n173 n167 n166 n165 n119 n115 n111 n103 n95 n78 n66 n54 n42 n117 =>
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let p300 : e300 x := Classical.byContradiction fun n300 => c5265 h n300 n168 n181 n183 n195 n199 n191 n63 n27 n30 p94 n93 n39 p153 n291 n109 n299 n198 n197 n75 n295 n287 n190 n175 n174 n173 n167 n166 n165 n119 n115 n111 n103 n95 n78 n66 n54 n42 n117
  let n176 : ¬ e176 x := fun p176 => c1897 h p176 p300
  let n192 : ¬ e192 x := fun p192 => c2054 h p192 p300
  c30 h n27 n165 n166 n30 n167 n168 n39 n173 n174 n42 n175 n176 n63 n189 n190 n66 n191 n192

theorem c5267 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e181 x) → (¬ e183 x) → (¬ e195 x) → (¬ e199 x) → (¬ e191 x) → (¬ e63 x) → (¬ e27 x) → (¬ e30 x) → e94 x → (¬ e93 x) → (¬ e39 x) → e153 x → (¬ e291 x) → (¬ e109 x) → (¬ e299 x) → (¬ e198 x) → (¬ e197 x) → (¬ e75 x) → (¬ e295 x) → (¬ e287 x) → (¬ e190 x) → (¬ e175 x) → (¬ e174 x) → (¬ e173 x) → (¬ e167 x) → (¬ e166 x) → (¬ e165 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e103 x) → (¬ e95 x) → (¬ e78 x) → (¬ e66 x) → (¬ e54 x) → (¬ e42 x) → (¬ e117 x) → False :=
  fun n181 n183 n195 n199 n191 n63 n27 n30 p94 n93 n39 p153 n291 n109 n299 n198 n197 n75 n295 n287 n190 n175 n174 n173 n167 n166 n165 n119 n115 n111 n103 n95 n78 n66 n54 n42 n117 =>
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let p168 : e168 x := Classical.byContradiction fun n168 => c5266 h n168 n181 n183 n195 n199 n191 n63 n27 n30 p94 n93 n39 p153 n291 n109 n299 n198 n197 n75 n295 n287 n190 n175 n174 n173 n167 n166 n165 n119 n115 n111 n103 n95 n78 n66 n54 n42 n117
  let n292 : ¬ e292 x := fun p292 => c1836 h p168 p292
  let n300 : ¬ e300 x := fun p300 => c1837 h p168 p300
  let p288 : e288 x := Classical.byContradiction fun n288 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n296 : ¬ e296 x := fun p296 => c2186 h p288 p296
  let n298 : ¬ e298 x := fun p298 => c2187 h p288 p298
  c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300

theorem c5268 {x : ℕ → ℤ} (h : OddEvenBad x) : e181 x → (¬ e195 x) → (¬ e199 x) → (¬ e191 x) → (¬ e313 x) → e153 x → (¬ e109 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e295 x) → (¬ e177 x) → (¬ e159 x) → (¬ e147 x) → (¬ e137 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e309 x) → (¬ e117 x) → False :=
  fun p181 n195 n199 n191 n313 p153 n109 n319 n197 n157 n295 n177 n159 n147 n137 n119 n115 n111 n309 n117 =>
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n298 : ¬ e298 x := fun p298 => c1949 h p181 p298
  let n300 : ¬ e300 x := fun p300 => c1950 h p181 p300
  let n314 : ¬ e314 x := fun p314 => c1954 h p181 p314
  let n310 : ¬ e310 x := fun p310 => c2698 h p153 p181 p310
  let p296 : e296 x := Classical.byContradiction fun n296 => c5209 h p153 n300 n298 n296 n295 n199 n195 n191 n115 n111 n119 n189 n109 n117
  let p179 : e179 x := Classical.byContradiction fun n179 => c3742 h p181 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  c1930 h p179 p296

theorem c5269 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e195 x) → (¬ e199 x) → (¬ e191 x) → (¬ e63 x) → (¬ e27 x) → (¬ e30 x) → e94 x → (¬ e313 x) → (¬ e93 x) → (¬ e39 x) → e153 x → (¬ e291 x) → e76 x → (¬ e157 x) → (¬ e295 x) → (¬ e287 x) → (¬ e190 x) → (¬ e177 x) → (¬ e175 x) → (¬ e174 x) → (¬ e173 x) → (¬ e167 x) → (¬ e166 x) → (¬ e165 x) → (¬ e159 x) → (¬ e147 x) → (¬ e137 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e103 x) → (¬ e95 x) → (¬ e78 x) → (¬ e66 x) → (¬ e54 x) → (¬ e42 x) → (¬ e309 x) → (¬ e117 x) → False :=
  fun n195 n199 n191 n63 n27 n30 p94 n313 n93 n39 p153 n291 p76 n157 n295 n287 n190 n177 n175 n174 n173 n167 n166 n165 n159 n147 n137 n119 n115 n111 n103 n95 n78 n66 n54 n42 n309 n117 =>
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n109 : ¬ e109 x := fun p109 => c3798 h p76 n119 p109
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n181 : ¬ e181 x := fun p181 => c5268 h p181 n195 n199 n191 n313 p153 n109 n319 n197 n157 n295 n177 n159 n147 n137 n119 n115 n111 n309 n117
  let p183 : e183 x := Classical.byContradiction fun n183 => c5267 h n181 n183 n195 n199 n191 n63 n27 n30 p94 n93 n39 p153 n291 n109 n299 n198 n197 n75 n295 n287 n190 n175 n174 n173 n167 n166 n165 n119 n115 n111 n103 n95 n78 n66 n54 n42 n117
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n296 : ¬ e296 x := fun p296 => c2597 h p76 p183 p296
  c5209 h p153 n300 n298 n296 n295 n199 n195 n191 n115 n111 n119 n189 n109 n117

theorem c5270 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e199 x) → (¬ e191 x) → (¬ e63 x) → (¬ e27 x) → (¬ e30 x) → (¬ e186 x) → e94 x → (¬ e313 x) → (¬ e93 x) → (¬ e45 x) → (¬ e39 x) → e153 x → (¬ e291 x) → e76 x → (¬ e157 x) → (¬ e295 x) → (¬ e287 x) → (¬ e190 x) → (¬ e178 x) → (¬ e177 x) → (¬ e175 x) → (¬ e174 x) → (¬ e173 x) → (¬ e167 x) → (¬ e166 x) → (¬ e165 x) → (¬ e159 x) → (¬ e147 x) → (¬ e137 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e103 x) → (¬ e95 x) → (¬ e78 x) → (¬ e66 x) → (¬ e60 x) → (¬ e54 x) → (¬ e48 x) → (¬ e42 x) → (¬ e309 x) → (¬ e117 x) → False :=
  fun n199 n191 n63 n27 n30 n186 p94 n313 n93 n45 n39 p153 n291 p76 n157 n295 n287 n190 n178 n177 n175 n174 n173 n167 n166 n165 n159 n147 n137 n119 n115 n111 n103 n95 n78 n66 n60 n54 n48 n42 n309 n117 =>
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let p195 : e195 x := Classical.byContradiction fun n195 => c5269 h n195 n199 n191 n63 n27 n30 p94 n313 n93 n39 p153 n291 p76 n157 n295 n287 n190 n177 n175 n174 n173 n167 n166 n165 n159 n147 n137 n119 n115 n111 n103 n95 n78 n66 n54 n42 n309 n117
  let n179 : ¬ e179 x := fun p179 => c1917 h p179 p195
  let n181 : ¬ e181 x := fun p181 => c1940 h p181 p195
  let n182 : ¬ e182 x := fun p182 => c1960 h p182 p195
  let n183 : ¬ e183 x := fun p183 => c1972 h p183 p195
  let n185 : ¬ e185 x := fun p185 => c2004 h p185 p195
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  let n200 : ¬ e200 x := fun p200 => c2067 h p195 p200
  let n176 : ¬ e176 x := fun p176 => c2592 h p76 p176 p195
  let n180 : ¬ e180 x := fun p180 => c2594 h p76 p180 p195
  let p184 : e184 x := Classical.byContradiction fun n184 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let p188 : e188 x := Classical.byContradiction fun n188 => c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200
  c1995 h p184 p188

theorem c5271 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → (¬ e171 x) → (¬ e131 x) → (¬ e301 x) → (¬ e305 x) → e153 x → (¬ e303 x) → (¬ e169 x) → (¬ e167 x) → (¬ e165 x) → (¬ e163 x) → (¬ e161 x) → (¬ e129 x) → (¬ e127 x) → (¬ e125 x) → (¬ e123 x) → (¬ e121 x) → False :=
  fun p199 n171 n131 n301 n305 p153 n303 n169 n167 n165 n163 n161 n129 n127 n125 n123 n121 =>
  let n302 : ¬ e302 x := fun p302 => c2705 h p153 p199 p302
  let n304 : ¬ e304 x := fun p304 => c2706 h p153 p199 p304
  let n306 : ¬ e306 x := fun p306 => c2707 h p153 p199 p306
  c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306

theorem c5272 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun n309 n308 n117 p1 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p135 : e135 x := Classical.byContradiction fun n135 => c5219 h n135 n309 n308 n117 p1
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n55 : ¬ e55 x := fun p55 => c468 h p55 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n61 : ¬ e61 x := fun p61 => c531 h p61 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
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
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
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
  let n157 : ¬ e157 x := fun p157 => c5234 h p157 p135 n79 n117 p1
  let p76 : e76 x := Classical.byContradiction fun n76 => c5250 h n76 n157 p135 n79 n117
  let n52 : ¬ e52 x := fun p52 => c419 h p52 p76
  let n58 : ¬ e58 x := fun p58 => c503 h p58 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n291 : ¬ e291 x := fun p291 => c2583 h p76 p135 p291
  let n231 : ¬ e231 x := fun p231 => c2580 h p76 p135 p231
  let n273 : ¬ e273 x := fun p273 => c2581 h p76 p135 p273
  let p153 : e153 x := Classical.byContradiction fun n153 => c5263 h n153 p76 n157 p135 n117
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n17 : ¬ e17 x := fun p17 => c2367 h p17 p135 p153
  let n18 : ¬ e18 x := fun p18 => c2376 h p18 p135 p153
  let n20 : ¬ e20 x := fun p20 => c2397 h p20 p135 p153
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
  let p185 : e185 x := Classical.byContradiction fun n185 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n176 : ¬ e176 x := fun p176 => c5264 h p176 n300 n181 n183 n199 n93 n101 n291 n299 n197 n287 n175 n173 n119 n103 n95 n117
  let n184 : ¬ e184 x := fun p184 => c1994 h p184 p185
  let n288 : ¬ e288 x := fun p288 => c2598 h p76 p185 p288
  let p182 : e182 x := Classical.byContradiction fun n182 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let p292 : e292 x := Classical.byContradiction fun n292 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  c1961 h p182 p292

theorem c5273 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun p135 n308 n117 p1 =>
  let p309 : e309 x := Classical.byContradiction fun n309 => c5272 h n309 n308 n117 p1
  let n42 : ¬ e42 x := fun p42 => c300 h p42 p309
  let n76 : ¬ e76 x := fun p76 => c4666 h p309 p76 n42
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n157 : ¬ e157 x := fun p157 => c5234 h p157 p135 n79 n117 p1
  c5250 h n76 n157 p135 n79 n117

theorem c5274 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e76 x) → (¬ e44 x) → (¬ e43 x) → (¬ e42 x) → (¬ e41 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → e1 x → False :=
  fun p157 n76 n44 n43 n42 n41 n40 n39 n79 p1 =>
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n77 : ¬ e77 x := fun p77 => c2257 h p1 p77 p157
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c5275 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun n308 n117 p1 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p309 : e309 x := Classical.byContradiction fun n309 => c5272 h n309 n308 n117 p1
  let n39 : ¬ e39 x := fun p39 => c209 h p39 p309
  let n40 : ¬ e40 x := fun p40 => c245 h p40 p309
  let n41 : ¬ e41 x := fun p41 => c269 h p41 p309
  let n42 : ¬ e42 x := fun p42 => c300 h p42 p309
  let n43 : ¬ e43 x := fun p43 => c328 h p43 p309
  let n44 : ¬ e44 x := fun p44 => c359 h p44 p309
  let n46 : ¬ e46 x := fun p46 => c379 h p46 p309
  let n49 : ¬ e49 x := fun p49 => c396 h p49 p309
  let n93 : ¬ e93 x := fun p93 => c822 h p93 p309
  let n94 : ¬ e94 x := fun p94 => c842 h p94 p309
  let n95 : ¬ e95 x := fun p95 => c879 h p95 p309
  let n96 : ¬ e96 x := fun p96 => c903 h p96 p309
  let n101 : ¬ e101 x := fun p101 => c945 h p101 p309
  let n102 : ¬ e102 x := fun p102 => c965 h p102 p309
  let n103 : ¬ e103 x := fun p103 => c991 h p103 p309
  let n104 : ¬ e104 x := fun p104 => c1016 h p104 p309
  let n119 : ¬ e119 x := fun p119 => c1166 h p119 p309
  let n120 : ¬ e120 x := fun p120 => c1189 h p120 p309
  let n145 : ¬ e145 x := fun p145 => c1611 h p145 p309
  let n147 : ¬ e147 x := fun p147 => c1627 h p147 p309
  let n151 : ¬ e151 x := fun p151 => c1686 h p151 p309
  let n159 : ¬ e159 x := fun p159 => c1772 h p159 p309
  let n229 : ¬ e229 x := fun p229 => c2111 h p229 p309
  let n230 : ¬ e230 x := fun p230 => c2113 h p230 p309
  let n233 : ¬ e233 x := fun p233 => c2122 h p233 p309
  let n234 : ¬ e234 x := fun p234 => c2124 h p234 p309
  let n240 : ¬ e240 x := fun p240 => c2139 h p240 p309
  let n76 : ¬ e76 x := fun p76 => c4666 h p309 p76 n42
  let n239 : ¬ e239 x := fun p239 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  let n135 : ¬ e135 x := fun p135 => c5273 h p135 n308 n117 p1
  let n157 : ¬ e157 x := fun p157 => c5274 h p157 n76 n44 n43 n42 n41 n40 n39 n79 p1
  let n137 : ¬ e137 x := fun p137 => c5218 h n76 n157 p137 n135 n79 n117
  let p153 : e153 x := Classical.byContradiction fun n153 => c4114 h p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c5276 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → e157 x → (¬ e117 x) → e1 x → False :=
  fun p135 p157 n117 p1 =>
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  c5234 h p157 p135 n79 n117 p1

theorem c5277 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e119 x) → (¬ e79 x) → (¬ e77 x) → e157 x → (¬ e109 x) → (¬ e85 x) → (¬ e87 x) → (¬ e117 x) → False :=
  fun p93 n119 n79 n77 p157 n109 n85 n87 n117 =>
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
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
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n39 : ¬ e39 x := fun p39 => c185 h p39 p93
  let n40 : ¬ e40 x := fun p40 => c223 h p40 p93
  let n42 : ¬ e42 x := fun p42 => c275 h p42 p93
  let n43 : ¬ e43 x := fun p43 => c305 h p43 p93
  let n44 : ¬ e44 x := fun p44 => c335 h p44 p93
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n112 : ¬ e112 x := fun p112 => c797 h p93 p112
  let n215 : ¬ e215 x := fun p215 => c811 h p93 p215
  let n216 : ¬ e216 x := fun p216 => c812 h p93 p216
  let n64 : ¬ e64 x := fun p64 => c4947 h p64 n77 p157 n42 n79
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n114 : ¬ e114 x := fun p114 => c4931 h p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let n86 : ¬ e86 x := fun p86 => c257 h p41 p86
  let n102 : ¬ e102 x := fun p102 => c2460 h p41 p102 p157
  let p63 : e63 x := Classical.byContradiction fun n63 => c4195 h n109 n64 n113 n70 n69 n75 n220 n218 n216 n120 n119 n116 n115 n112 n111 n80 n78 n72 n79 p41 n76 n117 n63
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let p88 : e88 x := Classical.byContradiction fun n88 => c3025 h n88 n114 n27 n30 n86 n116 n85 n87 n54 n101 n102 n69 n103 n104 n72 n113 n115
  c2507 h p63 p88 p93

theorem c5278 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e99 x) → e296 x → (¬ e93 x) → (¬ e135 x) → e308 x → False :=
  fun n99 p296 n93 n135 p308 =>
  let n268 : ¬ e268 x := fun p268 => c2725 h p268 p296 p308
  let n290 : ¬ e290 x := fun p290 => c2193 h p290 p296
  let n179 : ¬ e179 x := fun p179 => c1930 h p179 p296
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n13 : ¬ e13 x := fun p13 => c3410 h p13 n290 n179 n93 p308 n99
  let p151 : e151 x := Classical.byContradiction fun n151 => c3694 h n268 p308 n93 n151 n135 n191 n99 n189
  c2851 h p296 p151 n13 p308

theorem c5279 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e93 x) → (¬ e135 x) → e308 x → False :=
  fun n111 n93 n135 p308 =>
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n109 : ¬ e109 x := fun p109 => c3067 h p109 p308
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n173 : ¬ e173 x := fun p173 => c1864 h p173 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n276 : ¬ e276 x := fun p276 => c2169 h p276 p296
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n268 : ¬ e268 x := fun p268 => c2725 h p268 p296 p308
  let n11 : ¬ e11 x := fun p11 => c2858 h p11 p296 n85 n87 p308
  let p99 : e99 x := Classical.byContradiction fun n99 => c5278 h n99 p296 n93 n135 p308
  let n13 : ¬ e13 x := fun p13 => c2325 h p13 p99 p308
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let n151 : ¬ e151 x := fun p151 => c2851 h p296 p151 n13 p308
  let n267 : ¬ e267 x := fun p267 => c2291 h p10 p267 p308
  c3693 h n268 n264 p308 n276 n111 n93 n151 p10 n267 n135

theorem c5280 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e135 x) → e308 x → False :=
  fun n93 n135 p308 =>
  let p111 : e111 x := Classical.byContradiction fun n111 => c5279 h n111 n93 n135 p308
  let n99 : ¬ e99 x := fun p99 => c911 h p99 p111
  c3403 h p111 n93 p308 n99

theorem c5281 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e183 x) → (¬ e83 x) → (¬ e293 x) → (¬ e291 x) → (¬ e81 x) → (¬ e181 x) → (¬ e107 x) → (¬ e105 x) → (¬ e103 x) → (¬ e101 x) → e308 x → False :=
  fun p193 n183 n83 n293 n291 n81 n181 n107 n105 n103 n101 p308 =>
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n187 : ¬ e187 x := fun p187 => c2012 h p187 p193
  let n292 : ¬ e292 x := fun p292 => c2058 h p193 p292
  let n294 : ¬ e294 x := fun p294 => c2059 h p193 p294
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c5282 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → e13 x → (¬ e317 x) → (¬ e311 x) → (¬ e293 x) → (¬ e291 x) → (¬ e125 x) → (¬ e121 x) → (¬ e81 x) → (¬ e181 x) → (¬ e155 x) → (¬ e153 x) → (¬ e147 x) → (¬ e143 x) → (¬ e141 x) → (¬ e107 x) → (¬ e105 x) → (¬ e103 x) → (¬ e101 x) → e308 x → False :=
  fun n183 p13 n317 n311 n293 n291 n125 n121 n81 n181 n155 n153 n147 n143 n141 n107 n105 n103 n101 p308 =>
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n193 : ¬ e193 x := fun p193 => c5281 h p193 n183 n83 n293 n291 n81 n181 n107 n105 n103 n101 p308
  let p195 : e195 x := Classical.byContradiction fun n195 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  c3149 h p195 n187 n141 n183 n147 p13 p308 n121

theorem c5283 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e117 x) → e1 x → False :=
  fun p157 n117 p1 =>
  let p308 : e308 x := Classical.byContradiction fun n308 => c5275 h n308 n117 p1
  let n109 : ¬ e109 x := fun p109 => c3067 h p109 p308
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n147 : ¬ e147 x := fun p147 => c1621 h p147 p157
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n155 : ¬ e155 x := fun p155 => c1725 h p155 p157
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n181 : ¬ e181 x := fun p181 => c2711 h p157 p181 p308
  let n135 : ¬ e135 x := fun p135 => c5276 h p135 p157 n117 p1
  let p93 : e93 x := Classical.byContradiction fun n93 => c5280 h n93 n135 p308
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let n291 : ¬ e291 x := fun p291 => c2613 h p93 p157 p291
  let n293 : ¬ e293 x := fun p293 => c2614 h p93 p157 p293
  let n311 : ¬ e311 x := fun p311 => c2615 h p93 p157 p311
  let n317 : ¬ e317 x := fun p317 => c2616 h p93 p157 p317
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n119 : ¬ e119 x := fun p119 => c2330 h p13 p119 p308
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let p183 : e183 x := Classical.byContradiction fun n183 => c5282 h n183 p13 n317 n311 n293 n291 n125 n121 n81 n181 n155 n153 n147 n143 n141 n107 n105 n103 n101 p308
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let p296 : e296 x := Classical.byContradiction fun n296 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  let p290 : e290 x := Classical.byContradiction fun n290 => c5192 h p183 n105 n294 n290 n300 n289 n199 n179 n107 n99 n97 n177 n299 n197 n119 n117
  c2193 h p290 p296

theorem c5284 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e157 x) → e308 x → (¬ e117 x) → False :=
  fun p135 n157 p308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n99 : ¬ e99 x := fun p99 => c915 h p99 p135
  let p76 : e76 x := Classical.byContradiction fun n76 => c5250 h n76 n157 p135 n79 n117
  let n153 : ¬ e153 x := fun p153 => c3411 h p308 n99 p76 p153
  c5263 h n153 p76 n157 p135 n117

theorem c5285 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e197 x) → (¬ e291 x) → (¬ e145 x) → (¬ e199 x) → (¬ e105 x) → (¬ e181 x) → (¬ e183 x) → (¬ e159 x) → (¬ e147 x) → (¬ e103 x) → (¬ e83 x) → (¬ e179 x) → (¬ e137 x) → (¬ e107 x) → (¬ e101 x) → (¬ e81 x) → (¬ e157 x) → e308 x → False :=
  fun p193 n197 n291 n145 n199 n105 n181 n183 n159 n147 n103 n83 n179 n137 n107 n101 n81 n157 p308 =>
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n309 : ¬ e309 x := fun p309 => c2240 h p308 p309
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n187 : ¬ e187 x := fun p187 => c2012 h p187 p193
  let n319 : ¬ e319 x := fun p319 => c2062 h p193 p319
  let p293 : e293 x := Classical.byContradiction fun n293 => c5281 h p193 n183 n83 n293 n291 n81 n181 n107 n105 n103 n101 p308
  let p313 : e313 x := Classical.byContradiction fun n313 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  c2201 h p293 p313

theorem c5286 {x : ℕ → ℤ} (h : OddEvenBad x) : e317 x → (¬ e187 x) → (¬ e197 x) → (¬ e145 x) → (¬ e199 x) → (¬ e159 x) → (¬ e147 x) → (¬ e179 x) → (¬ e137 x) → (¬ e157 x) → (¬ e314 x) → (¬ e310 x) → (¬ e309 x) → (¬ e177 x) → False :=
  fun p317 n187 n197 n145 n199 n159 n147 n179 n137 n157 n314 n310 n309 n177 =>
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n313 : ¬ e313 x := fun p313 => c2252 h p313 p317
  let n319 : ¬ e319 x := fun p319 => c2255 h p317 p319
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c5287 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → (¬ e113 x) → (¬ e145 x) → (¬ e143 x) → (¬ e105 x) → (¬ e155 x) → (¬ e141 x) → (¬ e153 x) → (¬ e263 x) → (¬ e261 x) → (¬ e127 x) → (¬ e103 x) → (¬ e83 x) → (¬ e123 x) → (¬ e125 x) → (¬ e121 x) → (¬ e115 x) → (¬ e107 x) → (¬ e101 x) → (¬ e81 x) → e308 x → False :=
  fun p311 n113 n145 n143 n105 n155 n141 n153 n263 n261 n127 n103 n83 n123 n125 n121 n115 n107 n101 n81 p308 =>
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n272 : ¬ e272 x := fun p272 => c2167 h p272 p311
  let n274 : ¬ e274 x := fun p274 => c2168 h p274 p311
  let n278 : ¬ e278 x := fun p278 => c2172 h p278 p311
  let n273 : ¬ e273 x := fun p273 => c2726 h p273 p308 p311
  let n277 : ¬ e277 x := fun p277 => c2727 h p277 p308 p311
  let p262 : e262 x := Classical.byContradiction fun n262 => c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274
  let p264 : e264 x := Classical.byContradiction fun n264 => c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278
  c2153 h p262 p264

theorem c5288 {x : ℕ → ℤ} (h : OddEvenBad x) : e317 x → (¬ e197 x) → (¬ e145 x) → (¬ e199 x) → (¬ e159 x) → (¬ e147 x) → (¬ e179 x) → (¬ e137 x) → (¬ e157 x) → (¬ e314 x) → (¬ e310 x) → (¬ e309 x) → (¬ e177 x) → False :=
  fun p317 n197 n145 n199 n159 n147 n179 n137 n157 n314 n310 n309 n177 =>
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  c5286 h p317 n187 n197 n145 n199 n159 n147 n179 n137 n157 n314 n310 n309 n177

theorem c5289 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → (¬ e145 x) → (¬ e143 x) → (¬ e105 x) → (¬ e155 x) → (¬ e141 x) → (¬ e153 x) → (¬ e263 x) → (¬ e261 x) → (¬ e127 x) → (¬ e103 x) → (¬ e83 x) → (¬ e123 x) → (¬ e125 x) → (¬ e121 x) → (¬ e115 x) → (¬ e107 x) → (¬ e101 x) → (¬ e81 x) → e308 x → False :=
  fun p311 n145 n143 n105 n155 n141 n153 n263 n261 n127 n103 n83 n123 n125 n121 n115 n107 n101 n81 p308 =>
  let n113 : ¬ e113 x := fun p113 => c2651 h p113 p308 p311
  c5287 h p311 n113 n145 n143 n105 n155 n141 n153 n263 n261 n127 n103 n83 n123 n125 n121 n115 n107 n101 n81 p308

theorem c5290 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e197 x) → (¬ e291 x) → (¬ e311 x) → (¬ e145 x) → (¬ e199 x) → (¬ e195 x) → (¬ e143 x) → (¬ e105 x) → (¬ e181 x) → (¬ e183 x) → (¬ e159 x) → (¬ e141 x) → (¬ e153 x) → (¬ e127 x) → (¬ e103 x) → (¬ e83 x) → (¬ e179 x) → (¬ e137 x) → (¬ e125 x) → (¬ e107 x) → (¬ e101 x) → (¬ e81 x) → (¬ e157 x) → e308 x → False :=
  fun n197 n291 n311 n145 n199 n195 n143 n105 n181 n183 n159 n141 n153 n127 n103 n83 n179 n137 n125 n107 n101 n81 n157 p308 =>
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n309 : ¬ e309 x := fun p309 => c2240 h p308 p309
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n193 : ¬ e193 x := fun p193 => c5285 h p193 n197 n291 n145 n199 n105 n181 n183 n159 n147 n103 n83 n179 n137 n107 n101 n81 n157 p308
  let n317 : ¬ e317 x := fun p317 => c5288 h p317 n197 n145 n199 n159 n147 n179 n137 n157 n314 n310 n309 n177
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c5293 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → (¬ e195 x) → (¬ e143 x) → (¬ e181 x) → (¬ e183 x) → (¬ e141 x) → (¬ e153 x) → (¬ e127 x) → (¬ e125 x) → e308 x → False :=
  fun p145 n195 n143 n181 n183 n141 n153 n127 n125 p308 =>
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n317 : ¬ e317 x := fun p317 => c1612 h p145 p317
  let n311 : ¬ e311 x := fun p311 => c2691 h p145 p308 p311
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c5295 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → (¬ e183 x) → (¬ e141 x) → (¬ e147 x) → e13 x → (¬ e121 x) → e308 x → False :=
  fun p195 n183 n141 n147 p13 n121 p308 =>
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  c3149 h p195 n187 n141 n183 n147 p13 p308 n121

theorem c5296 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e159 x) → (¬ e147 x) → (¬ e179 x) → (¬ e137 x) → (¬ e157 x) → e308 x → False :=
  fun p143 n159 n147 n179 n137 n157 p308 =>
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n309 : ¬ e309 x := fun p309 => c2240 h p308 p309
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n197 : ¬ e197 x := fun p197 => c1577 h p143 p197
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let n319 : ¬ e319 x := fun p319 => c1583 h p143 p319
  let n187 : ¬ e187 x := fun p187 => c2680 h p143 p187 p308
  let n199 : ¬ e199 x := fun p199 => c2683 h p143 p199 p308
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c5298 {x : ℕ → ℤ} (h : OddEvenBad x) : e181 x → (¬ e159 x) → (¬ e147 x) → (¬ e179 x) → (¬ e137 x) → (¬ e157 x) → e308 x → False :=
  fun p181 n159 n147 n179 n137 n157 p308 =>
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n309 : ¬ e309 x := fun p309 => c2240 h p308 p309
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n197 : ¬ e197 x := fun p197 => c1941 h p181 p197
  let n199 : ¬ e199 x := fun p199 => c1942 h p181 p199
  let n313 : ¬ e313 x := fun p313 => c1953 h p181 p313
  let n319 : ¬ e319 x := fun p319 => c1957 h p181 p319
  let n145 : ¬ e145 x := fun p145 => c2685 h p145 p181 p308
  c3742 h p181 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157

theorem c5300 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e119 x) → (¬ e179 x) → (¬ e115 x) → (¬ e111 x) → (¬ e107 x) → (¬ e99 x) → (¬ e97 x) → e308 x → (¬ e117 x) → False :=
  fun p183 n119 n179 n115 n111 n107 n99 n97 p308 n117 =>
  let n109 : ¬ e109 x := fun p109 => c3067 h p109 p308
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n197 : ¬ e197 x := fun p197 => c1973 h p183 p197
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n299 : ¬ e299 x := fun p299 => c1986 h p183 p299
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n105 : ¬ e105 x := fun p105 => c2641 h p105 p183 p308
  let n113 : ¬ e113 x := fun p113 => c2647 h p113 p183 p308
  let p290 : e290 x := Classical.byContradiction fun n290 => c5192 h p183 n105 n294 n290 n300 n289 n199 n179 n107 n99 n97 n177 n299 n197 n119 n117
  let p296 : e296 x := Classical.byContradiction fun n296 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  c2193 h p290 p296

theorem c5301 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e197 x) → (¬ e199 x) → (¬ e311 x) → (¬ e105 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → (¬ e183 x) → e13 x → (¬ e137 x) → (¬ e125 x) → (¬ e121 x) → (¬ e107 x) → (¬ e101 x) → (¬ e81 x) → (¬ e157 x) → e308 x → False :=
  fun n197 n199 n311 n105 n141 n159 n153 n183 p13 n137 n125 n121 n107 n101 n81 n157 p308 =>
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n181 : ¬ e181 x := fun p181 => c5298 h p181 n159 n147 n179 n137 n157 p308
  let n143 : ¬ e143 x := fun p143 => c5296 h p143 n159 n147 n179 n137 n157 p308
  let n195 : ¬ e195 x := fun p195 => c5295 h p195 n183 n141 n147 p13 n121 p308
  let n145 : ¬ e145 x := fun p145 => c5293 h p145 n195 n143 n181 n183 n141 n153 n127 n125 p308
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n309 : ¬ e309 x := fun p309 => c2240 h p308 p309
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let p291 : e291 x := Classical.byContradiction fun n291 => c5290 h n197 n291 n311 n145 n199 n195 n143 n105 n181 n183 n159 n141 n153 n127 n103 n83 n179 n137 n125 n107 n101 n81 n157 p308
  let n317 : ¬ e317 x := fun p317 => c5288 h p317 n197 n145 n199 n159 n147 n179 n137 n157 n314 n310 n309 n177
  let n313 : ¬ e313 x := fun p313 => c2196 h p291 p313
  let p193 : e193 x := Classical.byContradiction fun n193 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n187 : ¬ e187 x := fun p187 => c2012 h p187 p193
  c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141

theorem c5302 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → (¬ e311 x) → (¬ e195 x) → (¬ e155 x) → (¬ e141 x) → (¬ e181 x) → (¬ e143 x) → (¬ e153 x) → (¬ e183 x) → (¬ e127 x) → e93 x → (¬ e318 x) → (¬ e312 x) → (¬ e304 x) → (¬ e303 x) → (¬ e167 x) → (¬ e165 x) → False :=
  fun p197 n311 n195 n155 n141 n181 n143 n153 n183 n127 p93 n318 n312 n304 n303 n167 n165 =>
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n193 : ¬ e193 x := fun p193 => c2055 h p193 p197
  let n317 : ¬ e317 x := fun p317 => c2620 h p93 p197 p317
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c5303 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e105 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → (¬ e183 x) → e93 x → (¬ e157 x) → e308 x → False :=
  fun n105 n141 n159 n153 n183 p93 n157 p308 =>
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n181 : ¬ e181 x := fun p181 => c5298 h p181 n159 n147 n179 n137 n157 p308
  let n143 : ¬ e143 x := fun p143 => c5296 h p143 n159 n147 n179 n137 n157 p308
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n195 : ¬ e195 x := fun p195 => c5295 h p195 n183 n141 n147 p13 n121 p308
  let n145 : ¬ e145 x := fun p145 => c5293 h p145 n195 n143 n181 n183 n141 n153 n127 n125 p308
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n263 : ¬ e263 x := fun p263 => c2350 h p13 p263 p308
  let n261 : ¬ e261 x := fun p261 => c2349 h p13 p261 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n123 : ¬ e123 x := fun p123 => c2331 h p13 p123 p308
  let n115 : ¬ e115 x := fun p115 => c798 h p93 p115
  let n107 : ¬ e107 x := fun p107 => c793 h p93 p107
  let n101 : ¬ e101 x := fun p101 => c792 h p93 p101
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n311 : ¬ e311 x := fun p311 => c5289 h p311 n145 n143 n105 n155 n141 n153 n263 n261 n127 n103 n83 n123 n125 n121 n115 n107 n101 n81 p308
  let n197 : ¬ e197 x := fun p197 => c5302 h p197 n311 n195 n155 n141 n181 n143 n153 n183 n127 p93 n318 n312 n304 n303 n167 n165
  let p199 : e199 x := Classical.byContradiction fun n199 => c5301 h n197 n199 n311 n105 n141 n159 n153 n183 p13 n137 n125 n121 n107 n101 n81 n157 p308
  let n185 : ¬ e185 x := fun p185 => c2005 h p185 p199
  let n187 : ¬ e187 x := fun p187 => c2015 h p187 p199
  let n313 : ¬ e313 x := fun p313 => c2085 h p199 p313
  c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141

theorem c5304 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → (¬ e183 x) → e93 x → (¬ e157 x) → e308 x → False :=
  fun n141 n159 n153 n183 p93 n157 p308 =>
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n181 : ¬ e181 x := fun p181 => c5298 h p181 n159 n147 n179 n137 n157 p308
  let n143 : ¬ e143 x := fun p143 => c5296 h p143 n159 n147 n179 n137 n157 p308
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n195 : ¬ e195 x := fun p195 => c5295 h p195 n183 n141 n147 p13 n121 p308
  let p105 : e105 x := Classical.byContradiction fun n105 => c5303 h n105 n141 n159 n153 n183 p93 n157 p308
  let n193 : ¬ e193 x := fun p193 => c1023 h p105 p193
  let n317 : ¬ e317 x := fun p317 => c1024 h p105 p317
  let n311 : ¬ e311 x := fun p311 => c2643 h p105 p308 p311
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c5305 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e159 x) → (¬ e153 x) → (¬ e183 x) → e93 x → (¬ e157 x) → e308 x → False :=
  fun n159 n153 n183 p93 n157 p308 =>
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n115 : ¬ e115 x := fun p115 => c798 h p93 p115
  let n107 : ¬ e107 x := fun p107 => c793 h p93 p107
  let n101 : ¬ e101 x := fun p101 => c792 h p93 p101
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n181 : ¬ e181 x := fun p181 => c5298 h p181 n159 n147 n179 n137 n157 p308
  let p141 : e141 x := Classical.byContradiction fun n141 => c5304 h n141 n159 n153 n183 p93 n157 p308
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n291 : ¬ e291 x := fun p291 => c1546 h p141 p291
  let n293 : ¬ e293 x := fun p293 => c1547 h p141 p293
  let n297 : ¬ e297 x := fun p297 => c1548 h p141 p297
  let n187 : ¬ e187 x := fun p187 => c2673 h p141 p187 p308
  let n195 : ¬ e195 x := fun p195 => c2674 h p141 p195 p308
  let n292 : ¬ e292 x := fun p292 => c2336 h p13 p141 p292
  let n294 : ¬ e294 x := fun p294 => c2337 h p13 p141 p294
  let n298 : ¬ e298 x := fun p298 => c2338 h p13 p141 p298
  let p113 : e113 x := Classical.byContradiction fun n113 => c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298
  let p105 : e105 x := Classical.byContradiction fun n105 => c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294
  c1018 h p105 p113

theorem c5306 {x : ℕ → ℤ} (h : OddEvenBad x) : e313 x → (¬ e311 x) → (¬ e105 x) → (¬ e181 x) → (¬ e143 x) → (¬ e141 x) → (¬ e153 x) → (¬ e183 x) → e13 x → (¬ e125 x) → (¬ e121 x) → (¬ e107 x) → (¬ e101 x) → (¬ e81 x) → e308 x → False :=
  fun p313 n311 n105 n181 n143 n141 n153 n183 p13 n125 n121 n107 n101 n81 p308 =>
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n291 : ¬ e291 x := fun p291 => c2196 h p291 p313
  let n293 : ¬ e293 x := fun p293 => c2201 h p293 p313
  let n317 : ¬ e317 x := fun p317 => c2252 h p313 p317
  c5282 h n183 p13 n317 n311 n293 n291 n125 n121 n81 n181 n155 n153 n147 n143 n141 n107 n105 n103 n101 p308

theorem c5307 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e313 x) → (¬ e311 x) → (¬ e181 x) → (¬ e143 x) → (¬ e141 x) → (¬ e147 x) → (¬ e183 x) → e13 x → (¬ e121 x) → e308 x → False :=
  fun p193 n313 n311 n181 n143 n141 n147 n183 p13 n121 p308 =>
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n187 : ¬ e187 x := fun p187 => c2012 h p187 p193
  c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141

theorem c5308 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e105 x) → (¬ e181 x) → (¬ e143 x) → (¬ e141 x) → (¬ e153 x) → (¬ e183 x) → e13 x → (¬ e125 x) → (¬ e121 x) → (¬ e115 x) → (¬ e107 x) → (¬ e101 x) → (¬ e81 x) → e308 x → False :=
  fun n105 n181 n143 n141 n153 n183 p13 n125 n121 n115 n107 n101 n81 p308 =>
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n195 : ¬ e195 x := fun p195 => c5295 h p195 n183 n141 n147 p13 n121 p308
  let n145 : ¬ e145 x := fun p145 => c5293 h p145 n195 n143 n181 n183 n141 n153 n127 n125 p308
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n263 : ¬ e263 x := fun p263 => c2350 h p13 p263 p308
  let n261 : ¬ e261 x := fun p261 => c2349 h p13 p261 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n123 : ¬ e123 x := fun p123 => c2331 h p13 p123 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n311 : ¬ e311 x := fun p311 => c5289 h p311 n145 n143 n105 n155 n141 n153 n263 n261 n127 n103 n83 n123 n125 n121 n115 n107 n101 n81 p308
  let n313 : ¬ e313 x := fun p313 => c5306 h p313 n311 n105 n181 n143 n141 n153 n183 p13 n125 n121 n107 n101 n81 p308
  let n193 : ¬ e193 x := fun p193 => c5307 h p193 n313 n311 n181 n143 n141 n147 n183 p13 n121 p308
  let p317 : e317 x := Classical.byContradiction fun n317 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141

theorem c5309 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e183 x) → e93 x → (¬ e157 x) → e308 x → False :=
  fun n153 n183 p93 n157 p308 =>
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n115 : ¬ e115 x := fun p115 => c798 h p93 p115
  let n107 : ¬ e107 x := fun p107 => c793 h p93 p107
  let n101 : ¬ e101 x := fun p101 => c792 h p93 p101
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let p159 : e159 x := Classical.byContradiction fun n159 => c5305 h n159 n153 n183 p93 n157 p308
  let n141 : ¬ e141 x := fun p141 => c1519 h p141 p159
  let n143 : ¬ e143 x := fun p143 => c1568 h p143 p159
  let n181 : ¬ e181 x := fun p181 => c1767 h p159 p181
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n195 : ¬ e195 x := fun p195 => c5295 h p195 n183 n141 n147 p13 n121 p308
  let p105 : e105 x := Classical.byContradiction fun n105 => c5308 h n105 n181 n143 n141 n153 n183 p13 n125 n121 n115 n107 n101 n81 p308
  let n193 : ¬ e193 x := fun p193 => c1023 h p105 p193
  let n317 : ¬ e317 x := fun p317 => c1024 h p105 p317
  let n311 : ¬ e311 x := fun p311 => c2643 h p105 p308 p311
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c5310 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e117 x) → e1 x → False :=
  fun n117 p1 =>
  let p308 : e308 x := Classical.byContradiction fun n308 => c5275 h n308 n117 p1
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n157 : ¬ e157 x := fun p157 => c5283 h p157 n117 p1
  let n135 : ¬ e135 x := fun p135 => c5284 h p135 n157 p308 n117
  let p93 : e93 x := Classical.byContradiction fun n93 => c5280 h n93 n135 p308
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n101 : ¬ e101 x := fun p101 => c792 h p93 p101
  let n107 : ¬ e107 x := fun p107 => c793 h p93 p107
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n115 : ¬ e115 x := fun p115 => c798 h p93 p115
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n119 : ¬ e119 x := fun p119 => c2330 h p13 p119 p308
  let n183 : ¬ e183 x := fun p183 => c5300 h p183 n119 n179 n115 n111 n107 n99 n97 p308 n117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5309 h n153 n183 p93 n157 p308
  let p293 : e293 x := Classical.byContradiction fun n293 => c3408 h n183 p13 n293 n121 n81 p308 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n181 : ¬ e181 x := fun p181 => c2697 h p153 p181 p308
  let n185 : ¬ e185 x := fun p185 => c2700 h p153 p185 p308
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n311 : ¬ e311 x := fun p311 => c2709 h p153 p308 p311
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  let n313 : ¬ e313 x := fun p313 => c2201 h p293 p313
  let n195 : ¬ e195 x := fun p195 => c5295 h p195 n183 n141 n147 p13 n121 p308
  let p298 : e298 x := Classical.byContradiction fun n298 => c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298
  let p187 : e187 x := Classical.byContradiction fun n187 => c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141
  c2016 h p187 p298

theorem c5312 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e135 x → (¬ e155 x) → (¬ e159 x) → (¬ e153 x) → (¬ e79 x) → e117 x → False :=
  fun p63 p135 n155 n159 n153 n79 p117 =>
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n237 : ¬ e237 x := fun p237 => c2512 h p63 p117 p237
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c5313 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e155 x) → (¬ e145 x) → (¬ e147 x) → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e79 x) → e117 x → False :=
  fun p135 n155 n145 n147 n159 n153 p93 n79 p117 =>
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n66 : ¬ e66 x := fun p66 => c565 h p66 p93
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n138 : ¬ e138 x := fun p138 => c1374 h p135 p138
  let n140 : ¬ e140 x := fun p140 => c1376 h p135 p140
  let n148 : ¬ e148 x := fun p148 => c1380 h p135 p148
  let n150 : ¬ e150 x := fun p150 => c1382 h p135 p150
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n152 : ¬ e152 x := fun p152 => c1384 h p135 p152
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n63 : ¬ e63 x := fun p63 => c5312 h p63 p135 n155 n159 n153 n79 p117
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n146 : ¬ e146 x := fun p146 => c1613 h p146 p154
  let n237 : ¬ e237 x := fun p237 => c1721 h p154 p237
  let p45 : e45 x := Classical.byContradiction fun n45 => c3625 h n146 n138 n147 n158 n140 n60 n137 n48 n57 n145 n148 n75 n157 n45 n78 n159 n160
  let p64 : e64 x := Classical.byContradiction fun n64 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c363 h p45 p64

theorem c5315 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e145 x) → (¬ e147 x) → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e79 x) → e117 x → False :=
  fun p135 n145 n147 n159 n153 p93 n79 p117 =>
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  c5313 h p135 n155 n145 n147 n159 n153 p93 n79 p117

theorem c5316 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e240 x) → (¬ e135 x) → (¬ e143 x) → (¬ e159 x) → (¬ e141 x) → e93 x → (¬ e79 x) → e117 x → False :=
  fun p175 n240 n135 n143 n159 n141 p93 n79 p117 =>
  let n43 : ¬ e43 x := fun p43 => c305 h p43 p93
  let n42 : ¬ e42 x := fun p42 => c275 h p42 p93
  let n40 : ¬ e40 x := fun p40 => c223 h p40 p93
  let n39 : ¬ e39 x := fun p39 => c185 h p39 p93
  let n136 : ¬ e136 x := fun p136 => c1437 h p136 p175
  let n144 : ¬ e144 x := fun p144 => c1591 h p144 p175
  let n160 : ¬ e160 x := fun p160 => c1777 h p160 p175
  let n228 : ¬ e228 x := fun p228 => c1873 h p175 p228
  let n232 : ¬ e232 x := fun p232 => c1874 h p175 p232
  c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79

theorem c5318 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e135 x) → (¬ e143 x) → (¬ e159 x) → (¬ e141 x) → e93 x → (¬ e79 x) → e117 x → False :=
  fun p175 n135 n143 n159 n141 p93 n79 p117 =>
  let n240 : ¬ e240 x := fun p240 => c1877 h p175 p240
  c5316 h p175 n240 n135 n143 n159 n141 p93 n79 p117

theorem c5320 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e147 x) → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e79 x) → e117 x → False :=
  fun p135 n147 n159 n153 p93 n79 p117 =>
  let n66 : ¬ e66 x := fun p66 => c565 h p66 p93
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n150 : ¬ e150 x := fun p150 => c1382 h p135 p150
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n152 : ¬ e152 x := fun p152 => c1384 h p135 p152
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n63 : ¬ e63 x := fun p63 => c5312 h p63 p135 n155 n159 n153 n79 p117
  let p145 : e145 x := Classical.byContradiction fun n145 => c5315 h p135 n145 n147 n159 n153 p93 n79 p117
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  c1595 h p145 p154

theorem c5322 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → e93 x → False :=
  fun p123 p93 =>
  let n275 : ¬ e275 x := fun p275 => c818 h p93 p275
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  let n265 : ¬ e265 x := fun p265 => c816 h p93 p265
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n129 : ¬ e129 x := fun p129 => c801 h p93 p129
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n89 : ¬ e89 x := fun p89 => c780 h p89 p93
  let n91 : ¬ e91 x := fun p91 => c784 h p91 p123
  let n131 : ¬ e131 x := fun p131 => c1213 h p123 p131
  let n151 : ¬ e151 x := fun p151 => c1219 h p123 p151
  let n266 : ¬ e266 x := fun p266 => c1237 h p123 p266
  let n270 : ¬ e270 x := fun p270 => c1239 h p123 p270
  let n276 : ¬ e276 x := fun p276 => c1241 h p123 p276
  c3633 h n265 n270 n269 n111 n99 n266 n276 n137 n131 n97 n89 n129 n109 n91 n151 n275

theorem c5323 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → (¬ e127 x) → (¬ e167 x) → (¬ e175 x) → (¬ e135 x) → e93 x → (¬ e308 x) → False :=
  fun p179 n127 n167 n175 n135 p93 n308 =>
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n307 : ¬ e307 x := fun p307 => c821 h p93 p307
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n173 : ¬ e173 x := fun p173 => c807 h p93 p173
  let n123 : ¬ e123 x := fun p123 => c5322 h p123 p93
  let n304 : ¬ e304 x := fun p304 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n315 : ¬ e315 x := fun p315 => c823 h p93 p315
  let n303 : ¬ e303 x := fun p303 => c820 h p93 p303
  let n189 : ¬ e189 x := fun p189 => c809 h p93 p189
  let n165 : ¬ e165 x := fun p165 => c806 h p93 p165
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n151 : ¬ e151 x := fun p151 => c1660 h p151 p179
  let n191 : ¬ e191 x := fun p191 => c1915 h p179 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5324 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e155 x) → (¬ e127 x) → (¬ e167 x) → (¬ e175 x) → (¬ e135 x) → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e308 x) → e117 x → False :=
  fun n151 n155 n127 n167 n175 n135 n159 n153 p93 n308 p117 =>
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n307 : ¬ e307 x := fun p307 => c821 h p93 p307
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n173 : ¬ e173 x := fun p173 => c807 h p93 p173
  let n123 : ¬ e123 x := fun p123 => c5322 h p123 p93
  let n304 : ¬ e304 x := fun p304 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n315 : ¬ e315 x := fun p315 => c823 h p93 p315
  let n303 : ¬ e303 x := fun p303 => c820 h p93 p303
  let n189 : ¬ e189 x := fun p189 => c809 h p93 p189
  let n165 : ¬ e165 x := fun p165 => c806 h p93 p165
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n43 : ¬ e43 x := fun p43 => c305 h p43 p93
  let n42 : ¬ e42 x := fun p42 => c275 h p42 p93
  let n39 : ¬ e39 x := fun p39 => c185 h p39 p93
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p63 : e63 x := Classical.byContradiction fun n63 => c4752 h n123 n121 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n237 : ¬ e237 x := fun p237 => c2512 h p63 p117 p237
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n238 : ¬ e238 x := fun p238 => c2036 h p191 p238
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c5325 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → (¬ e127 x) → (¬ e167 x) → (¬ e183 x) → (¬ e143 x) → (¬ e135 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e308 x) → e117 x → False :=
  fun n155 n127 n167 n183 n143 n135 n141 n159 n153 p93 n308 p117 =>
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n307 : ¬ e307 x := fun p307 => c821 h p93 p307
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n173 : ¬ e173 x := fun p173 => c807 h p93 p173
  let n123 : ¬ e123 x := fun p123 => c5322 h p123 p93
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n175 : ¬ e175 x := fun p175 => c5318 h p175 n135 n143 n159 n141 p93 n79 p117
  let n304 : ¬ e304 x := fun p304 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let n303 : ¬ e303 x := fun p303 => c820 h p93 p303
  let n177 : ¬ e177 x := fun p177 => c808 h p93 p177
  let n165 : ¬ e165 x := fun p165 => c806 h p93 p165
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let p151 : e151 x := Classical.byContradiction fun n151 => c5324 h n151 n155 n127 n167 n175 n135 n159 n153 p93 n308 p117
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153

theorem c5326 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → (¬ e175 x) → (¬ e135 x) → e93 x → (¬ e308 x) → False :=
  fun p155 n175 n135 p93 n308 =>
  let n123 : ¬ e123 x := fun p123 => c5322 h p123 p93
  let n315 : ¬ e315 x := fun p315 => c823 h p93 p315
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n189 : ¬ e189 x := fun p189 => c809 h p93 p189
  let n177 : ¬ e177 x := fun p177 => c808 h p93 p177
  let n173 : ¬ e173 x := fun p173 => c807 h p93 p173
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n151 : ¬ e151 x := fun p151 => c1644 h p151 p155
  c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308

theorem c5327 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → e93 x → False :=
  fun p127 p93 =>
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n151 : ¬ e151 x := fun p151 => c1281 h p127 p151
  c4647 h p93 p127 n151 n137 n109

theorem c5328 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e79 x) → e117 x → False :=
  fun p135 n159 n153 p93 n79 p117 =>
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  c5320 h p135 n147 n159 n153 p93 n79 p117

theorem c5330 {x : ℕ → ℤ} (h : OddEvenBad x) : e256 x → (¬ e37 x) → (¬ e253 x) → e302 x → (¬ e249 x) → (¬ e245 x) → (¬ e171 x) → (¬ e169 x) → e183 x → (¬ e179 x) → (¬ e159 x) → e93 x → (¬ e79 x) → e117 x → False :=
  fun p256 n37 n253 p302 n249 n245 n171 n169 p183 n179 n159 p93 n79 p117 =>
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n177 : ¬ e177 x := fun p177 => c808 h p93 p177
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n49 : ¬ e49 x := fun p49 => c388 h p49 p93
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n246 : ¬ e246 x := fun p246 => c2147 h p246 p256
  let n250 : ¬ e250 x := fun p250 => c2151 h p250 p256
  let p34 : e34 x := Classical.byContradiction fun n34 => c54 h n34 n169 n245 n37 n171 n246 n58 n185 n253 n61 n187 n254 n70 n193 n257 n73 n195 n258
  let p46 : e46 x := Classical.byContradiction fun n46 => c3922 h p183 n199 n250 n249 n179 n177 n159 n79 n309 n49 n137 p302 n157 n76 n46
  c162 h p34 p46

theorem c5331 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → (¬ e180 x) → e302 x → (¬ e178 x) → e183 x → (¬ e179 x) → (¬ e159 x) → e93 x → e117 x → False :=
  fun p64 n180 p302 n178 p183 n179 n159 p93 p117 =>
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n177 : ¬ e177 x := fun p177 => c808 h p93 p177
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  c3913 h p183 n199 n75 n60 n57 n48 n45 n180 n179 n178 n177 n159 n78 n309 n137 p302 n157

theorem c5332 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e13 x) → (¬ e259 x) → (¬ e253 x) → e302 x → e151 x → e183 x → (¬ e179 x) → (¬ e159 x) → e93 x → (¬ e79 x) → e117 x → False :=
  fun n13 n259 n253 p302 p151 p183 n179 n159 p93 n79 p117 =>
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n245 : ¬ e245 x := fun p245 => c1668 h p151 p245
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n178 : ¬ e178 x := fun p178 => c1659 h p151 p178
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n189 : ¬ e189 x := fun p189 => c809 h p93 p189
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n180 : ¬ e180 x := fun p180 => c4905 h p180 n13 p151
  let n64 : ¬ e64 x := fun p64 => c5331 h p64 n180 p302 n178 p183 n179 n159 p93 p117
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n10 : ¬ e10 x := fun p10 => c2286 h p10 p151 p256
  let p37 : e37 x := Classical.byContradiction fun n37 => c5330 h p256 n37 n253 p302 n249 n245 n171 n169 p183 n179 n159 p93 n79 p117
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  c2300 h p11 p37 p302

theorem c5333 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e167 x) → (¬ e143 x) → (¬ e147 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e308 x) → e117 x → False :=
  fun n167 n143 n147 n141 n159 n153 p93 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5328 h p135 n159 n153 p93 n79 p117
  let n175 : ¬ e175 x := fun p175 => c5318 h p175 n135 n143 n159 n141 p93 n79 p117
  let n155 : ¬ e155 x := fun p155 => c5326 h p155 n175 n135 p93 n308
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n307 : ¬ e307 x := fun p307 => c821 h p93 p307
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n173 : ¬ e173 x := fun p173 => c807 h p93 p173
  let n123 : ¬ e123 x := fun p123 => c5322 h p123 p93
  let n304 : ¬ e304 x := fun p304 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let n127 : ¬ e127 x := fun p127 => c5327 h p127 p93
  let n303 : ¬ e303 x := fun p303 => c820 h p93 p303
  let n189 : ¬ e189 x := fun p189 => c809 h p93 p189
  let n177 : ¬ e177 x := fun p177 => c808 h p93 p177
  let n165 : ¬ e165 x := fun p165 => c806 h p93 p165
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n49 : ¬ e49 x := fun p49 => c388 h p49 p93
  let n319 : ¬ e319 x := fun p319 => c1142 h p117 p319
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n179 : ¬ e179 x := fun p179 => c5323 h p179 n127 n167 n175 n135 p93 n308
  let p183 : e183 x := Classical.byContradiction fun n183 => c5325 h n155 n127 n167 n183 n143 n135 n141 n159 n153 p93 n308 p117
  let p151 : e151 x := Classical.byContradiction fun n151 => c5324 h n151 n155 n127 n167 n175 n135 n159 n153 p93 n308 p117
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n259 : ¬ e259 x := fun p259 => c1608 h p145 p259
  let p13 : e13 x := Classical.byContradiction fun n13 => c5332 h n13 n259 n253 p302 p151 p183 n179 n159 p93 n79 p117
  let n250 : ¬ e250 x := fun p250 => c2341 h p13 p151 p250
  let n256 : ¬ e256 x := fun p256 => c2342 h p13 p151 p256
  let p46 : e46 x := Classical.byContradiction fun n46 => c3922 h p183 n199 n250 n249 n179 n177 n159 n79 n309 n49 n137 p302 n157 n76 n46
  let p64 : e64 x := Classical.byContradiction fun n64 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  c371 h p46 p64

theorem c5334 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e147 x) → (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e308 x) → e117 x → False :=
  fun n143 n147 n141 n159 n153 p93 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5328 h p135 n159 n153 p93 n79 p117
  let n123 : ¬ e123 x := fun p123 => c5322 h p123 p93
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n43 : ¬ e43 x := fun p43 => c305 h p43 p93
  let n42 : ¬ e42 x := fun p42 => c275 h p42 p93
  let n39 : ¬ e39 x := fun p39 => c185 h p39 p93
  let n175 : ¬ e175 x := fun p175 => c5318 h p175 n135 n143 n159 n141 p93 n79 p117
  let n155 : ¬ e155 x := fun p155 => c5326 h p155 n175 n135 p93 n308
  let p167 : e167 x := Classical.byContradiction fun n167 => c5333 h n167 n143 n147 n141 n159 n153 p93 n308 p117
  let n151 : ¬ e151 x := fun p151 => c1652 h p151 p167
  let n240 : ¬ e240 x := fun p240 => c1820 h p167 p240
  let p63 : e63 x := Classical.byContradiction fun n63 => c4752 h n123 n121 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n237 : ¬ e237 x := fun p237 => c2512 h p63 p117 p237
  c4696 h p167 n237 n153 n155 n240 n159 n151 n235 n64 p117 n79

theorem c5335 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e308 x) → e117 x → False :=
  fun p143 n159 n153 p93 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5328 h p135 n159 n153 p93 n79 p117
  let n127 : ¬ e127 x := fun p127 => c5327 h p127 p93
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n155 : ¬ e155 x := fun p155 => c1566 h p143 p155
  let n167 : ¬ e167 x := fun p167 => c1570 h p143 p167
  let n175 : ¬ e175 x := fun p175 => c1572 h p143 p175
  let n151 : ¬ e151 x := fun p151 => c3787 h p151 p143 n135 n157 n159 n308
  c5324 h n151 n155 n127 n167 n175 n135 n159 n153 p93 n308 p117

theorem c5336 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e308 x) → e117 x → False :=
  fun n141 n159 n153 p93 n308 p117 =>
  let n143 : ¬ e143 x := fun p143 => c5335 h p143 n159 n153 p93 n308 p117
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5328 h p135 n159 n153 p93 n79 p117
  let n127 : ¬ e127 x := fun p127 => c5327 h p127 p93
  let n175 : ¬ e175 x := fun p175 => c5318 h p175 n135 n143 n159 n141 p93 n79 p117
  let p147 : e147 x := Classical.byContradiction fun n147 => c5334 h n143 n147 n141 n159 n153 p93 n308 p117
  let n155 : ¬ e155 x := fun p155 => c5326 h p155 n175 n135 p93 n308
  let n167 : ¬ e167 x := fun p167 => c1622 h p147 p167
  let n183 : ¬ e183 x := fun p183 => c1624 h p147 p183
  c5325 h n155 n127 n167 n183 n143 n135 n141 n159 n153 p93 n308 p117

theorem c5337 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e183 x) → (¬ e167 x) → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e308 x) → e117 x → False :=
  fun n175 n183 n167 n159 n153 p93 n308 p117 =>
  let p141 : e141 x := Classical.byContradiction fun n141 => c5336 h n141 n159 n153 p93 n308 p117
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  let n259 : ¬ e259 x := fun p259 => c1540 h p141 p259
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n169 : ¬ e169 x := fun p169 => c1521 h p141 p169
  let n155 : ¬ e155 x := fun p155 => c1516 h p141 p155
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5328 h p135 n159 n153 p93 n79 p117
  let n127 : ¬ e127 x := fun p127 => c5327 h p127 p93
  let n123 : ¬ e123 x := fun p123 => c5322 h p123 p93
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n307 : ¬ e307 x := fun p307 => c821 h p93 p307
  let n303 : ¬ e303 x := fun p303 => c820 h p93 p303
  let n247 : ¬ e247 x := fun p247 => c815 h p93 p247
  let n189 : ¬ e189 x := fun p189 => c809 h p93 p189
  let n177 : ¬ e177 x := fun p177 => c808 h p93 p177
  let n173 : ¬ e173 x := fun p173 => c807 h p93 p173
  let n165 : ¬ e165 x := fun p165 => c806 h p93 p165
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n129 : ¬ e129 x := fun p129 => c801 h p93 p129
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n43 : ¬ e43 x := fun p43 => c305 h p43 p93
  let n40 : ¬ e40 x := fun p40 => c223 h p40 p93
  let n319 : ¬ e319 x := fun p319 => c1142 h p117 p319
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n304 : ¬ e304 x := fun p304 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let n179 : ¬ e179 x := fun p179 => c5323 h p179 n127 n167 n175 n135 p93 n308
  let p151 : e151 x := Classical.byContradiction fun n151 => c5324 h n151 n155 n127 n167 n175 n135 n159 n153 p93 n308 p117
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n64 : ¬ e64 x := fun p64 => c4885 h p64 p141 n76 n157 p151 n137 n79
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n260 : ¬ e260 x := fun p260 => c2677 h p141 p260 p302
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n10 : ¬ e10 x := fun p10 => c2286 h p10 p151 p256
  let n13 : ¬ e13 x := fun p13 => c2342 h p13 p151 p256
  let n248 : ¬ e248 x := fun p248 => c2621 h p93 p248 p256
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let p252 : e252 x := Classical.byContradiction fun n252 => c53 h n40 n173 n247 n43 n175 n248 n52 n181 n251 n55 n183 n252 n76 n197 n259 n79 n199 n260
  c2310 h p11 p141 p252

theorem c5338 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e317 x) → (¬ e193 x) → (¬ e155 x) → (¬ e159 x) → (¬ e153 x) → e93 x → e117 x → False :=
  fun p175 n317 n193 n155 n159 n153 p93 p117 =>
  let n315 : ¬ e315 x := fun p315 => c823 h p93 p315
  let n189 : ¬ e189 x := fun p189 => c809 h p93 p189
  let n319 : ¬ e319 x := fun p319 => c1142 h p117 p319
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n151 : ¬ e151 x := fun p151 => c1657 h p151 p175
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n199 : ¬ e199 x := fun p199 => c1871 h p175 p199
  let n316 : ¬ e316 x := fun p316 => c1890 h p175 p316
  let n318 : ¬ e318 x := fun p318 => c1891 h p175 p318
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c5339 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e167 x) → (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e308 x) → e117 x → False :=
  fun n167 n159 n153 p93 n308 p117 =>
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n307 : ¬ e307 x := fun p307 => c821 h p93 p307
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5328 h p135 n159 n153 p93 n79 p117
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n173 : ¬ e173 x := fun p173 => c807 h p93 p173
  let n123 : ¬ e123 x := fun p123 => c5322 h p123 p93
  let p141 : e141 x := Classical.byContradiction fun n141 => c5336 h n141 n159 n153 p93 n308 p117
  let n155 : ¬ e155 x := fun p155 => c1516 h p141 p155
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n317 : ¬ e317 x := fun p317 => c1553 h p141 p317
  let n175 : ¬ e175 x := fun p175 => c5338 h p175 n317 n193 n155 n159 n153 p93 p117
  let n304 : ¬ e304 x := fun p304 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let n127 : ¬ e127 x := fun p127 => c5327 h p127 p93
  let n303 : ¬ e303 x := fun p303 => c820 h p93 p303
  let n177 : ¬ e177 x := fun p177 => c808 h p93 p177
  let n165 : ¬ e165 x := fun p165 => c806 h p93 p165
  let n125 : ¬ e125 x := fun p125 => c800 h p93 p125
  let p151 : e151 x := Classical.byContradiction fun n151 => c5324 h n151 n155 n127 n167 n175 n135 n159 n153 p93 n308 p117
  let p183 : e183 x := Classical.byContradiction fun n183 => c5337 h n175 n183 n167 n159 n153 p93 n308 p117
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  c2672 h p141 p183 p302

theorem c5340 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e159 x) → (¬ e153 x) → e93 x → (¬ e308 x) → e117 x → False :=
  fun n159 n153 p93 n308 p117 =>
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p141 : e141 x := Classical.byContradiction fun n141 => c5336 h n141 n159 n153 p93 n308 p117
  let n155 : ¬ e155 x := fun p155 => c1516 h p141 p155
  let n237 : ¬ e237 x := fun p237 => c1535 h p141 p237
  let n240 : ¬ e240 x := fun p240 => c1537 h p141 p240
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let p167 : e167 x := Classical.byContradiction fun n167 => c5339 h n167 n159 n153 p93 n308 p117
  let n151 : ¬ e151 x := fun p151 => c1652 h p151 p167
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  let p64 : e64 x := Classical.byContradiction fun n64 => c4696 h p167 n237 n153 n155 n240 n159 n151 n235 n64 p117 n79
  c4743 h p141 n160 p64 n240 n159 n137 p117 n79

theorem c5341 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → e93 x → (¬ e308 x) → False :=
  fun p159 p93 n308 =>
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n135 : ¬ e135 x := fun p135 => c1387 h p135 p159
  let n151 : ¬ e151 x := fun p151 => c1646 h p151 p159
  c4338 h p159 n309 n137 n151 n135 n308

theorem c5342 {x : ℕ → ℤ} (h : OddEvenBad x) : e146 x → (¬ e20 x) → (¬ e18 x) → (¬ e17 x) → e135 x → (¬ e274 x) → (¬ e272 x) → (¬ e240 x) → (¬ e147 x) → (¬ e145 x) → (¬ e143 x) → (¬ e141 x) → (¬ e105 x) → (¬ e103 x) → (¬ e159 x) → (¬ e123 x) → (¬ e137 x) → (¬ e121 x) → (¬ e107 x) → (¬ e81 x) → (¬ e49 x) → (¬ e79 x) → e117 x → False :=
  fun p146 n20 n18 n17 p135 n274 n272 n240 n147 n145 n143 n141 n105 n103 n159 n123 n137 n121 n107 n81 n49 n79 p117 =>
  let n271 : ¬ e271 x := fun p271 => c2654 h p117 p135 p271
  let n261 : ¬ e261 x := fun p261 => c1420 h p135 p261
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n101 : ¬ e101 x := fun p101 => c923 h p101 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n233 : ¬ e233 x := fun p233 => c1615 h p146 p233
  let n273 : ¬ e273 x := fun p273 => c1617 h p146 p273
  let p46 : e46 x := Classical.byContradiction fun n46 => c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147
  let n262 : ¬ e262 x := fun p262 => c2497 h p46 p135 p262
  let p83 : e83 x := Classical.byContradiction fun n83 => c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274
  let n19 : ¬ e19 x := fun p19 => c2385 h p19 p83 p117
  let n16 : ¬ e16 x := fun p16 => c2357 h p16 p46 p83
  c6 h n16 n17 n18 n19 n20

theorem c5343 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e37 x) → (¬ e226 x) → (¬ e206 x) → (¬ e205 x) → (¬ e64 x) → (¬ e46 x) → (¬ e34 x) → (¬ e236 x) → (¬ e230 x) → (¬ e229 x) → (¬ e225 x) → (¬ e210 x) → (¬ e151 x) → (¬ e235 x) → (¬ e216 x) → (¬ e215 x) → (¬ e209 x) → (¬ e137 x) → (¬ e129 x) → (¬ e111 x) → (¬ e109 x) → (¬ e99 x) → (¬ e97 x) → (¬ e89 x) → (¬ e49 x) → False :=
  fun n37 n226 n206 n205 n64 n46 n34 n236 n230 n229 n225 n210 n151 n235 n216 n215 n209 n137 n129 n111 n109 n99 n97 n89 n49 =>
  let p91 : e91 x := Classical.byContradiction fun n91 => c3036 h n205 n206 n215 n34 n210 n89 n37 n97 n46 n49 n91 n99 n209 n109 n64 n111 n216
  let p131 : e131 x := Classical.byContradiction fun n131 => c3628 h n34 n226 n235 n64 n225 n229 n129 n137 n131 n46 n230 n37 n49 n151 n236
  c786 h p91 p131

theorem c5344 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → e153 x → (¬ e159 x) → (¬ e123 x) → (¬ e216 x) → (¬ e215 x) → (¬ e209 x) → (¬ e137 x) → (¬ e129 x) → (¬ e121 x) → (¬ e111 x) → (¬ e109 x) → (¬ e107 x) → (¬ e99 x) → (¬ e97 x) → (¬ e89 x) → (¬ e81 x) → (¬ e66 x) → (¬ e49 x) → (¬ e44 x) → (¬ e43 x) → (¬ e42 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → e117 x → False :=
  fun p135 p153 n159 n123 n216 n215 n209 n137 n129 n121 n111 n109 n107 n99 n97 n89 n81 n66 n49 n44 n43 n42 n40 n39 n79 p117 =>
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n68 : ¬ e68 x := fun p68 => c603 h p68 p135
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n210 : ¬ e210 x := fun p210 => c1402 h p135 p210
  let n225 : ¬ e225 x := fun p225 => c1410 h p135 p225
  let n229 : ¬ e229 x := fun p229 => c1411 h p135 p229
  let n230 : ¬ e230 x := fun p230 => c1412 h p135 p230
  let n234 : ¬ e234 x := fun p234 => c1414 h p135 p234
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n17 : ¬ e17 x := fun p17 => c2367 h p17 p135 p153
  let n18 : ¬ e18 x := fun p18 => c2376 h p18 p135 p153
  let n20 : ¬ e20 x := fun p20 => c2397 h p20 p135 p153
  let n146 : ¬ e146 x := fun p146 => c5342 h p146 n20 n18 n17 p135 n274 n272 n240 n147 n145 n143 n141 n105 n103 n159 n123 n137 n121 n107 n81 n49 n79 p117
  let p45 : e45 x := Classical.byContradiction fun n45 => c3357 h p135 n48 n45 n146 n159 n75 p153
  let n34 : ¬ e34 x := fun p34 => c161 h p34 p45
  let n46 : ¬ e46 x := fun p46 => c361 h p45 p46
  let n63 : ¬ e63 x := fun p63 => c362 h p45 p63
  let n64 : ¬ e64 x := fun p64 => c363 h p45 p64
  let n65 : ¬ e65 x := fun p65 => c364 h p45 p65
  let n205 : ¬ e205 x := fun p205 => c368 h p45 p205
  let n206 : ¬ e206 x := fun p206 => c2488 h p45 p135 p206
  let n226 : ¬ e226 x := fun p226 => c2489 h p45 p135 p226
  let p233 : e233 x := Classical.byContradiction fun n233 => c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147
  let n27 : ¬ e27 x := fun p27 => c2417 h p27 p153 p233
  let n28 : ¬ e28 x := fun p28 => c2421 h p28 p153 p233
  let n30 : ¬ e30 x := fun p30 => c2433 h p30 p153 p233
  let n31 : ¬ e31 x := fun p31 => c2437 h p31 p153 p233
  let n32 : ¬ e32 x := fun p32 => c2440 h p32 p153 p233
  let p37 : e37 x := Classical.byContradiction fun n37 => c5343 h n37 n226 n206 n205 n64 n46 n34 n236 n230 n229 n225 n210 n151 n235 n216 n215 n209 n137 n129 n111 n109 n99 n97 n89 n49
  let n29 : ¬ e29 x := fun p29 => c127 h p29 p37
  let n41 : ¬ e41 x := fun p41 => c2443 h p37 p41 p45
  c3019 h n29 n65 n66 n68 n30 n27 n31 n32 n39 n40 n41 n42 n43 n28 n64 n63 n44

theorem c5345 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e308 x) → e117 x → False :=
  fun p93 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n39 : ¬ e39 x := fun p39 => c185 h p39 p93
  let n40 : ¬ e40 x := fun p40 => c223 h p40 p93
  let n42 : ¬ e42 x := fun p42 => c275 h p42 p93
  let n43 : ¬ e43 x := fun p43 => c305 h p43 p93
  let n44 : ¬ e44 x := fun p44 => c335 h p44 p93
  let n49 : ¬ e49 x := fun p49 => c388 h p49 p93
  let n66 : ¬ e66 x := fun p66 => c565 h p66 p93
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n89 : ¬ e89 x := fun p89 => c780 h p89 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n107 : ¬ e107 x := fun p107 => c793 h p93 p107
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n111 : ¬ e111 x := fun p111 => c796 h p93 p111
  let n121 : ¬ e121 x := fun p121 => c799 h p93 p121
  let n129 : ¬ e129 x := fun p129 => c801 h p93 p129
  let n137 : ¬ e137 x := fun p137 => c803 h p93 p137
  let n173 : ¬ e173 x := fun p173 => c807 h p93 p173
  let n209 : ¬ e209 x := fun p209 => c810 h p93 p209
  let n215 : ¬ e215 x := fun p215 => c811 h p93 p215
  let n216 : ¬ e216 x := fun p216 => c812 h p93 p216
  let n227 : ¬ e227 x := fun p227 => c814 h p93 p227
  let n303 : ¬ e303 x := fun p303 => c820 h p93 p303
  let n307 : ¬ e307 x := fun p307 => c821 h p93 p307
  let n309 : ¬ e309 x := fun p309 => c822 h p93 p309
  let n123 : ¬ e123 x := fun p123 => c5322 h p123 p93
  let n127 : ¬ e127 x := fun p127 => c5327 h p127 p93
  let n159 : ¬ e159 x := fun p159 => c5341 h p159 p93 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5340 h n159 n153 p93 n308 p117
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n135 : ¬ e135 x := fun p135 => c5344 h p135 p153 n159 n123 n216 n215 n209 n137 n129 n121 n111 n109 n107 n99 n97 n89 n81 n66 n49 n44 n43 n42 n40 n39 n79 p117
  let n151 : ¬ e151 x := fun p151 => c4887 h p153 n157 p151 n135 n308
  let n175 : ¬ e175 x := fun p175 => c5318 h p175 n135 n143 n159 n141 p93 n79 p117
  let p63 : e63 x := Classical.byContradiction fun n63 => c4752 h n123 n121 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n304 : ¬ e304 x := fun p304 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let p134 : e134 x := Classical.byContradiction fun n134 => c4515 h n123 n304 n121 n40 n39 n173 n307 n303 n227 n134 n43 n309 n175 p153 n75 n137 n151 n135 n308 n76 n157 n42
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let p41 : e41 x := Classical.byContradiction fun n41 => c4819 h n304 n127 n41 n121 n40 n307 p153 n175 n123 n75 n76 n157 n240 n43 n151 n64 n42 n137 n135 n309 n308
  c260 h p41 p134

theorem c5346 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e159 x) → (¬ e153 x) → (¬ e79 x) → e117 x → False :=
  fun p135 n159 n153 n79 p117 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n48 : ¬ e48 x := fun p48 => c385 h p48 p135
  let n66 : ¬ e66 x := fun p66 => c570 h p66 p135
  let n137 : ¬ e137 x := fun p137 => c1373 h p135 p137
  let n138 : ¬ e138 x := fun p138 => c1374 h p135 p138
  let n140 : ¬ e140 x := fun p140 => c1376 h p135 p140
  let n147 : ¬ e147 x := fun p147 => c1379 h p135 p147
  let n148 : ¬ e148 x := fun p148 => c1380 h p135 p148
  let n150 : ¬ e150 x := fun p150 => c1382 h p135 p150
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n152 : ¬ e152 x := fun p152 => c1384 h p135 p152
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n156 : ¬ e156 x := fun p156 => c1386 h p135 p156
  let n160 : ¬ e160 x := fun p160 => c1388 h p135 p160
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n63 : ¬ e63 x := fun p63 => c5312 h p63 p135 n155 n159 n153 n79 p117
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n145 : ¬ e145 x := fun p145 => c1595 h p145 p154
  let n146 : ¬ e146 x := fun p146 => c1613 h p146 p154
  let n237 : ¬ e237 x := fun p237 => c1721 h p154 p237
  let p45 : e45 x := Classical.byContradiction fun n45 => c3625 h n146 n138 n147 n158 n140 n60 n137 n48 n57 n145 n148 n75 n157 n45 n78 n159 n160
  let p64 : e64 x := Classical.byContradiction fun n64 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c363 h p45 p64

theorem c5347 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → (¬ e316 x) → (¬ e307 x) → (¬ e173 x) → (¬ e304 x) → (¬ e64 x) → (¬ e303 x) → (¬ e309 x) → (¬ e175 x) → (¬ e155 x) → (¬ e151 x) → (¬ e137 x) → (¬ e159 x) → (¬ e153 x) → (¬ e308 x) → e117 x → False :=
  fun p63 n316 n307 n173 n304 n64 n303 n309 n175 n155 n151 n137 n159 n153 n308 p117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n135 : ¬ e135 x := fun p135 => c5346 h p135 n159 n153 n79 p117
  let n315 : ¬ e315 x := fun p315 => c550 h p63 p315
  let n237 : ¬ e237 x := fun p237 => c2512 h p63 p117 p237
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  c4717 h n237 n304 n155 n316 n173 n153 n235 n175 n307 n303 n64 n240 n315 n159 n151 n135 p117 n308


end Erdos789.Ten
