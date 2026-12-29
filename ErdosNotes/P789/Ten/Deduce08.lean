import ErdosNotes.P789.Ten.Deduce07

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c4507 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e159 x) → (¬ e240 x) → (¬ e239 x) → (¬ e147 x) → (¬ e145 x) → (¬ e61 x) → (¬ e58 x) → (¬ e137 x) → (¬ e46 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → False :=
  fun p309 n159 n240 n239 n147 n145 n61 n58 n137 n46 n79 n76 n157 =>
  let n233 : ¬ e233 x := fun p233 => c2122 h p233 p309
  c4479 h p309 n137 n233 n159 n240 n239 n147 n145 n61 n58 n46 n79 n76 n157

theorem c4508 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e41 x) → e153 x → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n309 : ¬ e309 x := fun p309 => c4507 h p309 n159 n240 n239 n147 n145 n61 n58 n137 n46 n79 n76 n157
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n80 : ¬ e80 x := fun p80 => c751 h p80 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n173 : ¬ e173 x := fun p173 => c4506 h p173 n43 n41 n159 n259 n257 n255 n240 n239 n232 n197 n193 n189 n160 n158 n144 n143 n141 n80 n78 n73 n70 n56 n55 n54 n52 n75 n135 n79 n76 n157 n42
  c4505 h n173 n309 n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42

theorem c4510 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e125 x) → (¬ e142 x) → (¬ e167 x) → (¬ e191 x) → (¬ e316 x) → (¬ e304 x) → (¬ e173 x) → (¬ e307 x) → (¬ e303 x) → (¬ e134 x) → (¬ e175 x) → (¬ e159 x) → (¬ e315 x) → (¬ e189 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e78 x) → (¬ e54 x) → (¬ e75 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun n127 n125 n142 n167 n191 n316 n304 n173 n307 n303 n134 n175 n159 n315 n189 n160 n158 n144 n143 n141 n78 n54 n75 n151 n135 n308 n157 n42 =>
  let n39 : ¬ e39 x := fun p39 => c4424 h p39 n173 n304 n316 n191 n189 n127 n167 n175 n315 n307 n303 n151 n135 n308
  let p165 : e165 x := Classical.byContradiction fun n165 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let p136 : e136 x := Classical.byContradiction fun n136 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  c1434 h p136 p165

theorem c4511 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e304 x) → (¬ e121 x) → (¬ e40 x) → (¬ e64 x) → (¬ e173 x) → (¬ e307 x) → (¬ e303 x) → (¬ e227 x) → (¬ e134 x) → (¬ e43 x) → (¬ e309 x) → (¬ e175 x) → e153 x → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n123 n304 n121 n40 n64 n173 n307 n303 n227 n134 n43 n309 n175 p153 n75 n137 n151 n135 n308 n76 n157 n63 n42 =>
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n228 : ¬ e228 x := fun p228 => c4451 h p228 n123 n304 n173 n309 n175 n307 n137 p153 n303 n121 n151 n135 n308
  let n167 : ¬ e167 x := fun p167 => c4455 h p167 n191 n64 p153 n79 n76
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let p231 : e231 x := Classical.byContradiction fun n231 => c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227
  let n125 : ¬ e125 x := fun p125 => c2663 h p125 p153 p231
  let p127 : e127 x := Classical.byContradiction fun n127 => c4510 h n127 n125 n142 n167 n191 n316 n304 n173 n307 n303 n134 n175 n159 n315 n189 n160 n158 n144 n143 n141 n78 n54 n75 n151 n135 n308 n157 n42
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n136 : ¬ e136 x := fun p136 => c1276 h p127 p136
  let n39 : ¬ e39 x := fun p39 => c4236 h p127 p39 n111 n63
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4512 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e40 x) → (¬ e64 x) → (¬ e134 x) → (¬ e43 x) → (¬ e119 x) → (¬ e159 x) → (¬ e280 x) → (¬ e279 x) → (¬ e272 x) → (¬ e240 x) → (¬ e239 x) → (¬ e235 x) → (¬ e232 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p123 n40 n64 n134 n43 n119 n159 n280 n279 n272 n240 n239 n235 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n137 n151 n135 n46 n79 n76 n157 n117 n42 =>
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n268 : ¬ e268 x := fun p268 => c1238 h p123 p268
  let p231 : e231 x := Classical.byContradiction fun n231 => c4472 h p123 n64 n75 n137 n231 n159 n240 n239 n235 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n151 n135 n46 n79 n76 n157 n42
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let n267 : ¬ e267 x := fun p267 => c2115 h p231 p267
  let n271 : ¬ e271 x := fun p271 => c2116 h p231 p271
  let p39 : e39 x := Classical.byContradiction fun n39 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let p93 : e93 x := Classical.byContradiction fun n93 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c185 h p39 p93

theorem c4513 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e64 x) → (¬ e173 x) → (¬ e43 x) → e153 x → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n40 n64 n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42 =>
  let p41 : e41 x := Classical.byContradiction fun n41 => c4508 h n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n227 : ¬ e227 x := fun p227 => c264 h p41 p227
  let n207 : ¬ e207 x := fun p207 => c262 h p41 p207
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n74 : ¬ e74 x := fun p74 => c256 h p41 p74
  let n68 : ¬ e68 x := fun p68 => c254 h p41 p68
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n309 : ¬ e309 x := fun p309 => c4507 h p309 n159 n240 n239 n147 n145 n61 n58 n137 n46 n79 n76 n157
  let n119 : ¬ e119 x := fun p119 => c3700 h p119 p153 n135 n308
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n175 : ¬ e175 x := fun p175 => c4480 h p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n220 : ¬ e220 x := fun p220 => c1704 h p153 p220
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n80 : ¬ e80 x := fun p80 => c751 h p80 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n121 : ¬ e121 x := fun p121 => c4499 h p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42
  let n123 : ¬ e123 x := fun p123 => c4512 h p123 n40 n64 n134 n43 n119 n159 n280 n279 n272 n240 n239 n235 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n137 n151 n135 n46 n79 n76 n157 n117 n42
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c4511 h n123 n304 n121 n40 n64 n173 n307 n303 n227 n134 n43 n309 n175 p153 n75 n137 n151 n135 n308 n76 n157 n63 n42
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n208 : ¬ e208 x := fun p208 => c3604 h p304 n309 n307 p208 n123 n308
  let n93 : ¬ e93 x := fun p93 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let n95 : ¬ e95 x := fun p95 => c4485 h p95 n302 n163 n161 n191 p153 n151 n135
  let n77 : ¬ e77 x := fun p77 => c4474 h n95 p304 n173 n123 p77 n309 n175 n307 n75 n137 n220 n212 n120 n104 n103 n101 n78 n55 n54 n52 n119 n43 n121 n135 n308 n76 n117 n42
  let p71 : e71 x := Classical.byContradiction fun n71 => c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79
  let n118 : ¬ e118 x := fun p118 => c638 h p71 p118
  let n219 : ¬ e219 x := fun p219 => c640 h p71 p219
  let p102 : e102 x := Classical.byContradiction fun n102 => c4427 h p304 n173 n123 n121 n95 n93 n175 n119 n137 n118 n102 n309 n307 n94 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42
  let p211 : e211 x := Classical.byContradiction fun n211 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  c955 h p102 p211

theorem c4514 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e173 x) → (¬ e43 x) → e153 x → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n64 n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42 =>
  let p41 : e41 x := Classical.byContradiction fun n41 => c4508 h n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n309 : ¬ e309 x := fun p309 => c4507 h p309 n159 n240 n239 n147 n145 n61 n58 n137 n46 n79 n76 n157
  let n119 : ¬ e119 x := fun p119 => c3700 h p119 p153 n135 n308
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n175 : ¬ e175 x := fun p175 => c4480 h p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let p40 : e40 x := Classical.byContradiction fun n40 => c4513 h n40 n64 n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n121 : ¬ e121 x := fun p121 => c227 h p40 p121
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let n165 : ¬ e165 x := fun p165 => c233 h p40 p165
  let n177 : ¬ e177 x := fun p177 => c235 h p40 p177
  let n123 : ¬ e123 x := fun p123 => c4464 h p40 p123 n64 n137 n235 n151 n46
  let n127 : ¬ e127 x := fun p127 => c4502 h p127 p40 n64 n235 n137 n151 n46
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n167 : ¬ e167 x := fun p167 => c4455 h p167 n191 n64 p153 n79 n76
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n179 : ¬ e179 x := fun p179 => c2458 h p40 p179 p304
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4515 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e304 x) → (¬ e121 x) → (¬ e40 x) → (¬ e39 x) → (¬ e173 x) → (¬ e307 x) → (¬ e303 x) → (¬ e227 x) → (¬ e134 x) → (¬ e43 x) → (¬ e309 x) → (¬ e175 x) → e153 x → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun n123 n304 n121 n40 n39 n173 n307 n303 n227 n134 n43 n309 n175 p153 n75 n137 n151 n135 n308 n76 n157 n42 =>
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n228 : ¬ e228 x := fun p228 => c4451 h p228 n123 n304 n173 n309 n175 n307 n137 p153 n303 n121 n151 n135 n308
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let p231 : e231 x := Classical.byContradiction fun n231 => c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227
  let p136 : e136 x := Classical.byContradiction fun n136 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let n125 : ¬ e125 x := fun p125 => c2663 h p125 p153 p231
  let n127 : ¬ e127 x := fun p127 => c1276 h p127 p136
  let n167 : ¬ e167 x := fun p167 => c1435 h p136 p167
  c4510 h n127 n125 n142 n167 n191 n316 n304 n173 n307 n303 n134 n175 n159 n315 n189 n160 n158 n144 n143 n141 n78 n54 n75 n151 n135 n308 n157 n42

theorem c4516 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → e64 x → (¬ e134 x) → (¬ e43 x) → (¬ e159 x) → (¬ e240 x) → (¬ e239 x) → (¬ e232 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e78 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e75 x) → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p123 p64 n134 n43 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n75 n135 n79 n76 n157 n42 =>
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let p142 : e142 x := Classical.byContradiction fun n142 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76

theorem c4517 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e43 x) → e153 x → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42 =>
  let p41 : e41 x := Classical.byContradiction fun n41 => c4508 h n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n227 : ¬ e227 x := fun p227 => c264 h p41 p227
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n309 : ¬ e309 x := fun p309 => c4507 h p309 n159 n240 n239 n147 n145 n61 n58 n137 n46 n79 n76 n157
  let n119 : ¬ e119 x := fun p119 => c3700 h p119 p153 n135 n308
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n175 : ¬ e175 x := fun p175 => c4480 h p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n194 : ¬ e194 x := fun p194 => c1700 h p153 p194
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n72 : ¬ e72 x := fun p72 => c651 h p72 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let p64 : e64 x := Classical.byContradiction fun n64 => c4514 h n64 n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n190 : ¬ e190 x := fun p190 => c562 h p64 p190
  let n121 : ¬ e121 x := fun p121 => c4499 h p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42
  let n123 : ¬ e123 x := fun p123 => c4516 h p123 p64 n134 n43 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n75 n135 n79 n76 n157 n42
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c4515 h n123 n304 n121 n40 n39 n173 n307 n303 n227 n134 n43 n309 n175 p153 n75 n137 n151 n135 n308 n76 n157 n42
  let n199 : ¬ e199 x := fun p199 => c2706 h p153 p199 p304
  let p179 : e179 x := Classical.byContradiction fun n179 => c4010 h p304 n179 n240 n173 n158 n75 n175 p64 n159 n137 n79 n123 n43 n157 n135 n309 n307 n134 n40 n39 n121 n308 n76 n42
  let n192 : ¬ e192 x := fun p192 => c1916 h p179 p192
  let n195 : ¬ e195 x := fun p195 => c1917 h p179 p195
  let n196 : ¬ e196 x := fun p196 => c1918 h p179 p196
  let n200 : ¬ e200 x := fun p200 => c1920 h p179 p200
  c35 h n63 n189 n190 n66 n191 n192 n69 n193 n194 n72 n195 n196 n75 n197 n198 n78 n199 n200

theorem c4520 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e40 x) → (¬ e43 x) → (¬ e268 x) → (¬ e228 x) → (¬ e119 x) → (¬ e159 x) → (¬ e280 x) → (¬ e272 x) → (¬ e240 x) → (¬ e232 x) → (¬ e220 x) → (¬ e212 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e55 x) → (¬ e52 x) → e75 x → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p127 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117 =>
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n208 : ¬ e208 x := fun p208 => c1287 h p127 p208
  c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c4521 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e304 x) → (¬ e127 x) → (¬ e123 x) → (¬ e64 x) → (¬ e43 x) → (¬ e309 x) → e153 x → e75 x → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n121 n304 n127 n123 n64 n43 n309 p153 p75 n137 n151 n135 n308 n76 n157 n117 =>
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n119 : ¬ e119 x := fun p119 => c3700 h p119 p153 n135 n308
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c690 h p75 p259
  let n299 : ¬ e299 x := fun p299 => c692 h p75 p299
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n175 : ¬ e175 x := fun p175 => c4480 h p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n268 : ¬ e268 x := fun p268 => c2557 h p75 p153 p268
  let n307 : ¬ e307 x := fun p307 => c4487 h p307 n268 n159 n280 n279 n272 n143 n141 n103 n101 n119 n135 n157 n117
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n173 : ¬ e173 x := fun p173 => c4488 h p173 p75 n159 n55 n52 n119 n43 n135 n79 n76 n157 n117
  let n303 : ¬ e303 x := fun p303 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let n228 : ¬ e228 x := fun p228 => c2556 h p75 p153 p228
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n220 : ¬ e220 x := fun p220 => c1704 h p153 p220
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n167 : ¬ e167 x := fun p167 => c4455 h p167 n191 n64 p153 n79 n76
  c4482 h n127 n167 n117 n191 n316 n304 n307 n173 n268 n228 p75 n175 n159 n315 n280 n272 n240 n232 n220 n212 n189 n143 n141 n103 n101 n55 n52 n119 n43 n303 n151 n135 n308 n76 n157

theorem c4522 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e40 x) → (¬ e43 x) → (¬ e268 x) → (¬ e228 x) → (¬ e119 x) → (¬ e159 x) → (¬ e280 x) → (¬ e272 x) → (¬ e240 x) → (¬ e232 x) → (¬ e220 x) → (¬ e212 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e55 x) → (¬ e52 x) → e75 x → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p121 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117 =>
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  let n208 : ¬ e208 x := fun p208 => c1202 h p121 p208
  c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c4523 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e123 x) → (¬ e64 x) → (¬ e43 x) → (¬ e309 x) → e153 x → e75 x → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n40 n123 n64 n43 n309 p153 p75 n137 n151 n135 n308 n76 n157 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n119 : ¬ e119 x := fun p119 => c3700 h p119 p153 n135 n308
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n173 : ¬ e173 x := fun p173 => c4488 h p173 p75 n159 n55 n52 n119 n43 n135 n79 n76 n157 n117
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n268 : ¬ e268 x := fun p268 => c2557 h p75 p153 p268
  let n307 : ¬ e307 x := fun p307 => c4487 h p307 n268 n159 n280 n279 n272 n143 n141 n103 n101 n119 n135 n157 n117
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c690 h p75 p259
  let n299 : ¬ e299 x := fun p299 => c692 h p75 p299
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n175 : ¬ e175 x := fun p175 => c4480 h p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117
  let n228 : ¬ e228 x := fun p228 => c2556 h p75 p153 p228
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n220 : ¬ e220 x := fun p220 => c1704 h p153 p220
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n127 : ¬ e127 x := fun p127 => c4520 h p127 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117
  let n121 : ¬ e121 x := fun p121 => c4522 h p121 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c4521 h n121 n304 n127 n123 n64 n43 n309 p153 p75 n137 n151 n135 n308 n76 n157 n117
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n208 : ¬ e208 x := fun p208 => c3604 h p304 n309 n307 p208 n123 n308
  let n95 : ¬ e95 x := fun p95 => c3698 h p95 n161 n302 n163 n127 n151 n191 n135 p153
  c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c4524 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e43 x) → e153 x → e75 x → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n64 n43 p153 p75 n137 n151 n135 n46 n308 n76 n157 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n119 : ¬ e119 x := fun p119 => c3700 h p119 p153 n135 n308
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n173 : ¬ e173 x := fun p173 => c4488 h p173 p75 n159 n55 n52 n119 n43 n135 n79 n76 n157 n117
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n268 : ¬ e268 x := fun p268 => c2557 h p75 p153 p268
  let n307 : ¬ e307 x := fun p307 => c4487 h p307 n268 n159 n280 n279 n272 n143 n141 n103 n101 n119 n135 n157 n117
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n309 : ¬ e309 x := fun p309 => c4507 h p309 n159 n240 n239 n147 n145 n61 n58 n137 n46 n79 n76 n157
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c690 h p75 p259
  let n299 : ¬ e299 x := fun p299 => c692 h p75 p299
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n175 : ¬ e175 x := fun p175 => c4480 h p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117
  let n228 : ¬ e228 x := fun p228 => c2556 h p75 p153 p228
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n220 : ¬ e220 x := fun p220 => c1704 h p153 p220
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n123 : ¬ e123 x := fun p123 => c4484 h p123 n64 n268 n228 p75 n137 n159 n280 n272 n240 n235 n232 n220 n212 n143 n141 n103 n101 n55 n52 n119 n43 n151 n135 n46 n79 n76 n157 n117
  let p40 : e40 x := Classical.byContradiction fun n40 => c4523 h n40 n123 n64 n43 n309 p153 p75 n137 n151 n135 n308 n76 n157 n117
  let n121 : ¬ e121 x := fun p121 => c227 h p40 p121
  let n177 : ¬ e177 x := fun p177 => c235 h p40 p177
  let n127 : ¬ e127 x := fun p127 => c4502 h p127 p40 n64 n235 n137 n151 n46
  let p304 : e304 x := Classical.byContradiction fun n304 => c4521 h n121 n304 n127 n123 n64 n43 n309 p153 p75 n137 n151 n135 n308 n76 n157 n117
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  c2458 h p40 p179 p304

theorem c4525 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e40 x) → (¬ e43 x) → (¬ e268 x) → (¬ e228 x) → (¬ e119 x) → (¬ e159 x) → (¬ e280 x) → (¬ e272 x) → (¬ e240 x) → (¬ e232 x) → (¬ e220 x) → (¬ e212 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e55 x) → (¬ e52 x) → e75 x → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p167 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117 =>
  let n95 : ¬ e95 x := fun p95 => c862 h p95 p167
  let n208 : ¬ e208 x := fun p208 => c1816 h p167 p208
  c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c4527 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e40 x) → (¬ e43 x) → (¬ e268 x) → (¬ e228 x) → (¬ e119 x) → (¬ e159 x) → (¬ e280 x) → (¬ e272 x) → (¬ e240 x) → (¬ e232 x) → (¬ e220 x) → (¬ e212 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e55 x) → (¬ e52 x) → e75 x → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p123 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117 =>
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c4534 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e41 x) → (¬ e191 x) → (¬ e127 x) → (¬ e189 x) → (¬ e80 x) → (¬ e78 x) → (¬ e77 x) → (¬ e56 x) → (¬ e54 x) → (¬ e53 x) → (¬ e316 x) → (¬ e307 x) → (¬ e304 x) → (¬ e173 x) → (¬ e52 x) → (¬ e55 x) → (¬ e175 x) → (¬ e315 x) → (¬ e75 x) → (¬ e151 x) → (¬ e43 x) → (¬ e303 x) → (¬ e135 x) → (¬ e40 x) → (¬ e39 x) → (¬ e308 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun n41 n191 n127 n189 n80 n78 n77 n56 n54 n53 n316 n307 n304 n173 n52 n55 n175 n315 n75 n151 n43 n303 n135 n40 n39 n308 n76 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p44 : e44 x := Classical.byContradiction fun n44 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p167 : e167 x := Classical.byContradiction fun n167 => c4456 h n53 n127 n167 n191 n316 n304 n173 n77 n175 n307 n75 n41 n315 n189 n80 n78 n56 n55 n54 n52 n43 n303 n151 n135 n308 n76 n42
  c349 h p44 p167

theorem c4540 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e52 x) → (¬ e55 x) → (¬ e240 x) → (¬ e159 x) → (¬ e75 x) → (¬ e119 x) → (¬ e151 x) → (¬ e43 x) → (¬ e153 x) → (¬ e235 x) → (¬ e64 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p123 n52 n55 n240 n159 n75 n119 n151 n43 n153 n235 n64 n40 n39 n79 n76 n157 n117 n63 n42 =>
  let n44 : ¬ e44 x := fun p44 => c341 h p44 p123
  let n54 : ¬ e54 x := fun p54 => c447 h p54 p123
  let n73 : ¬ e73 x := fun p73 => c657 h p73 p123
  let n78 : ¬ e78 x := fun p78 => c709 h p78 p123
  let n80 : ¬ e80 x := fun p80 => c747 h p80 p123
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  let n115 : ¬ e115 x := fun p115 => c1112 h p115 p123
  let n155 : ¬ e155 x := fun p155 => c1221 h p123 p155
  let n236 : ¬ e236 x := fun p236 => c1234 h p123 p236
  let n238 : ¬ e238 x := fun p238 => c1235 h p123 p238
  let n70 : ¬ e70 x := fun p70 => c4203 h p123 p70 n111 n115 n119 n151 n157 n117 n153
  let p239 : e239 x := Classical.byContradiction fun n239 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n41 : ¬ e41 x := fun p41 => c4030 h p239 p123 n157 p41 n153 n63
  c4140 h p239 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42

theorem c4541 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → e239 x → e304 x → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e137 x) → (¬ e75 x) → (¬ e119 x) → (¬ e151 x) → (¬ e43 x) → (¬ e121 x) → (¬ e135 x) → (¬ e309 x) → (¬ e39 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun n307 p239 p304 n173 n123 n175 n137 n75 n119 n151 n43 n121 n135 n309 n39 n308 n76 n117 n42 =>
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p41 : e41 x := Classical.byContradiction fun n41 => c4253 h p239 p304 n123 n173 n121 n39 n307 n43 n78 n175 n309 n137 n75 n41 n135 n79 n308 n76 n42
  let n191 : ¬ e191 x := fun p191 => c4154 h p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  c4373 h p304 n191 n173 n123 p239 n175 n119 n137 n309 n307 n94 n151 n135 n308 n117 n42

theorem c4556 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e240 x) → (¬ e159 x) → (¬ e239 x) → (¬ e119 x) → (¬ e151 x) → (¬ e153 x) → (¬ e235 x) → (¬ e64 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p123 n240 n159 n239 n119 n151 n153 n235 n64 n79 n76 n157 n117 =>
  let n73 : ¬ e73 x := fun p73 => c657 h p73 p123
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  let n115 : ¬ e115 x := fun p115 => c1112 h p115 p123
  let n155 : ¬ e155 x := fun p155 => c1221 h p123 p155
  let n236 : ¬ e236 x := fun p236 => c1234 h p123 p236
  let n238 : ¬ e238 x := fun p238 => c1235 h p123 p238
  let n70 : ¬ e70 x := fun p70 => c4203 h p123 p70 n111 n115 n119 n151 n157 n117 n153
  c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153

theorem c4562 {x : ℕ → ℤ} (h : OddEvenBad x) : e238 x → (¬ e316 x) → (¬ e304 x) → (¬ e70 x) → (¬ e155 x) → (¬ e239 x) → (¬ e175 x) → (¬ e315 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p238 n316 n304 n70 n155 n239 n175 n315 n159 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n125 : ¬ e125 x := fun p125 => c3936 h p125 n155 n239 n79 n159 n151 n235 n109 n64 n157 n76 n117 n153
  let n127 : ¬ e127 x := fun p127 => c1294 h p127 p238
  let n303 : ¬ e303 x := fun p303 => c2134 h p238 p303
  c4232 h n239 n155 n153 n315 n304 n117 n79 n127 n159 n175 n151 n309 n235 n70 n125 n316 n109 n64 n157 n135 n303 n308 n76

theorem c4563 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e316 x) → (¬ e73 x) → (¬ e304 x) → (¬ e70 x) → (¬ e155 x) → (¬ e239 x) → (¬ e119 x) → (¬ e175 x) → (¬ e315 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n316 n73 n304 n70 n155 n239 n119 n175 n315 n240 n159 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n125 : ¬ e125 x := fun p125 => c3936 h p125 n155 n239 n79 n159 n151 n235 n109 n64 n157 n76 n117 n153
  let n238 : ¬ e238 x := fun p238 => c4562 h p238 n316 n304 n70 n155 n239 n175 n315 n159 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117
  let p236 : e236 x := Classical.byContradiction fun n236 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  let n127 : ¬ e127 x := fun p127 => c1293 h p127 p236
  let n303 : ¬ e303 x := fun p303 => c2125 h p236 p303
  c4232 h n239 n155 n153 n315 n304 n117 n79 n127 n159 n175 n151 n309 n235 n70 n125 n316 n109 n64 n157 n135 n303 n308 n76

theorem c4564 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e73 x) → (¬ e304 x) → (¬ e70 x) → (¬ e307 x) → (¬ e155 x) → (¬ e239 x) → (¬ e119 x) → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e315 x) → (¬ e240 x) → (¬ e137 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n73 n304 n70 n307 n155 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p316 : e316 x := Classical.byContradiction fun n316 => c4563 h n316 n73 n304 n70 n155 n239 n119 n175 n315 n240 n159 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117
  let p121 : e121 x := Classical.byContradiction fun n121 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n236 : ¬ e236 x := fun p236 => c1204 h p121 p236
  let n238 : ¬ e238 x := fun p238 => c1205 h p121 p238
  c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153

theorem c4565 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e70 x) → (¬ e307 x) → (¬ e155 x) → (¬ e239 x) → (¬ e119 x) → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e315 x) → (¬ e240 x) → (¬ e137 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n304 n70 n307 n155 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n125 : ¬ e125 x := fun p125 => c3936 h p125 n155 n239 n79 n159 n151 n235 n109 n64 n157 n76 n117 n153
  let p73 : e73 x := Classical.byContradiction fun n73 => c4564 h n73 n304 n70 n307 n155 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117
  let n121 : ¬ e121 x := fun p121 => c656 h p73 p121
  let n127 : ¬ e127 x := fun p127 => c659 h p73 p127
  let n303 : ¬ e303 x := fun p303 => c675 h p73 p303
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  c4232 h n239 n155 n153 n315 n304 n117 n79 n127 n159 n175 n151 n309 n235 n70 n125 n316 n109 n64 n157 n135 n303 n308 n76

theorem c4566 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → (¬ e73 x) → (¬ e70 x) → (¬ e155 x) → (¬ e239 x) → (¬ e119 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e235 x) → (¬ e64 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p179 n73 n70 n155 n239 n119 n240 n159 n151 n153 n235 n64 n79 n76 n157 n117 =>
  let n236 : ¬ e236 x := fun p236 => c1921 h p179 p236
  let n238 : ¬ e238 x := fun p238 => c1922 h p179 p238
  c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153

theorem c4567 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e73 x) → e304 x → (¬ e70 x) → (¬ e307 x) → (¬ e155 x) → (¬ e239 x) → (¬ e119 x) → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e240 x) → (¬ e137 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e177 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n73 p304 n70 n307 n155 n239 n119 n173 n123 n175 n240 n137 n151 n153 n135 n309 n235 n177 n64 n308 n76 n157 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n179 : ¬ e179 x := fun p179 => c4566 h p179 n73 n70 n155 n239 n119 n240 n159 n151 n153 n235 n64 n79 n76 n157 n117
  let p121 : e121 x := Classical.byContradiction fun n121 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n236 : ¬ e236 x := fun p236 => c1204 h p121 p236
  let n238 : ¬ e238 x := fun p238 => c1205 h p121 p238
  c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153

theorem c4568 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e70 x) → (¬ e117 x) → (¬ e307 x) → (¬ e155 x) → (¬ e239 x) → (¬ e119 x) → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e240 x) → (¬ e137 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e177 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → False :=
  fun p304 n70 n117 n307 n155 n239 n119 n173 n123 n175 n240 n137 n151 n153 n135 n309 n235 n177 n64 n308 n76 n157 =>
  let p73 : e73 x := Classical.byContradiction fun n73 => c4567 h n73 p304 n70 n307 n155 n239 n119 n173 n123 n175 n240 n137 n151 n153 n135 n309 n235 n177 n64 n308 n76 n157 n117
  let n121 : ¬ e121 x := fun p121 => c656 h p73 p121
  c4254 h p73 p304 n123 n173 n121 n307 n175 n309 n137 n135 n308

theorem c4569 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e70 x) → (¬ e307 x) → (¬ e155 x) → (¬ e239 x) → (¬ e119 x) → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e315 x) → (¬ e240 x) → (¬ e137 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e177 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n70 n307 n155 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117 =>
  let p304 : e304 x := Classical.byContradiction fun n304 => c4565 h n304 n70 n307 n155 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117
  c4568 h p304 n70 n117 n307 n155 n239 n119 n173 n123 n175 n240 n137 n151 n153 n135 n309 n235 n177 n64 n308 n76 n157

theorem c4570 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e115 x) → e70 x → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p121 n115 p70 n119 n159 n151 n153 n157 n117 =>
  let n111 : ¬ e111 x := fun p111 => c1046 h p111 p121
  c4267 h p121 p70 n159 n115 n111 n119 n151 n157 n117 n153

theorem c4571 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e155 x) → (¬ e143 x) → (¬ e141 x) → (¬ e239 x) → (¬ e119 x) → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e315 x) → (¬ e240 x) → (¬ e137 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e177 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n307 n155 n143 n141 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n191 : ¬ e191 x := fun p191 => c3935 h p191 n155 n239 n79 n159 n151 n235 n64 n157 n76 n117 n153
  let n125 : ¬ e125 x := fun p125 => c3936 h p125 n155 n239 n79 n159 n151 n235 n109 n64 n157 n76 n117 n153
  let n189 : ¬ e189 x := fun p189 => c3810 h n235 n239 n157 p189 n151 n76 n117 n153
  let p70 : e70 x := Classical.byContradiction fun n70 => c4569 h n70 n307 n155 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n197 : ¬ e197 x := fun p197 => c629 h p70 p197
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  let n127 : ¬ e127 x := fun p127 => c3841 h p70 n157 p127 n117 n153
  let n303 : ¬ e303 x := fun p303 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n165 : ¬ e165 x := fun p165 => c3834 h p70 n157 p165 n115 n151 n307 n175 n173 n135 n308 n117 n153
  let n121 : ¬ e121 x := fun p121 => c4570 h p121 n115 p70 n119 n159 n151 n153 n157 n117
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c4264 h n191 n316 n304 n173 n165 n125 n127 p70 n315 n307 n303 n175 n151 n135 n157 n308 n153
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  c3882 h p179 n318 n316 n191 p70 n155 n159 n189 n151 n315 n157 n153

theorem c4572 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → (¬ e143 x) → (¬ e141 x) → (¬ e239 x) → (¬ e119 x) → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e315 x) → (¬ e240 x) → (¬ e137 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e177 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n155 n143 n141 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117 =>
  let n189 : ¬ e189 x := fun p189 => c3810 h n235 n239 n157 p189 n151 n76 n117 n153
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n191 : ¬ e191 x := fun p191 => c3935 h p191 n155 n239 n79 n159 n151 n235 n64 n157 n76 n117 n153
  let p307 : e307 x := Classical.byContradiction fun n307 => c4571 h n307 n155 n143 n141 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n73 : ¬ e73 x := fun p73 => c676 h p73 p307
  let n195 : ¬ e195 x := fun p195 => c2069 h p195 p307
  let n199 : ¬ e199 x := fun p199 => c2082 h p199 p307
  let n236 : ¬ e236 x := fun p236 => c2126 h p236 p307
  let n238 : ¬ e238 x := fun p238 => c2135 h p238 p307
  let n316 : ¬ e316 x := fun p316 => c2237 h p307 p316
  let n318 : ¬ e318 x := fun p318 => c2238 h p307 p318
  let p70 : e70 x := Classical.byContradiction fun n70 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  let n197 : ¬ e197 x := fun p197 => c629 h p70 p197
  c3931 h p70 n195 n191 n197 n155 n189 n199 n159 n151 n318 n316 n315 n157 n153

theorem c4573 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → (¬ e189 x) → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e315 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e309 x) → (¬ e177 x) → (¬ e308 x) → False :=
  fun p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308 =>
  let n121 : ¬ e121 x := fun p121 => c1199 h p121 p155
  let n125 : ¬ e125 x := fun p125 => c1253 h p125 p155
  let n127 : ¬ e127 x := fun p127 => c1283 h p127 p155
  let n165 : ¬ e165 x := fun p165 => c1726 h p155 p165
  let n167 : ¬ e167 x := fun p167 => c1727 h p155 p167
  let n179 : ¬ e179 x := fun p179 => c1731 h p155 p179
  let n191 : ¬ e191 x := fun p191 => c1736 h p155 p191
  let n303 : ¬ e303 x := fun p303 => c1737 h p155 p303
  let n307 : ¬ e307 x := fun p307 => c1738 h p155 p307
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4574 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e239 x) → (¬ e119 x) → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e315 x) → (¬ e240 x) → (¬ e137 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e177 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p143 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n189 : ¬ e189 x := fun p189 => c3810 h n235 n239 n157 p189 n151 n76 n117 n153
  let n155 : ¬ e155 x := fun p155 => c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308
  let n191 : ¬ e191 x := fun p191 => c3935 h p191 n155 n239 n79 n159 n151 n235 n64 n157 n76 n117 n153
  let n125 : ¬ e125 x := fun p125 => c3936 h p125 n155 n239 n79 n159 n151 n235 n109 n64 n157 n76 n117 n153
  let n121 : ¬ e121 x := fun p121 => c1196 h p121 p143
  let n127 : ¬ e127 x := fun p127 => c1279 h p127 p143
  let n165 : ¬ e165 x := fun p165 => c1569 h p143 p165
  let n167 : ¬ e167 x := fun p167 => c1570 h p143 p167
  let n303 : ¬ e303 x := fun p303 => c1578 h p143 p303
  let n307 : ¬ e307 x := fun p307 => c1579 h p143 p307
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c3930 h n307 n167 n165 n191 n125 n155 n239 n79 n127 n159 n175 n151 n309 n235 n109 n64 n316 n304 n315 n157 n135 n303 n308 n76 n117 n153
  let p70 : e70 x := Classical.byContradiction fun n70 => c4569 h n70 n307 n155 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  let p179 : e179 x := Classical.byContradiction fun n179 => c3793 h p304 n309 n179 p143 n135 n308
  c3882 h p179 n318 n316 n191 p70 n155 n159 n189 n151 n315 n157 n153

theorem c4575 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e119 x) → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e315 x) → (¬ e240 x) → (¬ e137 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e177 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n189 : ¬ e189 x := fun p189 => c3810 h n235 n239 n157 p189 n151 n76 n117 n153
  let n155 : ¬ e155 x := fun p155 => c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308
  let n125 : ¬ e125 x := fun p125 => c3936 h p125 n155 n239 n79 n159 n151 n235 n109 n64 n157 n76 n117 n153
  let n191 : ¬ e191 x := fun p191 => c3935 h p191 n155 n239 n79 n159 n151 n235 n64 n157 n76 n117 n153
  let n143 : ¬ e143 x := fun p143 => c4574 h p143 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let p141 : e141 x := Classical.byContradiction fun n141 => c4572 h n155 n143 n141 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n121 : ¬ e121 x := fun p121 => c1195 h p121 p141
  let n165 : ¬ e165 x := fun p165 => c1520 h p141 p165
  let n303 : ¬ e303 x := fun p303 => c1549 h p141 p303
  let n307 : ¬ e307 x := fun p307 => c1550 h p141 p307
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p70 : e70 x := Classical.byContradiction fun n70 => c4569 h n70 n307 n155 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n127 : ¬ e127 x := fun p127 => c3841 h p70 n157 p127 n117 n153
  let p304 : e304 x := Classical.byContradiction fun n304 => c4264 h n191 n316 n304 n173 n165 n125 n127 p70 n315 n307 n303 n175 n151 n135 n157 n308 n153
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  c3882 h p179 n318 n316 n191 p70 n155 n159 n189 n151 n315 n157 n153

theorem c4576 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → e41 x → (¬ e115 x) → e239 x → (¬ e119 x) → (¬ e75 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun p167 p41 n115 p239 n119 n75 n159 n151 n153 n135 n157 n117 n63 =>
  let n111 : ¬ e111 x := fun p111 => c1061 h p111 p167
  c3984 h p167 p239 n111 n75 n119 n159 n115 n151 n157 n135 p41 n117 n153 n63

theorem c4577 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e94 x) → e239 x → (¬ e119 x) → (¬ e39 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p165 n94 p239 n119 n39 n117 n42 =>
  let n95 : ¬ e95 x := fun p95 => c861 h p95 p165
  c3985 h p165 p239 n119 n95 n94 n39 n117 n42

theorem c4578 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e191 x) → (¬ e189 x) → (¬ e316 x) → (¬ e304 x) → (¬ e115 x) → (¬ e307 x) → e239 x → (¬ e119 x) → (¬ e173 x) → (¬ e175 x) → (¬ e43 x) → (¬ e75 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e40 x) → (¬ e39 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n127 n191 n189 n316 n304 n115 n307 p239 n119 n173 n175 n43 n75 n159 n151 n153 n135 n40 n39 n308 n76 n157 n117 n63 n42 =>
  let n303 : ¬ e303 x := fun p303 => c4270 h p239 p303
  let n118 : ¬ e118 x := fun p118 => c1145 h p118 p239
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n55 : ¬ e55 x := fun p55 => c478 h p55 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let p41 : e41 x := Classical.byContradiction fun n41 => c4534 h n41 n191 n127 n189 n80 n78 n77 n56 n54 n53 n316 n307 n304 n173 n52 n55 n175 n315 n75 n151 n43 n303 n135 n40 n39 n308 n76 n42
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n167 : ¬ e167 x := fun p167 => c4576 h p167 p41 n115 p239 n119 n75 n159 n151 n153 n135 n157 n117 n63
  let n165 : ¬ e165 x := fun p165 => c4577 h p165 n94 p239 n119 n39 n117 n42
  let p125 : e125 x := Classical.byContradiction fun n125 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n93 : ¬ e93 x := fun p93 => c800 h p93 p125
  let n95 : ¬ e95 x := fun p95 => c855 h p95 p125
  let n96 : ¬ e96 x := fun p96 => c884 h p96 p125
  let n120 : ¬ e120 x := fun p120 => c1170 h p120 p125
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c4579 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e143 x) → e239 x → (¬ e43 x) → (¬ e75 x) → (¬ e159 x) → (¬ e135 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p127 n143 p239 n43 n75 n159 n135 n40 n39 n79 n76 n157 n42 =>
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  let n142 : ¬ e142 x := fun p142 => c1558 h p142 p239
  let n141 : ¬ e141 x := fun p141 => c1536 h p141 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n55 : ¬ e55 x := fun p55 => c478 h p55 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n44 : ¬ e44 x := fun p44 => c343 h p44 p127
  let n136 : ¬ e136 x := fun p136 => c1276 h p127 p136
  let n144 : ¬ e144 x := fun p144 => c1280 h p127 p144
  let n160 : ¬ e160 x := fun p160 => c1286 h p127 p160
  let p41 : e41 x := Classical.byContradiction fun n41 => c4140 h p239 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let p134 : e134 x := Classical.byContradiction fun n134 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  c260 h p41 p134

theorem c4581 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e239 x → (¬ e43 x) → (¬ e75 x) → (¬ e40 x) → (¬ e79 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p189 p239 n43 n75 n40 n79 n76 n42 =>
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n55 : ¬ e55 x := fun p55 => c478 h p55 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n93 : ¬ e93 x := fun p93 => c809 h p93 p189
  let p41 : e41 x := Classical.byContradiction fun n41 => c4176 h p189 n40 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let p94 : e94 x := Classical.byContradiction fun n94 => c3988 h n93 p239 n94 p189
  c258 h p41 p94

theorem c4582 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → e239 x → (¬ e43 x) → (¬ e75 x) → (¬ e159 x) → (¬ e135 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p127 p239 n43 n75 n159 n135 n40 n39 n79 n76 n157 n42 =>
  let n143 : ¬ e143 x := fun p143 => c1279 h p127 p143
  c4579 h p127 n143 p239 n43 n75 n159 n135 n40 n39 n79 n76 n157 n42

theorem c4584 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → e239 x → (¬ e43 x) → (¬ e75 x) → (¬ e27 x) → (¬ e109 x) → (¬ e39 x) → (¬ e79 x) → (¬ e76 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p121 p239 n43 n75 n27 n109 n39 n79 n76 n63 n42 =>
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n55 : ¬ e55 x := fun p55 => c478 h p55 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n30 : ¬ e30 x := fun p30 => c138 h p30 p121
  let n111 : ¬ e111 x := fun p111 => c1046 h p111 p121
  let n41 : ¬ e41 x := fun p41 => c4382 h p121 n111 n30 n109 n39 p41 n27 n63 n42
  c4412 h p121 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42

theorem c4586 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e78 x) → (¬ e119 x) → (¬ e43 x) → (¬ e75 x) → (¬ e39 x) → (¬ e79 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p307 n78 n119 n43 n75 n39 n79 n76 n117 n42 =>
  let n41 : ¬ e41 x := fun p41 => c268 h p41 p307
  c4143 h p307 n75 n78 n39 n79 n119 n41 n43 n76 n117 n42

theorem c4589 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e43 x) → (¬ e240 x) → (¬ e75 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e235 x) → (¬ e64 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p173 n43 n240 n75 n159 n151 n153 n135 n235 n64 n40 n39 n79 n76 n157 n117 n42 =>
  let n44 : ¬ e44 x := fun p44 => c350 h p44 p173
  let n55 : ¬ e55 x := fun p55 => c474 h p55 p173
  let n73 : ¬ e73 x := fun p73 => c669 h p73 p173
  let n111 : ¬ e111 x := fun p111 => c1063 h p111 p173
  let n115 : ¬ e115 x := fun p115 => c1125 h p115 p173
  let n119 : ¬ e119 x := fun p119 => c1158 h p119 p173
  let n136 : ¬ e136 x := fun p136 => c1436 h p136 p173
  let n141 : ¬ e141 x := fun p141 => c1522 h p141 p173
  let n143 : ¬ e143 x := fun p143 => c1571 h p143 p173
  let n144 : ¬ e144 x := fun p144 => c1590 h p144 p173
  let n155 : ¬ e155 x := fun p155 => c1728 h p155 p173
  let n160 : ¬ e160 x := fun p160 => c1776 h p160 p173
  let n236 : ¬ e236 x := fun p236 => c1853 h p173 p236
  let n238 : ¬ e238 x := fun p238 => c1854 h p173 p238
  let n276 : ¬ e276 x := fun p276 => c1861 h p173 p276
  let n278 : ¬ e278 x := fun p278 => c1862 h p173 p278
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let n70 : ¬ e70 x := fun p70 => c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153
  let p239 : e239 x := Classical.byContradiction fun n239 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n142 : ¬ e142 x := fun p142 => c1558 h p142 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  let p41 : e41 x := Classical.byContradiction fun n41 => c4140 h p239 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let p134 : e134 x := Classical.byContradiction fun n134 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  c260 h p41 p134

theorem c4590 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e43 x) → (¬ e240 x) → (¬ e75 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e235 x) → (¬ e64 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p123 n43 n240 n75 n159 n151 n153 n235 n64 n40 n39 n79 n76 n157 n117 n63 n42 =>
  let n55 : ¬ e55 x := fun p55 => c464 h p55 p123
  let n119 : ¬ e119 x := fun p119 => c1147 h p119 p123
  let p239 : e239 x := Classical.byContradiction fun n239 => c4556 h p123 n240 n159 n239 n119 n151 n153 n235 n64 n79 n76 n157 n117
  let p52 : e52 x := Classical.byContradiction fun n52 => c4540 h p123 n52 n55 n240 n159 n75 n119 n151 n43 n153 n235 n64 n40 n39 n79 n76 n157 n117 n63 n42
  c431 h p52 p239

theorem c4593 {x : ℕ → ℤ} (h : OddEvenBad x) : e240 x → (¬ e315 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun p240 n315 n137 n151 n135 n309 n308 =>
  let n121 : ¬ e121 x := fun p121 => c1206 h p121 p240
  let n123 : ¬ e123 x := fun p123 => c1236 h p123 p240
  let n125 : ¬ e125 x := fun p125 => c1264 h p125 p240
  let n127 : ¬ e127 x := fun p127 => c1295 h p127 p240
  let n165 : ¬ e165 x := fun p165 => c1803 h p165 p240
  let n167 : ¬ e167 x := fun p167 => c1820 h p167 p240
  let n173 : ¬ e173 x := fun p173 => c1855 h p173 p240
  let n175 : ¬ e175 x := fun p175 => c1877 h p175 p240
  let n189 : ¬ e189 x := fun p189 => c2024 h p189 p240
  let n191 : ¬ e191 x := fun p191 => c2037 h p191 p240
  let n303 : ¬ e303 x := fun p303 => c2137 h p240 p303
  let n307 : ¬ e307 x := fun p307 => c2138 h p240 p307
  let n304 : ¬ e304 x := fun p304 => c4252 h p240 p304 n123 n173 n121 n307 n175 n309 n137 n135 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4594 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e239 x) → (¬ e315 x) → (¬ e137 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e309 x) → (¬ e235 x) → (¬ e177 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117 =>
  let n189 : ¬ e189 x := fun p189 => c3810 h n235 n239 n157 p189 n151 n76 n117 n153
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n155 : ¬ e155 x := fun p155 => c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308
  let p119 : e119 x := Classical.byContradiction fun n119 => c4575 h n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n191 : ¬ e191 x := fun p191 => c3935 h p191 n155 n239 n79 n159 n151 n235 n64 n157 n76 n117 n153
  let n125 : ¬ e125 x := fun p125 => c3936 h p125 n155 n239 n79 n159 n151 n235 n109 n64 n157 n76 n117 n153
  let n121 : ¬ e121 x := fun p121 => c1146 h p119 p121
  let n127 : ¬ e127 x := fun p127 => c1149 h p119 p127
  let n165 : ¬ e165 x := fun p165 => c1156 h p119 p165
  let n167 : ¬ e167 x := fun p167 => c1157 h p119 p167
  let n179 : ¬ e179 x := fun p179 => c1161 h p119 p179
  let n303 : ¬ e303 x := fun p303 => c1164 h p119 p303
  let n307 : ¬ e307 x := fun p307 => c1165 h p119 p307
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4595 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e239 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e235 x) → (¬ e64 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p173 n239 n240 n159 n151 n153 n235 n64 n79 n76 n157 n117 =>
  let n73 : ¬ e73 x := fun p73 => c669 h p73 p173
  let n111 : ¬ e111 x := fun p111 => c1063 h p111 p173
  let n115 : ¬ e115 x := fun p115 => c1125 h p115 p173
  let n119 : ¬ e119 x := fun p119 => c1158 h p119 p173
  let n155 : ¬ e155 x := fun p155 => c1728 h p155 p173
  let n236 : ¬ e236 x := fun p236 => c1853 h p173 p236
  let n238 : ¬ e238 x := fun p238 => c1854 h p173 p238
  let n276 : ¬ e276 x := fun p276 => c1861 h p173 p276
  let n278 : ¬ e278 x := fun p278 => c1862 h p173 p278
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let p70 : e70 x := Classical.byContradiction fun n70 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153

theorem c4601 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e173 x) → (¬ e121 x) → (¬ e307 x) → (¬ e75 x) → (¬ e123 x) → (¬ e43 x) → (¬ e137 x) → (¬ e175 x) → e153 x → (¬ e135 x) → (¬ e309 x) → (¬ e64 x) → (¬ e40 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n304 n173 n121 n307 n75 n123 n43 n137 n175 p153 n135 n309 n64 n40 n308 n76 n157 n63 n42 =>
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n303 : ¬ e303 x := fun p303 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let n151 : ¬ e151 x := fun p151 => c4449 h p153 n141 p151 n135 n308 n157
  let p41 : e41 x := Classical.byContradiction fun n41 => c4498 h n121 n123 n304 n40 n64 n173 n309 n307 n43 n41 n175 p153 n75 n137 n151 n135 n308 n76 n157 n63 n42
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n227 : ¬ e227 x := fun p227 => c264 h p41 p227
  c4511 h n123 n304 n121 n40 n64 n173 n307 n303 n227 n134 n43 n309 n175 p153 n75 n137 n151 n135 n308 n76 n157 n63 n42

theorem c4602 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e121 x) → (¬ e307 x) → (¬ e75 x) → (¬ e123 x) → (¬ e43 x) → (¬ e137 x) → (¬ e175 x) → e153 x → (¬ e135 x) → (¬ e309 x) → (¬ e177 x) → (¬ e64 x) → (¬ e40 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n173 n121 n307 n75 n123 n43 n137 n175 p153 n135 n309 n177 n64 n40 n308 n76 n157 n63 n42 =>
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c4601 h n304 n173 n121 n307 n75 n123 n43 n137 n175 p153 n135 n309 n64 n40 n308 n76 n157 n63 n42
  let n199 : ¬ e199 x := fun p199 => c2706 h p153 p199 p304
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n195 : ¬ e195 x := fun p195 => c1917 h p179 p195
  let n256 : ¬ e256 x := fun p256 => c1924 h p179 p256
  let n258 : ¬ e258 x := fun p258 => c1925 h p179 p258
  let n260 : ¬ e260 x := fun p260 => c1926 h p179 p260
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c4603 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → e153 x → (¬ e64 x) → (¬ e79 x) → (¬ e76 x) → False :=
  fun p173 p153 n64 n79 n76 =>
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n191 : ¬ e191 x := fun p191 => c1845 h p173 p191
  let n195 : ¬ e195 x := fun p195 => c1846 h p173 p195
  let n199 : ¬ e199 x := fun p199 => c1847 h p173 p199
  let n256 : ¬ e256 x := fun p256 => c1856 h p173 p256
  let n258 : ¬ e258 x := fun p258 => c1857 h p173 p258
  let n260 : ¬ e260 x := fun p260 => c1858 h p173 p260
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c4604 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e43 x) → (¬ e137 x) → e153 x → (¬ e135 x) → (¬ e309 x) → (¬ e177 x) → (¬ e64 x) → (¬ e40 x) → (¬ e39 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n123 n43 n137 p153 n135 n309 n177 n64 n40 n39 n308 n76 n157 n117 n63 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n173 : ¬ e173 x := fun p173 => c4603 h p173 p153 n64 n79 n76
  let n119 : ¬ e119 x := fun p119 => c3700 h p119 p153 n135 n308
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n175 : ¬ e175 x := fun p175 => c4480 h p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n151 : ¬ e151 x := fun p151 => c4449 h p153 n141 p151 n135 n308 n157
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n75 : ¬ e75 x := fun p75 => c4523 h n40 n123 n64 n43 n309 p153 p75 n137 n151 n135 n308 n76 n157 n117
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let n121 : ¬ e121 x := fun p121 => c4499 h p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42
  c4602 h n173 n121 n307 n75 n123 n43 n137 n175 p153 n135 n309 n177 n64 n40 n308 n76 n157 n63 n42

theorem c4610 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e160 x) → (¬ e120 x) → (¬ e111 x) → (¬ e155 x) → (¬ e119 x) → (¬ e115 x) → (¬ e159 x) → (¬ e151 x) → (¬ e114 x) → (¬ e150 x) → (¬ e110 x) → (¬ e66 x) → (¬ e153 x) → (¬ e109 x) → (¬ e158 x) → (¬ e118 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun p167 n160 n120 n111 n155 n119 n115 n159 n151 n114 n150 n110 n66 n153 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63 =>
  let n152 : ¬ e152 x := fun p152 => c1688 h p152 p167
  let n156 : ¬ e156 x := fun p156 => c1743 h p156 p167
  let p113 : e113 x := Classical.byContradiction fun n113 => c4067 h p167 n110 n118 n114 n113 n69 n72 n120 n109 n78 n111 n115 n75 n119 n117 n63
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  c1091 h p113 p154

theorem c4611 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e160 x) → (¬ e127 x) → (¬ e111 x) → (¬ e155 x) → (¬ e316 x) → (¬ e304 x) → (¬ e175 x) → (¬ e119 x) → (¬ e115 x) → (¬ e159 x) → (¬ e151 x) → (¬ e114 x) → (¬ e315 x) → (¬ e307 x) → (¬ e303 x) → (¬ e189 x) → (¬ e173 x) → (¬ e165 x) → (¬ e150 x) → (¬ e125 x) → (¬ e110 x) → (¬ e66 x) → (¬ e153 x) → (¬ e135 x) → (¬ e109 x) → (¬ e158 x) → (¬ e118 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e308 x) → False :=
  fun n160 n127 n111 n155 n316 n304 n175 n119 n115 n159 n151 n114 n315 n307 n303 n189 n173 n165 n150 n125 n110 n66 n153 n135 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63 n308 =>
  let n120 : ¬ e120 x := fun p120 => c4241 h p120 n189 n165 n125 n316 n173 n304 n127 n307 n315 n303 n175 n151 n135 n308
  let n167 : ¬ e167 x := fun p167 => c4610 h p167 n160 n120 n111 n155 n119 n115 n159 n151 n114 n150 n110 n66 n153 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n116 : ¬ e116 x := fun p116 => c1137 h p116 p191
  let n152 : ¬ e152 x := fun p152 => c1692 h p152 p191
  let n156 : ¬ e156 x := fun p156 => c1747 h p156 p191
  let p113 : e113 x := Classical.byContradiction fun n113 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  c1091 h p113 p154

theorem c4612 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e111 x) → (¬ e308 x) → (¬ e155 x) → (¬ e316 x) → (¬ e304 x) → (¬ e175 x) → (¬ e119 x) → (¬ e115 x) → (¬ e159 x) → (¬ e151 x) → (¬ e114 x) → (¬ e315 x) → (¬ e307 x) → (¬ e303 x) → (¬ e189 x) → (¬ e173 x) → (¬ e165 x) → (¬ e150 x) → (¬ e125 x) → (¬ e110 x) → (¬ e66 x) → (¬ e153 x) → (¬ e135 x) → (¬ e109 x) → (¬ e158 x) → (¬ e118 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun n127 n111 n308 n155 n316 n304 n175 n119 n115 n159 n151 n114 n315 n307 n303 n189 n173 n165 n150 n125 n110 n66 n153 n135 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63 =>
  let p160 : e160 x := Classical.byContradiction fun n160 => c4611 h n160 n127 n111 n155 n316 n304 n175 n119 n115 n159 n151 n114 n315 n307 n303 n189 n173 n165 n150 n125 n110 n66 n153 n135 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63 n308
  let n167 : ¬ e167 x := fun p167 => c1775 h p160 p167
  let n191 : ¬ e191 x := fun p191 => c1781 h p160 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4613 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e155 x) → (¬ e316 x) → (¬ e304 x) → (¬ e175 x) → (¬ e119 x) → (¬ e115 x) → (¬ e159 x) → (¬ e151 x) → (¬ e114 x) → e39 x → (¬ e153 x) → (¬ e135 x) → (¬ e109 x) → (¬ e158 x) → (¬ e118 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e308 x) → False :=
  fun n111 n155 n316 n304 n175 n119 n115 n159 n151 n114 p39 n153 n135 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63 n308 =>
  let n315 : ¬ e315 x := fun p315 => c210 h p39 p315
  let n307 : ¬ e307 x := fun p307 => c208 h p39 p307
  let n303 : ¬ e303 x := fun p303 => c207 h p39 p303
  let n189 : ¬ e189 x := fun p189 => c199 h p39 p189
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n150 : ¬ e150 x := fun p150 => c195 h p39 p150
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n66 : ¬ e66 x := fun p66 => c181 h p39 p66
  let n127 : ¬ e127 x := fun p127 => c4236 h p127 p39 n111 n63
  c4612 h n127 n111 n308 n155 n316 n304 n175 n119 n115 n159 n151 n114 n315 n307 n303 n189 n173 n165 n150 n125 n110 n66 n153 n135 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63

theorem c4614 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e119 x) → (¬ e151 x) → (¬ e114 x) → e39 x → (¬ e177 x) → (¬ e309 x) → (¬ e153 x) → (¬ e135 x) → (¬ e109 x) → (¬ e123 x) → (¬ e158 x) → (¬ e118 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e308 x) → False :=
  fun n175 n119 n151 n114 p39 n177 n309 n153 n135 n109 n123 n158 n118 n78 n75 n72 n69 n157 n117 n63 n308 =>
  let n315 : ¬ e315 x := fun p315 => c210 h p39 p315
  let n307 : ¬ e307 x := fun p307 => c208 h p39 p307
  let n303 : ¬ e303 x := fun p303 => c207 h p39 p303
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n137 : ¬ e137 x := fun p137 => c193 h p39 p137
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n189 : ¬ e189 x := fun p189 => c199 h p39 p189
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n121 : ¬ e121 x := fun p121 => c190 h p39 p121
  let n304 : ¬ e304 x := fun p304 => c4235 h p304 n123 p39 n307 n175 n309 n137 n135 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n155 : ¬ e155 x := fun p155 => c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308
  let p111 : e111 x := Classical.byContradiction fun n111 => c4613 h n111 n155 n316 n304 n175 n119 n115 n159 n151 n114 p39 n153 n135 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63 n308
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4615 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e43 x) → (¬ e151 x) → e39 x → (¬ e64 x) → (¬ e135 x) → (¬ e46 x) → (¬ e28 x) → (¬ e63 x) → False :=
  fun p175 n43 n151 p39 n64 n135 n46 n28 n63 =>
  let n235 : ¬ e235 x := fun p235 => c205 h p39 p235
  let n227 : ¬ e227 x := fun p227 => c204 h p39 p227
  let n223 : ¬ e223 x := fun p223 => c203 h p39 p223
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n40 : ¬ e40 x := fun p40 => c173 h p39 p40
  let n33 : ¬ e33 x := fun p33 => c158 h p33 p39
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n228 : ¬ e228 x := fun p228 => c1873 h p175 p228
  let n236 : ¬ e236 x := fun p236 => c1875 h p175 p236
  let n224 : ¬ e224 x := fun p224 => c2448 h p39 p175 p224
  let n127 : ¬ e127 x := fun p127 => c4236 h p127 p39 n111 n63
  let p31 : e31 x := Classical.byContradiction fun n31 => c3626 h n31 n28 n236 n64 n228 n227 n127 n40 n43 n125 n135 n235 n224 n151 n223
  let p36 : e36 x := Classical.byContradiction fun n36 => c4100 h p39 n127 p175 n43 n64 n151 n135 n28 n36 n33 n46 n63
  c142 h p31 p36

theorem c4618 {x : ℕ → ℤ} (h : OddEvenBad x) : e104 x → (¬ e141 x) → e167 x → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → (¬ e158 x) → (¬ e78 x) → (¬ e75 x) → (¬ e54 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p104 n141 p167 n159 n39 n135 n158 n78 n75 n54 n157 n42 =>
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  let n144 : ¬ e144 x := fun p144 => c1589 h p144 p167
  let n143 : ¬ e143 x := fun p143 => c1570 h p143 p167
  let n136 : ¬ e136 x := fun p136 => c1435 h p136 p167
  let n134 : ¬ e134 x := fun p134 => c999 h p104 p134
  let n142 : ¬ e142 x := fun p142 => c1004 h p104 p142
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4619 {x : ℕ → ℤ} (h : OddEvenBad x) : e110 x → (¬ e101 x) → (¬ e103 x) → (¬ e104 x) → (¬ e96 x) → (¬ e95 x) → (¬ e120 x) → (¬ e119 x) → (¬ e39 x) → e76 x → (¬ e117 x) → (¬ e42 x) → False :=
  fun p110 n101 n103 n104 n96 n95 n120 n119 n39 p76 n117 n42 =>
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n93 : ¬ e93 x := fun p93 => c795 h p93 p110
  let n94 : ¬ e94 x := fun p94 => c825 h p94 p110
  let n102 : ¬ e102 x := fun p102 => c950 h p102 p110
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c4620 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e114 x) → (¬ e110 x) → (¬ e116 x) → (¬ e112 x) → (¬ e66 x) → (¬ e165 x) → (¬ e125 x) → (¬ e111 x) → (¬ e315 x) → (¬ e115 x) → (¬ e303 x) → (¬ e127 x) → (¬ e155 x) → (¬ e304 x) → (¬ e189 x) → (¬ e316 x) → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e135 x) → (¬ e109 x) → (¬ e158 x) → (¬ e118 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e308 x) → False :=
  fun n114 n110 n116 n112 n66 n165 n125 n111 n315 n115 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n159 n151 n153 n135 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63 n308 =>
  let n120 : ¬ e120 x := fun p120 => c4241 h p120 n189 n165 n125 n316 n173 n304 n127 n307 n315 n303 n175 n151 n135 n308
  let p113 : e113 x := Classical.byContradiction fun n113 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let p150 : e150 x := Classical.byContradiction fun n150 => c4612 h n127 n111 n308 n155 n316 n304 n175 n119 n115 n159 n151 n114 n315 n307 n303 n189 n173 n165 n150 n125 n110 n66 n153 n135 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63
  c1089 h p113 p150

theorem c4623 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → e167 x → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e153 x) → (¬ e135 x) → (¬ e158 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e54 x) → (¬ e157 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p94 p167 n155 n159 n151 n39 n153 n135 n158 n78 n75 n72 n69 n54 n157 n63 n42 =>
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  let n156 : ¬ e156 x := fun p156 => c1743 h p156 p167
  let n152 : ¬ e152 x := fun p152 => c1688 h p152 p167
  let n66 : ¬ e66 x := fun p66 => c576 h p66 p167
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n150 : ¬ e150 x := fun p150 => c829 h p94 p150
  let n154 : ¬ e154 x := fun p154 => c4209 h p167 p154 n159 n158 n54 n39 n78 n75 n135 n157 n134 n42
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4624 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e101 x) → (¬ e103 x) → (¬ e104 x) → (¬ e94 x) → (¬ e93 x) → (¬ e116 x) → (¬ e112 x) → (¬ e96 x) → (¬ e95 x) → (¬ e66 x) → (¬ e165 x) → (¬ e125 x) → (¬ e111 x) → (¬ e315 x) → (¬ e115 x) → (¬ e303 x) → (¬ e127 x) → (¬ e155 x) → (¬ e304 x) → (¬ e189 x) → (¬ e316 x) → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e153 x) → (¬ e135 x) → (¬ e109 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n101 n103 n104 n94 n93 n116 n112 n96 n95 n66 n165 n125 n111 n315 n115 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n159 n151 n39 n153 n135 n109 p76 n157 n117 n63 n42 n308 =>
  let n120 : ¬ e120 x := fun p120 => c4241 h p120 n189 n165 n125 n316 n173 n304 n127 n307 n315 n303 n175 n151 n135 n308
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n110 : ¬ e110 x := fun p110 => c4619 h p110 n101 n103 n104 n96 n95 n120 n119 n39 p76 n117 n42
  let p102 : e102 x := Classical.byContradiction fun n102 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let p114 : e114 x := Classical.byContradiction fun n114 => c4620 h n114 n110 n116 n112 n66 n165 n125 n111 n315 n115 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n159 n151 n153 n135 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63 n308
  c951 h p102 p114

theorem c4625 {x : ℕ → ℤ} (h : OddEvenBad x) : e101 x → e167 x → (¬ e315 x) → (¬ e191 x) → (¬ e155 x) → (¬ e189 x) → (¬ e316 x) → (¬ e159 x) → (¬ e151 x) → (¬ e137 x) → (¬ e177 x) → (¬ e309 x) → (¬ e153 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → False :=
  fun p101 p167 n315 n191 n155 n189 n316 n159 n151 n137 n177 n309 n153 n319 n197 n157 =>
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let n314 : ¬ e314 x := fun p314 => c1833 h p167 p314
  let n310 : ¬ e310 x := fun p310 => c1832 h p167 p310
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n179 : ¬ e179 x := fun p179 => c1812 h p167 p179
  let n147 : ¬ e147 x := fun p147 => c1622 h p147 p167
  let n145 : ¬ e145 x := fun p145 => c929 h p101 p145
  let n193 : ¬ e193 x := fun p193 => c937 h p101 p193
  let n313 : ¬ e313 x := fun p313 => c947 h p101 p313
  let p317 : e317 x := Classical.byContradiction fun n317 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c4626 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e93 x) → (¬ e276 x) → (¬ e165 x) → (¬ e125 x) → (¬ e111 x) → (¬ e315 x) → (¬ e191 x) → (¬ e115 x) → (¬ e303 x) → (¬ e127 x) → (¬ e155 x) → (¬ e304 x) → (¬ e189 x) → (¬ e316 x) → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e119 x) → (¬ e151 x) → (¬ e137 x) → (¬ e39 x) → (¬ e177 x) → (¬ e309 x) → (¬ e153 x) → (¬ e135 x) → (¬ e109 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n141 n93 n276 n165 n125 n111 n315 n191 n115 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n151 n137 n39 n177 n309 n153 n135 n109 p76 n157 n117 n63 n42 n308 =>
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n101 : ¬ e101 x := fun p101 => c4625 h p101 p167 n315 n191 n155 n189 n316 n159 n151 n137 n177 n309 n153 n319 n197 n157
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n94 : ¬ e94 x := fun p94 => c4623 h p94 p167 n155 n159 n151 n39 n153 n135 n158 n78 n75 n72 n69 n54 n157 n63 n42
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let n314 : ¬ e314 x := fun p314 => c1833 h p167 p314
  let n310 : ¬ e310 x := fun p310 => c1832 h p167 p310
  let n280 : ¬ e280 x := fun p280 => c1828 h p167 p280
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n179 : ¬ e179 x := fun p179 => c1812 h p167 p179
  let n147 : ¬ e147 x := fun p147 => c1622 h p147 p167
  let n143 : ¬ e143 x := fun p143 => c1570 h p143 p167
  let n116 : ¬ e116 x := fun p116 => c1136 h p116 p167
  let n112 : ¬ e112 x := fun p112 => c1083 h p112 p167
  let n96 : ¬ e96 x := fun p96 => c891 h p96 p167
  let n95 : ¬ e95 x := fun p95 => c862 h p95 p167
  let n66 : ¬ e66 x := fun p66 => c576 h p66 p167
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n104 : ¬ e104 x := fun p104 => c4618 h p104 n141 p167 n159 n39 n135 n158 n78 n75 n54 n157 n42
  let p103 : e103 x := Classical.byContradiction fun n103 => c4624 h n101 n103 n104 n94 n93 n116 n112 n96 n95 n66 n165 n125 n111 n315 n115 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n159 n151 n39 n153 n135 n109 p76 n157 n117 n63 n42 n308
  let n113 : ¬ e113 x := fun p113 => c968 h p103 p113
  let n145 : ¬ e145 x := fun p145 => c977 h p103 p145
  let n275 : ¬ e275 x := fun p275 => c988 h p103 p275
  let n277 : ¬ e277 x := fun p277 => c989 h p103 p277
  let p278 : e278 x := Classical.byContradiction fun n278 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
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

theorem c4628 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → e165 x → (¬ e119 x) → (¬ e159 x) → (¬ e135 x) → (¬ e279 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p102 p165 n119 n159 n135 n279 n157 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1807 h p165 p280
  let n272 : ¬ e272 x := fun p272 => c1805 h p165 p272
  let n268 : ¬ e268 x := fun p268 => c1804 h p165 p268
  let n143 : ¬ e143 x := fun p143 => c1569 h p143 p165
  let n141 : ¬ e141 x := fun p141 => c1520 h p141 p165
  let n103 : ¬ e103 x := fun p103 => c981 h p103 p165
  let n101 : ¬ e101 x := fun p101 => c933 h p101 p165
  let n95 : ¬ e95 x := fun p95 => c861 h p95 p165
  let n93 : ¬ e93 x := fun p93 => c806 h p93 p165
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4629 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → e165 x → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e153 x) → (¬ e135 x) → (¬ e158 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e54 x) → (¬ e157 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p94 p165 n155 n159 n151 n39 n153 n135 n158 n78 n75 n72 n69 n54 n157 n63 n42 =>
  let n160 : ¬ e160 x := fun p160 => c1774 h p160 p165
  let n156 : ¬ e156 x := fun p156 => c1742 h p156 p165
  let n152 : ¬ e152 x := fun p152 => c1687 h p152 p165
  let n66 : ¬ e66 x := fun p66 => c575 h p66 p165
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n150 : ¬ e150 x := fun p150 => c829 h p94 p150
  let n154 : ¬ e154 x := fun p154 => c4210 h p165 p154 n159 n158 n54 n39 n78 n75 n135 n157 n134 n42
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4630 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e155 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e153 x) → (¬ e135 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p165 n155 n119 n159 n151 n39 n153 n135 p76 n157 n117 n63 n42 =>
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n93 : ¬ e93 x := fun p93 => c806 h p93 p165
  let n95 : ¬ e95 x := fun p95 => c861 h p95 p165
  let n96 : ¬ e96 x := fun p96 => c890 h p96 p165
  let n101 : ¬ e101 x := fun p101 => c933 h p101 p165
  let n103 : ¬ e103 x := fun p103 => c981 h p103 p165
  let n104 : ¬ e104 x := fun p104 => c1009 h p104 p165
  let n120 : ¬ e120 x := fun p120 => c1179 h p120 p165
  let n102 : ¬ e102 x := fun p102 => c4628 h p102 p165 n119 n159 n135 n279 n157 n117
  let n94 : ¬ e94 x := fun p94 => c4629 h p94 p165 n155 n159 n151 n39 n153 n135 n158 n78 n75 n72 n69 n54 n157 n63 n42
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c4632 {x : ℕ → ℤ} (h : OddEvenBad x) : e96 x → (¬ e93 x) → (¬ e95 x) → e191 x → (¬ e125 x) → (¬ e127 x) → (¬ e151 x) → (¬ e135 x) → (¬ e109 x) → False :=
  fun p96 n93 n95 p191 n125 n127 n151 n135 n109 =>
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n111 : ¬ e111 x := fun p111 => c1067 h p111 p191
  let n85 : ¬ e85 x := fun p85 => c769 h p85 p96
  let n87 : ¬ e87 x := fun p87 => c774 h p87 p96
  let n263 : ¬ e263 x := fun p263 => c898 h p96 p263
  let n267 : ¬ e267 x := fun p267 => c899 h p96 p267
  let n275 : ¬ e275 x := fun p275 => c900 h p96 p275
  let n268 : ¬ e268 x := fun p268 => c2635 h p96 p191 p268
  let n264 : ¬ e264 x := fun p264 => c2634 h p96 p191 p264
  c3631 h n264 n87 n275 n267 n125 n93 n127 n95 n263 n135 n85 n109 n276 n151 n111 n268

theorem c4634 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → e302 x → (¬ e185 x) → (¬ e313 x) → (¬ e310 x) → (¬ e199 x) → (¬ e179 x) → (¬ e159 x) → (¬ e137 x) → (¬ e177 x) → (¬ e309 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → False :=
  fun p143 p302 n185 n313 n310 n199 n179 n159 n137 n177 n309 n319 n197 n157 =>
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n147 : ¬ e147 x := fun p147 => c1562 h p143 p147
  let n187 : ¬ e187 x := fun p187 => c2679 h p143 p187 p302
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c4635 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e104 x) → (¬ e103 x) → (¬ e94 x) → (¬ e101 x) → (¬ e95 x) → e191 x → (¬ e125 x) → (¬ e115 x) → (¬ e315 x) → (¬ e303 x) → (¬ e127 x) → (¬ e155 x) → (¬ e304 x) → (¬ e189 x) → (¬ e316 x) → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e153 x) → (¬ e135 x) → (¬ e109 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n93 n104 n103 n94 n101 n95 p191 n125 n115 n315 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n159 n151 n39 n153 n135 n109 p76 n157 n117 n63 n42 n308 =>
  let n116 : ¬ e116 x := fun p116 => c1137 h p116 p191
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n111 : ¬ e111 x := fun p111 => c1067 h p111 p191
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n165 : ¬ e165 x := fun p165 => c4630 h p165 n155 n119 n159 n151 n39 n153 n135 p76 n157 n117 n63 n42
  let n96 : ¬ e96 x := fun p96 => c4632 h p96 n93 n95 p191 n125 n127 n151 n135 n109
  c4624 h n101 n103 n104 n94 n93 n116 n112 n96 n95 n66 n165 n125 n111 n315 n115 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n159 n151 n39 n153 n135 n109 p76 n157 n117 n63 n42 n308

theorem c4636 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e105 x) → (¬ e290 x) → (¬ e294 x) → (¬ e187 x) → (¬ e293 x) → (¬ e185 x) → (¬ e300 x) → (¬ e289 x) → (¬ e199 x) → (¬ e179 x) → (¬ e119 x) → (¬ e177 x) → e76 x → (¬ e117 x) → False :=
  fun p93 n105 n290 n294 n187 n293 n185 n300 n289 n199 n179 n119 n177 p76 n117 =>
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n107 : ¬ e107 x := fun p107 => c793 h p93 p107
  c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300

theorem c4637 {x : ℕ → ℤ} (h : OddEvenBad x) : e104 x → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e160 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → (¬ e158 x) → (¬ e78 x) → (¬ e75 x) → (¬ e54 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p104 n144 n143 n141 n160 n159 n39 n135 n158 n78 n75 n54 n157 n42 =>
  let n134 : ¬ e134 x := fun p134 => c999 h p104 p134
  let n136 : ¬ e136 x := fun p136 => c1001 h p104 p136
  let n142 : ¬ e142 x := fun p142 => c1004 h p104 p142
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4640 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e119 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p315 n119 n159 n39 n135 p76 n157 n117 n42 =>
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n93 : ¬ e93 x := fun p93 => c823 h p93 p315
  let n94 : ¬ e94 x := fun p94 => c843 h p94 p315
  let n95 : ¬ e95 x := fun p95 => c880 h p95 p315
  let n96 : ¬ e96 x := fun p96 => c904 h p96 p315
  let n101 : ¬ e101 x := fun p101 => c948 h p101 p315
  let n102 : ¬ e102 x := fun p102 => c966 h p102 p315
  let n103 : ¬ e103 x := fun p103 => c992 h p103 p315
  let n120 : ¬ e120 x := fun p120 => c1190 h p120 p315
  let n141 : ¬ e141 x := fun p141 => c1552 h p141 p315
  let n143 : ¬ e143 x := fun p143 => c1581 h p143 p315
  let n160 : ¬ e160 x := fun p160 => c1784 h p160 p315
  let p104 : e104 x := Classical.byContradiction fun n104 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n144 : ¬ e144 x := fun p144 => c1005 h p104 p144
  c4637 h p104 n144 n143 n141 n160 n159 n39 n135 n158 n78 n75 n54 n157 n42

theorem c4641 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → e121 x → (¬ e119 x) → (¬ e159 x) → (¬ e135 x) → (¬ e279 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p102 p121 n119 n159 n135 n279 n157 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1211 h p121 p280
  let n272 : ¬ e272 x := fun p272 => c1208 h p121 p272
  let n268 : ¬ e268 x := fun p268 => c1207 h p121 p268
  let n143 : ¬ e143 x := fun p143 => c1196 h p121 p143
  let n141 : ¬ e141 x := fun p141 => c1195 h p121 p141
  let n103 : ¬ e103 x := fun p103 => c969 h p103 p121
  let n101 : ¬ e101 x := fun p101 => c924 h p101 p121
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4642 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e119 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p121 n119 n159 n39 n135 p76 n157 n117 n42 =>
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  let n96 : ¬ e96 x := fun p96 => c882 h p96 p121
  let n101 : ¬ e101 x := fun p101 => c924 h p101 p121
  let n103 : ¬ e103 x := fun p103 => c969 h p103 p121
  let n104 : ¬ e104 x := fun p104 => c994 h p104 p121
  let n120 : ¬ e120 x := fun p120 => c1168 h p120 p121
  let n136 : ¬ e136 x := fun p136 => c1193 h p121 p136
  let n141 : ¬ e141 x := fun p141 => c1195 h p121 p141
  let n143 : ¬ e143 x := fun p143 => c1196 h p121 p143
  let n144 : ¬ e144 x := fun p144 => c1197 h p121 p144
  let n160 : ¬ e160 x := fun p160 => c1201 h p121 p160
  let n268 : ¬ e268 x := fun p268 => c1207 h p121 p268
  let n272 : ¬ e272 x := fun p272 => c1208 h p121 p272
  let n280 : ¬ e280 x := fun p280 => c1211 h p121 p280
  let n102 : ¬ e102 x := fun p102 => c4641 h p102 p121 n119 n159 n135 n279 n157 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let p142 : e142 x := Classical.byContradiction fun n142 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let p271 : e271 x := Classical.byContradiction fun n271 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c1559 h p142 p271

theorem c4643 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e159 x) → (¬ e135 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e308 x) → False :=
  fun p303 n307 n173 n175 n159 n135 n319 n197 n157 n308 =>
  let n141 : ¬ e141 x := fun p141 => c1549 h p141 p303
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157

theorem c4644 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e141 x) → (¬ e93 x) → (¬ e101 x) → e127 x → (¬ e119 x) → (¬ e159 x) → (¬ e135 x) → (¬ e279 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p102 n141 n93 n101 p127 n119 n159 n135 n279 n157 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n272 : ¬ e272 x := fun p272 => c1299 h p127 p272
  let n268 : ¬ e268 x := fun p268 => c1297 h p127 p268
  let n143 : ¬ e143 x := fun p143 => c1279 h p127 p143
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4645 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e93 x) → (¬ e101 x) → e127 x → (¬ e119 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun n141 n93 n101 p127 n119 n159 n39 n135 p76 n157 n117 n42 =>
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n272 : ¬ e272 x := fun p272 => c1299 h p127 p272
  let n268 : ¬ e268 x := fun p268 => c1297 h p127 p268
  let n160 : ¬ e160 x := fun p160 => c1286 h p127 p160
  let n144 : ¬ e144 x := fun p144 => c1280 h p127 p144
  let n143 : ¬ e143 x := fun p143 => c1279 h p127 p143
  let n136 : ¬ e136 x := fun p136 => c1276 h p127 p136
  let n120 : ¬ e120 x := fun p120 => c1171 h p120 p127
  let n104 : ¬ e104 x := fun p104 => c997 h p104 p127
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n96 : ¬ e96 x := fun p96 => c885 h p96 p127
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n102 : ¬ e102 x := fun p102 => c4644 h p102 n141 n93 n101 p127 n119 n159 n135 n279 n157 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let p142 : e142 x := Classical.byContradiction fun n142 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let p271 : e271 x := Classical.byContradiction fun n271 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c1559 h p142 p271

theorem c4646 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e101 x) → e127 x → (¬ e155 x) → (¬ e115 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e153 x) → (¬ e135 x) → (¬ e109 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n93 n101 p127 n155 n115 n119 n159 n151 n39 n153 n135 n109 p76 n157 n117 n63 n42 =>
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n160 : ¬ e160 x := fun p160 => c1286 h p127 p160
  let n156 : ¬ e156 x := fun p156 => c1284 h p127 p156
  let n152 : ¬ e152 x := fun p152 => c1282 h p127 p152
  let n120 : ¬ e120 x := fun p120 => c1171 h p120 p127
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n104 : ¬ e104 x := fun p104 => c997 h p104 p127
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n96 : ¬ e96 x := fun p96 => c885 h p96 p127
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n66 : ¬ e66 x := fun p66 => c568 h p66 p127
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let p141 : e141 x := Classical.byContradiction fun n141 => c4645 h n141 n93 n101 p127 n119 n159 n39 n135 p76 n157 n117 n42
  let n154 : ¬ e154 x := fun p154 => c1515 h p141 p154
  let n277 : ¬ e277 x := fun p277 => c1543 h p141 p277
  let p150 : e150 x := Classical.byContradiction fun n150 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n94 : ¬ e94 x := fun p94 => c829 h p94 p150
  let n113 : ¬ e113 x := fun p113 => c1089 h p113 p150
  let p102 : e102 x := Classical.byContradiction fun n102 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let p275 : e275 x := Classical.byContradiction fun n275 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  c960 h p102 p275

theorem c4647 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → e127 x → (¬ e151 x) → (¬ e137 x) → (¬ e109 x) → False :=
  fun p93 p127 n151 n137 n109 =>
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n270 : ¬ e270 x := fun p270 => c1298 h p127 p270
  let n266 : ¬ e266 x := fun p266 => c1296 h p127 p266
  let n131 : ¬ e131 x := fun p131 => c1274 h p127 p131
  let n129 : ¬ e129 x := fun p129 => c1273 h p127 p129
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n99 : ¬ e99 x := fun p99 => c913 h p99 p127
  let n91 : ¬ e91 x := fun p91 => c785 h p91 p127
  let n89 : ¬ e89 x := fun p89 => c780 h p89 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n265 : ¬ e265 x := fun p265 => c816 h p93 p265
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  let n275 : ¬ e275 x := fun p275 => c818 h p93 p275
  c3633 h n265 n270 n269 n111 n99 n266 n276 n137 n131 n97 n89 n129 n109 n91 n151 n275

theorem c4648 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e155 x) → (¬ e115 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e137 x) → (¬ e39 x) → (¬ e153 x) → (¬ e135 x) → (¬ e109 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p127 n155 n115 n119 n159 n151 n137 n39 n153 n135 n109 p76 n157 n117 n63 n42 =>
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n93 : ¬ e93 x := fun p93 => c4647 h p93 p127 n151 n137 n109
  let p101 : e101 x := Classical.byContradiction fun n101 => c4646 h n93 n101 p127 n155 n115 n119 n159 n151 n39 n153 n135 n109 p76 n157 n117 n63 n42
  let n113 : ¬ e113 x := fun p113 => c922 h p101 p113
  let n275 : ¬ e275 x := fun p275 => c940 h p101 p275
  let n277 : ¬ e277 x := fun p277 => c941 h p101 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c4649 {x : ℕ → ℤ} (h : OddEvenBad x) : e113 x → (¬ e160 x) → (¬ e156 x) → (¬ e152 x) → (¬ e66 x) → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e158 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e157 x) → (¬ e63 x) → False :=
  fun p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63 =>
  let n150 : ¬ e150 x := fun p150 => c1089 h p113 p150
  let n154 : ¬ e154 x := fun p154 => c1091 h p113 p154
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4650 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e113 x) → (¬ e111 x) → (¬ e278 x) → (¬ e280 x) → (¬ e276 x) → (¬ e155 x) → (¬ e115 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e109 x) → (¬ e279 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p102 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117 =>
  let n275 : ¬ e275 x := fun p275 => c960 h p102 p275
  let n277 : ¬ e277 x := fun p277 => c961 h p102 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c4651 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → (¬ e160 x) → (¬ e156 x) → (¬ e152 x) → (¬ e111 x) → (¬ e66 x) → (¬ e278 x) → (¬ e280 x) → (¬ e276 x) → (¬ e155 x) → (¬ e115 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e109 x) → (¬ e279 x) → (¬ e158 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun p94 n160 n156 n152 n111 n66 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n158 n78 n75 n72 n69 n157 n117 n63 =>
  let n113 : ¬ e113 x := fun p113 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n150 : ¬ e150 x := fun p150 => c829 h p94 p150
  let n275 : ¬ e275 x := fun p275 => c838 h p94 p275
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let p277 : e277 x := Classical.byContradiction fun n277 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  c1723 h p154 p277

theorem c4652 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e199 x) → (¬ e195 x) → (¬ e191 x) → (¬ e318 x) → (¬ e155 x) → (¬ e189 x) → (¬ e316 x) → (¬ e315 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → False :=
  fun p143 n199 n195 n191 n318 n155 n189 n316 n315 n159 n151 n153 n319 n197 n157 =>
  let n193 : ¬ e193 x := fun p193 => c1576 h p143 p193
  let n317 : ¬ e317 x := fun p317 => c1582 h p143 p317
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c4653 {x : ℕ → ℤ} (h : OddEvenBad x) : e103 x → (¬ e113 x) → (¬ e111 x) → (¬ e278 x) → (¬ e280 x) → (¬ e276 x) → (¬ e155 x) → (¬ e115 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e109 x) → (¬ e279 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p103 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117 =>
  let n275 : ¬ e275 x := fun p275 => c988 h p103 p275
  let n277 : ¬ e277 x := fun p277 => c989 h p103 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c4654 {x : ℕ → ℤ} (h : OddEvenBad x) : e104 x → (¬ e143 x) → (¬ e160 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → (¬ e158 x) → (¬ e78 x) → (¬ e75 x) → (¬ e54 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p104 n143 n160 n159 n39 n135 n158 n78 n75 n54 n157 n42 =>
  let n141 : ¬ e141 x := fun p141 => c1003 h p104 p141
  let n144 : ¬ e144 x := fun p144 => c1005 h p104 p144
  c4637 h p104 n144 n143 n141 n160 n159 n39 n135 n158 n78 n75 n54 n157 n42

theorem c4657 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e119 x) → e76 x → (¬ e42 x) → False :=
  fun p307 n119 p76 n42 =>
  let n93 : ¬ e93 x := fun p93 => c821 h p93 p307
  let n94 : ¬ e94 x := fun p94 => c841 h p94 p307
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  let n96 : ¬ e96 x := fun p96 => c902 h p96 p307
  let n104 : ¬ e104 x := fun p104 => c1015 h p104 p307
  let n120 : ¬ e120 x := fun p120 => c1188 h p120 p307
  c3124 h p307 n42 n120 n96 n95 n93 n119 p76 n104 n94

theorem c4658 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e153 x) → (¬ e109 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p173 n119 n159 n151 n39 n153 n109 p76 n157 n117 n63 n42 =>
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n66 : ¬ e66 x := fun p66 => c577 h p66 p173
  let n93 : ¬ e93 x := fun p93 => c807 h p93 p173
  let n95 : ¬ e95 x := fun p95 => c863 h p95 p173
  let n96 : ¬ e96 x := fun p96 => c892 h p96 p173
  let n101 : ¬ e101 x := fun p101 => c934 h p101 p173
  let n103 : ¬ e103 x := fun p103 => c982 h p103 p173
  let n104 : ¬ e104 x := fun p104 => c1010 h p104 p173
  let n111 : ¬ e111 x := fun p111 => c1063 h p111 p173
  let n115 : ¬ e115 x := fun p115 => c1125 h p115 p173
  let n120 : ¬ e120 x := fun p120 => c1181 h p120 p173
  let n152 : ¬ e152 x := fun p152 => c1689 h p152 p173
  let n155 : ¬ e155 x := fun p155 => c1728 h p155 p173
  let n156 : ¬ e156 x := fun p156 => c1744 h p156 p173
  let n160 : ¬ e160 x := fun p160 => c1776 h p160 p173
  let n276 : ¬ e276 x := fun p276 => c1861 h p173 p276
  let n278 : ¬ e278 x := fun p278 => c1862 h p173 p278
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let n94 : ¬ e94 x := fun p94 => c4651 h p94 n160 n156 n152 n111 n66 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n158 n78 n75 n72 n69 n157 n117 n63
  let n113 : ¬ e113 x := fun p113 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let p102 : e102 x := Classical.byContradiction fun n102 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  c4650 h p102 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117

theorem c4659 {x : ℕ → ℤ} (h : OddEvenBad x) : e101 x → (¬ e113 x) → (¬ e280 x) → (¬ e278 x) → (¬ e276 x) → (¬ e155 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e153 x) → (¬ e109 x) → (¬ e279 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p101 n113 n280 n278 n276 n155 n115 n111 n119 n159 n151 n153 n109 n279 n157 n117 =>
  let n275 : ¬ e275 x := fun p275 => c940 h p101 p275
  let n277 : ¬ e277 x := fun p277 => c941 h p101 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c4663 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → e177 x → (¬ e135 x) → (¬ e279 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p102 p177 n135 n279 n157 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1910 h p177 p280
  let n272 : ¬ e272 x := fun p272 => c1907 h p177 p272
  let n268 : ¬ e268 x := fun p268 => c1906 h p177 p268
  let n159 : ¬ e159 x := fun p159 => c1765 h p159 p177
  let n143 : ¬ e143 x := fun p143 => c1573 h p143 p177
  let n141 : ¬ e141 x := fun p141 => c1524 h p141 p177
  let n119 : ¬ e119 x := fun p119 => c1160 h p119 p177
  let n103 : ¬ e103 x := fun p103 => c984 h p103 p177
  let n101 : ¬ e101 x := fun p101 => c935 h p101 p177
  let n95 : ¬ e95 x := fun p95 => c866 h p95 p177
  let n93 : ¬ e93 x := fun p93 => c808 h p93 p177
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4664 {x : ℕ → ℤ} (h : OddEvenBad x) : e177 x → (¬ e135 x) → e76 x → (¬ e157 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p177 n135 p76 n157 n117 n42 =>
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n39 : ¬ e39 x := fun p39 => c198 h p39 p177
  let n93 : ¬ e93 x := fun p93 => c808 h p93 p177
  let n95 : ¬ e95 x := fun p95 => c866 h p95 p177
  let n96 : ¬ e96 x := fun p96 => c894 h p96 p177
  let n101 : ¬ e101 x := fun p101 => c935 h p101 p177
  let n103 : ¬ e103 x := fun p103 => c984 h p103 p177
  let n104 : ¬ e104 x := fun p104 => c1012 h p104 p177
  let n119 : ¬ e119 x := fun p119 => c1160 h p119 p177
  let n120 : ¬ e120 x := fun p120 => c1183 h p120 p177
  let n136 : ¬ e136 x := fun p136 => c1438 h p136 p177
  let n141 : ¬ e141 x := fun p141 => c1524 h p141 p177
  let n143 : ¬ e143 x := fun p143 => c1573 h p143 p177
  let n144 : ¬ e144 x := fun p144 => c1592 h p144 p177
  let n159 : ¬ e159 x := fun p159 => c1765 h p159 p177
  let n160 : ¬ e160 x := fun p160 => c1778 h p160 p177
  let n268 : ¬ e268 x := fun p268 => c1906 h p177 p268
  let n272 : ¬ e272 x := fun p272 => c1907 h p177 p272
  let n280 : ¬ e280 x := fun p280 => c1910 h p177 p280
  let n102 : ¬ e102 x := fun p102 => c4663 h p102 p177 n135 n279 n157 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94
  let n134 : ¬ e134 x := fun p134 => c828 h p94 p134
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let p142 : e142 x := Classical.byContradiction fun n142 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let p271 : e271 x := Classical.byContradiction fun n271 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c1559 h p142 p271

theorem c4666 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → e76 x → (¬ e42 x) → False :=
  fun p309 p76 n42 =>
  let n93 : ¬ e93 x := fun p93 => c822 h p93 p309
  let n94 : ¬ e94 x := fun p94 => c842 h p94 p309
  let n95 : ¬ e95 x := fun p95 => c879 h p95 p309
  let n96 : ¬ e96 x := fun p96 => c903 h p96 p309
  let n104 : ¬ e104 x := fun p104 => c1016 h p104 p309
  let n119 : ¬ e119 x := fun p119 => c1166 h p119 p309
  let n120 : ¬ e120 x := fun p120 => c1189 h p120 p309
  c3121 h p309 n42 n120 n95 n93 n96 n119 p76 n104 n94

theorem c4678 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e303 x) → (¬ e43 x) → (¬ e151 x) → (¬ e137 x) → (¬ e177 x) → (¬ e64 x) → (¬ e40 x) → (¬ e39 x) → (¬ e119 x) → (¬ e309 x) → (¬ e109 x) → (¬ e135 x) → (¬ e77 x) → e157 x → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun p102 n303 n43 n151 n137 n177 n64 n40 n39 n119 n309 n109 n135 n77 p157 n117 n63 n42 n308 =>
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n315 : ¬ e315 x := fun p315 => c966 h p102 p315
  let n41 : ¬ e41 x := fun p41 => c2460 h p41 p102 p157
  let n173 : ¬ e173 x := fun p173 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let n189 : ¬ e189 x := fun p189 => c4176 h p189 n40 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let n121 : ¬ e121 x := fun p121 => c4412 h p121 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n175 : ¬ e175 x := fun p175 => c4444 h p175 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42
  let p44 : e44 x := Classical.byContradiction fun n44 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n123 : ¬ e123 x := fun p123 => c341 h p44 p123
  let n127 : ¬ e127 x := fun p127 => c343 h p44 p127
  let n316 : ¬ e316 x := fun p316 => c3677 h p316 n309 n307 n121 n175 n173 n137 n123 n177 n308 n135
  let n304 : ¬ e304 x := fun p304 => c4415 h n123 p304 n307 n43 n309 n175 n137 n41 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n42
  let p191 : e191 x := Classical.byContradiction fun n191 => c4534 h n41 n191 n127 n189 n80 n78 n77 n56 n54 n53 n316 n307 n304 n173 n52 n55 n175 n315 n75 n151 n43 n303 n135 n40 n39 n308 n76 n42
  let p111 : e111 x := Classical.byContradiction fun n111 => c4410 h n315 n316 n304 n111 n43 n309 n303 n175 n64 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42
  c1067 h p111 p191

theorem c4679 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e71 x) → (¬ e66 x) → (¬ e64 x) → (¬ e77 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e63 x) → (¬ e79 x) → False :=
  fun p41 n71 n66 n64 n77 n80 n78 n76 n75 n74 n73 n72 n70 n69 n63 n79 =>
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let n68 : ¬ e68 x := fun p68 => c254 h p41 p68
  c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79

theorem c4680 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e41 x) → (¬ e316 x) → (¬ e173 x) → (¬ e175 x) → (¬ e315 x) → (¬ e303 x) → (¬ e43 x) → (¬ e151 x) → (¬ e137 x) → (¬ e64 x) → (¬ e40 x) → (¬ e39 x) → (¬ e119 x) → (¬ e309 x) → (¬ e109 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n304 n41 n316 n173 n175 n315 n303 n43 n151 n137 n64 n40 n39 n119 n309 n109 n135 n77 n53 n120 n116 n115 n113 n80 n78 n76 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p44 : e44 x := Classical.byContradiction fun n44 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n127 : ¬ e127 x := fun p127 => c343 h p44 p127
  let n189 : ¬ e189 x := fun p189 => c4176 h p189 n40 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let p111 : e111 x := Classical.byContradiction fun n111 => c4410 h n315 n316 n304 n111 n43 n309 n303 n175 n64 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  c4534 h n41 n191 n127 n189 n80 n78 n77 n56 n54 n53 n316 n307 n304 n173 n52 n55 n175 n315 n75 n151 n43 n303 n135 n40 n39 n308 n76 n42

theorem c4681 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e41 x) → (¬ e316 x) → (¬ e173 x) → (¬ e175 x) → (¬ e123 x) → (¬ e315 x) → (¬ e303 x) → (¬ e43 x) → (¬ e151 x) → (¬ e137 x) → (¬ e64 x) → (¬ e40 x) → (¬ e39 x) → (¬ e119 x) → (¬ e309 x) → (¬ e109 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n41 n316 n173 n175 n123 n315 n303 n43 n151 n137 n64 n40 n39 n119 n309 n109 n135 n77 n53 n120 n116 n115 n113 n80 n78 n76 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let p304 : e304 x := Classical.byContradiction fun n304 => c4680 h n304 n41 n316 n173 n175 n315 n303 n43 n151 n137 n64 n40 n39 n119 n309 n109 n135 n77 n53 n120 n116 n115 n113 n80 n78 n76 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n117 n63 n42 n308
  c4415 h n123 p304 n307 n43 n309 n175 n137 n41 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n42

theorem c4682 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e66 x) → e41 x → (¬ e315 x) → (¬ e102 x) → (¬ e303 x) → (¬ e94 x) → (¬ e307 x) → (¬ e151 x) → (¬ e137 x) → (¬ e64 x) → (¬ e119 x) → (¬ e309 x) → (¬ e109 x) → (¬ e135 x) → (¬ e77 x) → (¬ e220 x) → (¬ e218 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e54 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n66 p41 n315 n102 n303 n94 n307 n151 n137 n64 n119 n309 n109 n135 n77 n220 n218 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n54 n117 n63 n42 n308 =>
  let n215 : ¬ e215 x := fun p215 => c263 h p41 p215
  let n110 : ¬ e110 x := fun p110 => c259 h p41 p110
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p71 : e71 x := Classical.byContradiction fun n71 => c4679 h p41 n71 n66 n64 n77 n80 n78 n76 n75 n74 n73 n72 n70 n69 n63 n79
  c4431 h n109 n119 n42 n137 p71 n64 n102 n315 n309 n307 n303 n215 n110 n94 n66 n151 n135 n220 n218 n120 n116 n115 n113 n104 n103 n101 n78 n75 n73 n72 n70 n69 n54 n308 n76 n117 n63

theorem c4683 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e315 x) → (¬ e308 x) → (¬ e102 x) → (¬ e303 x) → (¬ e94 x) → (¬ e307 x) → (¬ e151 x) → (¬ e137 x) → (¬ e64 x) → (¬ e119 x) → (¬ e309 x) → (¬ e109 x) → (¬ e135 x) → (¬ e77 x) → (¬ e220 x) → (¬ e218 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e54 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p41 n315 n308 n102 n303 n94 n307 n151 n137 n64 n119 n309 n109 n135 n77 n220 n218 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n54 n117 n63 n42 =>
  let p66 : e66 x := Classical.byContradiction fun n66 => c4682 h n66 p41 n315 n102 n303 n94 n307 n151 n137 n64 n119 n309 n109 n135 n77 n220 n218 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n54 n117 n63 n42 n308
  c252 h p41 p66

theorem c4684 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e123 x) → (¬ e41 x) → (¬ e315 x) → (¬ e121 x) → (¬ e303 x) → (¬ e43 x) → (¬ e151 x) → (¬ e137 x) → (¬ e177 x) → (¬ e64 x) → (¬ e40 x) → (¬ e39 x) → (¬ e119 x) → (¬ e309 x) → (¬ e109 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n175 n123 n41 n315 n121 n303 n43 n151 n137 n177 n64 n40 n39 n119 n309 n109 n135 n77 n53 n120 n116 n115 n113 n80 n78 n76 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n173 : ¬ e173 x := fun p173 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let p316 : e316 x := Classical.byContradiction fun n316 => c4681 h n41 n316 n173 n175 n123 n315 n303 n43 n151 n137 n64 n40 n39 n119 n309 n109 n135 n77 n53 n120 n116 n115 n113 n80 n78 n76 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n117 n63 n42 n308
  c3677 h p316 n309 n307 n121 n175 n173 n137 n123 n177 n308 n135

theorem c4685 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e315 x) → (¬ e121 x) → (¬ e102 x) → (¬ e303 x) → (¬ e94 x) → (¬ e43 x) → (¬ e151 x) → (¬ e137 x) → (¬ e177 x) → (¬ e64 x) → (¬ e40 x) → (¬ e39 x) → (¬ e119 x) → (¬ e309 x) → (¬ e109 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e220 x) → (¬ e218 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n315 n121 n102 n303 n94 n43 n151 n137 n177 n64 n40 n39 n119 n309 n109 n135 n77 n53 n220 n218 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let n41 : ¬ e41 x := fun p41 => c4683 h p41 n315 n308 n102 n303 n94 n307 n151 n137 n64 n119 n309 n109 n135 n77 n220 n218 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n54 n117 n63 n42
  let p44 : e44 x := Classical.byContradiction fun n44 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n175 : ¬ e175 x := fun p175 => c4444 h p175 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42
  let n123 : ¬ e123 x := fun p123 => c341 h p44 p123
  c4684 h n175 n123 n41 n315 n121 n303 n43 n151 n137 n177 n64 n40 n39 n119 n309 n109 n135 n77 n53 n120 n116 n115 n113 n80 n78 n76 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n117 n63 n42 n308

theorem c4686 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e43 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e42 x) → (¬ e79 x) → False :=
  fun p315 n43 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79 =>
  let n41 : ¬ e41 x := fun p41 => c270 h p41 p315
  c4411 h p315 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42

theorem c4687 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e303 x) → (¬ e94 x) → (¬ e43 x) → (¬ e151 x) → (¬ e137 x) → (¬ e177 x) → (¬ e64 x) → (¬ e40 x) → (¬ e39 x) → (¬ e119 x) → (¬ e309 x) → (¬ e109 x) → (¬ e135 x) → (¬ e77 x) → e157 x → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n303 n94 n43 n151 n137 n177 n64 n40 n39 n119 n309 n109 n135 n77 p157 n117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n315 : ¬ e315 x := fun p315 => c4686 h p315 n43 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n218 : ¬ e218 x := fun p218 => c1754 h p157 p218
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n102 : ¬ e102 x := fun p102 => c4678 h p102 n303 n43 n151 n137 n177 n64 n40 n39 n119 n309 n109 n135 n77 p157 n117 n63 n42 n308
  let n41 : ¬ e41 x := fun p41 => c4683 h p41 n315 n308 n102 n303 n94 n307 n151 n137 n64 n119 n309 n109 n135 n77 n220 n218 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n54 n117 n63 n42
  let p121 : e121 x := Classical.byContradiction fun n121 => c4685 h n315 n121 n102 n303 n94 n43 n151 n137 n177 n64 n40 n39 n119 n309 n109 n135 n77 n53 n220 n218 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n117 n63 n42 n308
  c4412 h p121 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42

theorem c4690 {x : ℕ → ℤ} (h : OddEvenBad x) : e137 x → (¬ e64 x) → (¬ e39 x) → (¬ e119 x) → (¬ e77 x) → e157 x → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → (¬ e79 x) → False :=
  fun p137 n64 n39 n119 n77 p157 n117 n63 n42 n79 =>
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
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
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n66 : ¬ e66 x := fun p66 => c571 h p66 p137
  let n93 : ¬ e93 x := fun p93 => c803 h p93 p137
  let n95 : ¬ e95 x := fun p95 => c859 h p95 p137
  let n96 : ¬ e96 x := fun p96 => c888 h p96 p137
  let p41 : e41 x := Classical.byContradiction fun n41 => c4445 h p137 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n102 : ¬ e102 x := fun p102 => c2460 h p41 p102 p157
  let p71 : e71 x := Classical.byContradiction fun n71 => c4679 h p41 n71 n66 n64 n77 n80 n78 n76 n75 n74 n73 n72 n70 n69 n63 n79
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c638 h p71 p118

theorem c4693 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e42 x) → (¬ e79 x) → False :=
  fun p309 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79 =>
  let n41 : ¬ e41 x := fun p41 => c269 h p41 p309
  let n43 : ¬ e43 x := fun p43 => c328 h p43 p309
  c4184 h p309 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42

theorem c4696 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e237 x) → (¬ e153 x) → (¬ e155 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → (¬ e235 x) → (¬ e64 x) → e117 x → (¬ e79 x) → False :=
  fun p167 n237 n153 n155 n240 n159 n151 n235 n64 p117 n79 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n236 : ¬ e236 x := fun p236 => c1818 h p167 p236
  let n238 : ¬ e238 x := fun p238 => c1819 h p167 p238
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c4699 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → e39 x → (¬ e63 x) → False :=
  fun p127 p39 n63 =>
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  c4236 h p127 p39 n111 n63

theorem c4700 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e237 x) → (¬ e304 x) → (¬ e153 x) → (¬ e155 x) → (¬ e316 x) → (¬ e127 x) → (¬ e175 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → (¬ e315 x) → (¬ e307 x) → (¬ e303 x) → (¬ e235 x) → (¬ e189 x) → (¬ e173 x) → (¬ e165 x) → (¬ e125 x) → (¬ e64 x) → (¬ e135 x) → e117 x → (¬ e308 x) → False :=
  fun n237 n304 n153 n155 n316 n127 n175 n240 n159 n151 n315 n307 n303 n235 n189 n173 n165 n125 n64 n135 p117 n308 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n167 : ¬ e167 x := fun p167 => c4696 h p167 n237 n153 n155 n240 n159 n151 n235 n64 p117 n79
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n238 : ¬ e238 x := fun p238 => c2036 h p191 p238
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c4702 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e43 x) → (¬ e215 x) → (¬ e207 x) → (¬ e203 x) → (¬ e93 x) → (¬ e85 x) → (¬ e64 x) → (¬ e40 x) → (¬ e28 x) → (¬ e109 x) → False :=
  fun p123 n43 n215 n207 n203 n93 n85 n64 n40 n28 n109 =>
  let n31 : ¬ e31 x := fun p31 => c151 h p31 p123
  let n87 : ¬ e87 x := fun p87 => c778 h p87 p123
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  let n204 : ¬ e204 x := fun p204 => c1225 h p123 p204
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  let n216 : ¬ e216 x := fun p216 => c1228 h p123 p216
  c3035 h n204 n215 n28 n216 n85 n31 n40 n93 n208 n43 n95 n87 n64 n109 n203 n111 n207

theorem c4706 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e53 x) → (¬ e41 x) → (¬ e127 x) → (¬ e189 x) → (¬ e304 x) → (¬ e316 x) → (¬ e173 x) → (¬ e77 x) → (¬ e175 x) → (¬ e40 x) → (¬ e307 x) → (¬ e303 x) → (¬ e64 x) → (¬ e315 x) → (¬ e43 x) → (¬ e151 x) → (¬ e39 x) → (¬ e135 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n53 n41 n127 n189 n304 n316 n173 n77 n175 n40 n307 n303 n64 n315 n43 n151 n39 n135 n80 n78 n76 n75 n56 n55 n54 n52 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c4534 h n41 n191 n127 n189 n80 n78 n77 n56 n54 n53 n316 n307 n304 n173 n52 n55 n175 n315 n75 n151 n43 n303 n135 n40 n39 n308 n76 n42
  let p44 : e44 x := Classical.byContradiction fun n44 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n28 : ¬ e28 x := fun p28 => c121 h p28 p44
  c4174 h p191 n236 p44 n127 n40 n64 n151 n135 n43 n28

theorem c4708 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e237 x) → (¬ e155 x) → (¬ e153 x) → (¬ e235 x) → (¬ e64 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → e117 x → (¬ e79 x) → False :=
  fun p125 n237 n155 n153 n235 n64 n240 n159 n151 p117 n79 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n236 : ¬ e236 x := fun p236 => c1262 h p125 p236
  let n238 : ¬ e238 x := fun p238 => c1263 h p125 p238
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c4712 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e237 x) → (¬ e155 x) → (¬ e153 x) → (¬ e235 x) → (¬ e64 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → e117 x → (¬ e79 x) → False :=
  fun p165 n237 n155 n153 n235 n64 n240 n159 n151 p117 n79 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n236 : ¬ e236 x := fun p236 => c1801 h p165 p236
  let n238 : ¬ e238 x := fun p238 => c1802 h p165 p238
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c4715 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → (¬ e153 x) → (¬ e235 x) → (¬ e64 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → e117 x → (¬ e79 x) → False :=
  fun p189 n153 n235 n64 n240 n159 n151 p117 n79 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n155 : ¬ e155 x := fun p155 => c1735 h p155 p189
  let n236 : ¬ e236 x := fun p236 => c2022 h p189 p236
  let n238 : ¬ e238 x := fun p238 => c2023 h p189 p238
  let n237 : ¬ e237 x := fun p237 => c2660 h p117 p189 p237
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c4716 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e153 x) → (¬ e235 x) → (¬ e64 x) → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e151 x) → (¬ e135 x) → (¬ e239 x) → (¬ e158 x) → (¬ e157 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e73 x) → (¬ e70 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e42 x) → (¬ e79 x) → False :=
  fun p173 n153 n235 n64 n240 n43 n159 n151 n135 n239 n158 n157 n78 n76 n75 n73 n70 n55 n54 n52 n42 n79 =>
  let n141 : ¬ e141 x := fun p141 => c1522 h p141 p173
  let n143 : ¬ e143 x := fun p143 => c1571 h p143 p173
  let n144 : ¬ e144 x := fun p144 => c1590 h p144 p173
  let n155 : ¬ e155 x := fun p155 => c1728 h p155 p173
  let n160 : ¬ e160 x := fun p160 => c1776 h p160 p173
  let n232 : ¬ e232 x := fun p232 => c1852 h p173 p232
  let n236 : ¬ e236 x := fun p236 => c1853 h p173 p236
  let n238 : ¬ e238 x := fun p238 => c1854 h p173 p238
  let p231 : e231 x := Classical.byContradiction fun n231 => c4476 h p173 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c2114 h p231 p237

theorem c4717 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e237 x) → (¬ e304 x) → (¬ e155 x) → (¬ e316 x) → (¬ e173 x) → (¬ e153 x) → (¬ e235 x) → (¬ e175 x) → (¬ e307 x) → (¬ e303 x) → (¬ e64 x) → (¬ e240 x) → (¬ e315 x) → (¬ e159 x) → (¬ e151 x) → (¬ e135 x) → e117 x → (¬ e308 x) → False :=
  fun n237 n304 n155 n316 n173 n153 n235 n175 n307 n303 n64 n240 n315 n159 n151 n135 p117 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n189 : ¬ e189 x := fun p189 => c4715 h p189 n153 n235 n64 n240 n159 n151 p117 n79
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n125 : ¬ e125 x := fun p125 => c4708 h p125 n237 n155 n153 n235 n64 n240 n159 n151 p117 n79
  let n165 : ¬ e165 x := fun p165 => c4712 h p165 n237 n155 n153 n235 n64 n240 n159 n151 p117 n79
  let p127 : e127 x := Classical.byContradiction fun n127 => c4700 h n237 n304 n153 n155 n316 n127 n175 n240 n159 n151 n315 n307 n303 n235 n189 n173 n165 n125 n64 n135 p117 n308
  let n236 : ¬ e236 x := fun p236 => c1293 h p127 p236
  let n238 : ¬ e238 x := fun p238 => c1294 h p127 p238
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c4718 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e150 x) → (¬ e66 x) → (¬ e156 x) → (¬ e154 x) → (¬ e155 x) → (¬ e153 x) → (¬ e159 x) → (¬ e151 x) → (¬ e158 x) → (¬ e157 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e63 x) → False :=
  fun p167 n150 n66 n156 n154 n155 n153 n159 n151 n158 n157 n78 n75 n72 n69 n63 =>
  let n152 : ¬ e152 x := fun p152 => c1688 h p152 p167
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4719 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e150 x) → (¬ e66 x) → (¬ e156 x) → (¬ e154 x) → (¬ e155 x) → (¬ e153 x) → (¬ e159 x) → (¬ e151 x) → (¬ e158 x) → (¬ e157 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e63 x) → False :=
  fun p191 n150 n66 n156 n154 n155 n153 n159 n151 n158 n157 n78 n75 n72 n69 n63 =>
  let n152 : ¬ e152 x := fun p152 => c1692 h p152 p191
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4720 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e150 x) → (¬ e66 x) → (¬ e156 x) → (¬ e154 x) → (¬ e155 x) → (¬ e153 x) → (¬ e159 x) → (¬ e151 x) → (¬ e158 x) → (¬ e157 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e63 x) → False :=
  fun p125 n150 n66 n156 n154 n155 n153 n159 n151 n158 n157 n78 n75 n72 n69 n63 =>
  let n152 : ¬ e152 x := fun p152 => c1252 h p125 p152
  let n160 : ¬ e160 x := fun p160 => c1256 h p125 p160
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4721 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e150 x) → (¬ e66 x) → (¬ e156 x) → (¬ e154 x) → (¬ e155 x) → (¬ e153 x) → (¬ e159 x) → (¬ e151 x) → (¬ e158 x) → (¬ e157 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e63 x) → False :=
  fun p165 n150 n66 n156 n154 n155 n153 n159 n151 n158 n157 n78 n75 n72 n69 n63 =>
  let n152 : ¬ e152 x := fun p152 => c1687 h p152 p165
  let n160 : ¬ e160 x := fun p160 => c1774 h p160 p165
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4722 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e155 x) → (¬ e316 x) → (¬ e173 x) → (¬ e153 x) → (¬ e235 x) → (¬ e175 x) → (¬ e307 x) → (¬ e303 x) → (¬ e64 x) → (¬ e240 x) → (¬ e315 x) → (¬ e159 x) → (¬ e151 x) → (¬ e135 x) → e117 x → (¬ e63 x) → (¬ e308 x) → False :=
  fun n304 n155 n316 n173 n153 n235 n175 n307 n303 n64 n240 n315 n159 n151 n135 p117 n63 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n189 : ¬ e189 x := fun p189 => c4715 h p189 n153 n235 n64 n240 n159 n151 p117 n79
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let p237 : e237 x := Classical.byContradiction fun n237 => c4717 h n237 n304 n155 n316 n173 n153 n235 n175 n307 n303 n64 n240 n315 n159 n151 n135 p117 n308
  let n154 : ¬ e154 x := fun p154 => c1721 h p154 p237
  let n156 : ¬ e156 x := fun p156 => c1748 h p156 p237
  let n66 : ¬ e66 x := fun p66 => c2533 h p66 p117 p237
  let n150 : ¬ e150 x := fun p150 => c2657 h p117 p150 p237
  let n167 : ¬ e167 x := fun p167 => c4718 h p167 n150 n66 n156 n154 n155 n153 n159 n151 n158 n157 n78 n75 n72 n69 n63
  let n191 : ¬ e191 x := fun p191 => c4719 h p191 n150 n66 n156 n154 n155 n153 n159 n151 n158 n157 n78 n75 n72 n69 n63
  let n125 : ¬ e125 x := fun p125 => c4720 h p125 n150 n66 n156 n154 n155 n153 n159 n151 n158 n157 n78 n75 n72 n69 n63
  let n165 : ¬ e165 x := fun p165 => c4721 h p165 n150 n66 n156 n154 n155 n153 n159 n151 n158 n157 n78 n75 n72 n69 n63
  let p127 : e127 x := Classical.byContradiction fun n127 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n152 : ¬ e152 x := fun p152 => c1282 h p127 p152
  let n160 : ¬ e160 x := fun p160 => c1286 h p127 p160
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4723 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e235 x) → (¬ e175 x) → (¬ e121 x) → (¬ e123 x) → (¬ e307 x) → (¬ e303 x) → (¬ e177 x) → (¬ e64 x) → (¬ e43 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n153 n235 n175 n121 n123 n307 n303 n177 n64 n43 n151 n137 n135 n309 p117 n63 n42 n308 =>
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n189 : ¬ e189 x := fun p189 => c4715 h p189 n153 n235 n64 n240 n159 n151 p117 n79
  let n173 : ¬ e173 x := fun p173 => c4716 h p173 n153 n235 n64 n240 n43 n159 n151 n135 n239 n158 n157 n78 n76 n75 n73 n70 n55 n54 n52 n42 n79
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n155 : ¬ e155 x := fun p155 => c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c4722 h n304 n155 n316 n173 n153 n235 n175 n307 n303 n64 n240 n315 n159 n151 n135 p117 n63 n308
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n66 : ¬ e66 x := fun p66 => c579 h p66 p179
  let n152 : ¬ e152 x := fun p152 => c1691 h p152 p179
  let n156 : ¬ e156 x := fun p156 => c1746 h p156 p179
  let n160 : ¬ e160 x := fun p160 => c1779 h p160 p179
  let n236 : ¬ e236 x := fun p236 => c1921 h p179 p236
  let n238 : ¬ e238 x := fun p238 => c1922 h p179 p238
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n154 : ¬ e154 x := fun p154 => c1721 h p154 p237
  let n150 : ¬ e150 x := fun p150 => c2657 h p117 p150 p237
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4724 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e175 x) → (¬ e40 x) → (¬ e121 x) → (¬ e123 x) → (¬ e307 x) → (¬ e177 x) → (¬ e64 x) → (¬ e43 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e157 x) → (¬ e76 x) → (¬ e75 x) → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun p153 n175 n40 n121 n123 n307 n177 n64 n43 n137 n135 n309 n157 n76 n75 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n173 : ¬ e173 x := fun p173 => c4603 h p173 p153 n64 n79 n76
  c4602 h n173 n121 n307 n75 n123 n43 n137 n175 p153 n135 n309 n177 n64 n40 n308 n76 n157 n63 n42

theorem c4725 {x : ℕ → ℤ} (h : OddEvenBad x) : e235 x → (¬ e240 x) → (¬ e159 x) → (¬ e137 x) → e117 x → (¬ e79 x) → False :=
  fun p235 n240 n159 n137 p117 n79 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n46 : ¬ e46 x := fun p46 => c377 h p46 p235
  let n49 : ¬ e49 x := fun p49 => c395 h p49 p235
  c3833 h p235 n157 n239 n240 n159 n79 n137 n49 n76 n46

theorem c4726 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e121 x) → (¬ e307 x) → (¬ e123 x) → (¬ e303 x) → (¬ e177 x) → (¬ e64 x) → (¬ e43 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n175 n121 n307 n123 n303 n177 n64 n43 n151 n137 n135 n309 p117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let p153 : e153 x := Classical.byContradiction fun n153 => c4723 h n153 n235 n175 n121 n123 n307 n303 n177 n64 n43 n151 n137 n135 n309 p117 n63 n42 n308
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n173 : ¬ e173 x := fun p173 => c4603 h p173 p153 n64 n79 n76
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let p40 : e40 x := Classical.byContradiction fun n40 => c4724 h p153 n175 n40 n121 n123 n307 n177 n64 n43 n137 n135 n309 n157 n76 n75 n63 n42 n308
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n167 : ¬ e167 x := fun p167 => c4455 h p167 n191 n64 p153 n79 n76
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let n165 : ¬ e165 x := fun p165 => c233 h p40 p165
  let n127 : ¬ e127 x := fun p127 => c4502 h p127 p40 n64 n235 n137 n151 n46
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  c2458 h p40 p179 p304

theorem c4727 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → e175 x → (¬ e64 x) → (¬ e235 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → e117 x → (¬ e63 x) → (¬ e79 x) → False :=
  fun n153 p175 n64 n235 n240 n159 n151 p117 n63 n79 =>
  let n238 : ¬ e238 x := fun p238 => c1876 h p175 p238
  let n236 : ¬ e236 x := fun p236 => c1875 h p175 p236
  let n160 : ¬ e160 x := fun p160 => c1777 h p160 p175
  let n156 : ¬ e156 x := fun p156 => c1745 h p156 p175
  let n155 : ¬ e155 x := fun p155 => c1729 h p155 p175
  let n152 : ¬ e152 x := fun p152 => c1690 h p152 p175
  let n66 : ¬ e66 x := fun p66 => c578 h p66 p175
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
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n154 : ¬ e154 x := fun p154 => c1721 h p154 p237
  let n150 : ¬ e150 x := fun p150 => c2657 h p117 p150 p237
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4728 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e64 x) → (¬ e235 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → e117 x → (¬ e63 x) → (¬ e79 x) → False :=
  fun p175 n64 n235 n240 n159 n151 p117 n63 n79 =>
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n199 : ¬ e199 x := fun p199 => c1871 h p175 p199
  let n256 : ¬ e256 x := fun p256 => c1878 h p175 p256
  let n258 : ¬ e258 x := fun p258 => c1879 h p175 p258
  let n260 : ¬ e260 x := fun p260 => c1880 h p175 p260
  let p153 : e153 x := Classical.byContradiction fun n153 => c4727 h n153 p175 n64 n235 n240 n159 n151 p117 n63 n79
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c4729 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → e121 x → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → (¬ e239 x) → (¬ e158 x) → (¬ e157 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e42 x) → (¬ e79 x) → False :=
  fun p237 p121 n240 n43 n159 n39 n135 n239 n158 n157 n78 n76 n75 n55 n54 n52 n42 n79 =>
  let n228 : ¬ e228 x := fun p228 => c1203 h p121 p228
  let n160 : ¬ e160 x := fun p160 => c1201 h p121 p160
  let n144 : ¬ e144 x := fun p144 => c1197 h p121 p144
  let n143 : ¬ e143 x := fun p143 => c1196 h p121 p143
  let n141 : ¬ e141 x := fun p141 => c1195 h p121 p141
  let n40 : ¬ e40 x := fun p40 => c227 h p40 p121
  let n231 : ¬ e231 x := fun p231 => c2114 h p231 p237
  let n232 : ¬ e232 x := fun p232 => c2118 h p232 p237
  c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42


end Erdos789.Ten
