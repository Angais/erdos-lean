import ErdosNotes.P789.Ten.Deduce05

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c3985 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → e239 x → (¬ e119 x) → (¬ e95 x) → (¬ e94 x) → (¬ e39 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p165 p239 n119 n95 n94 n39 n117 n42 =>
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n93 : ¬ e93 x := fun p93 => c806 h p93 p165
  let n96 : ¬ e96 x := fun p96 => c890 h p96 p165
  let n120 : ¬ e120 x := fun p120 => c1179 h p120 p165
  c3055 h p239 n117 n120 n119 n103 n101 n96 n95 n78 n42 n39 n93 n102 n104 n94

theorem c3986 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e189 x) → (¬ e111 x) → (¬ e75 x) → (¬ e125 x) → (¬ e127 x) → (¬ e191 x) → (¬ e119 x) → (¬ e175 x) → (¬ e95 x) → (¬ e316 x) → (¬ e304 x) → (¬ e159 x) → (¬ e151 x) → (¬ e157 x) → (¬ e135 x) → e41 x → (¬ e39 x) → (¬ e303 x) → (¬ e308 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p239 n189 n111 n75 n125 n127 n191 n119 n175 n95 n316 n304 n159 n151 n157 n135 p41 n39 n303 n308 n117 n153 n63 n42 =>
  let n315 : ¬ e315 x := fun p315 => c270 h p41 p315
  let n309 : ¬ e309 x := fun p309 => c269 h p41 p309
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n167 : ¬ e167 x := fun p167 => c3984 h p167 p239 n111 n75 n119 n159 n115 n151 n157 n135 p41 n117 n153 n63
  let n165 : ¬ e165 x := fun p165 => c3985 h p165 p239 n119 n95 n94 n39 n117 n42
  let p173 : e173 x := Classical.byContradiction fun n173 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n93 : ¬ e93 x := fun p93 => c807 h p93 p173
  let n96 : ¬ e96 x := fun p96 => c892 h p96 p173
  let n120 : ¬ e120 x := fun p120 => c1181 h p120 p173
  c3055 h p239 n117 n120 n119 n103 n101 n96 n95 n78 n42 n39 n93 n102 n104 n94

theorem c3988 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → e239 x → (¬ e94 x) → e189 x → False :=
  fun n93 p239 n94 p189 =>
  let p104 : e104 x := Classical.byContradiction fun n104 => c3077 h p239 p189 n93 n104 n94
  c1014 h p104 p239

theorem c3989 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → (¬ e137 x) → (¬ e151 x) → (¬ e157 x) → e41 x → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p189 n137 n151 n157 p41 n76 n117 n153 n46 =>
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n49 : ¬ e49 x := fun p49 => c249 h p41 p49
  let n93 : ¬ e93 x := fun p93 => c809 h p93 p189
  let p239 : e239 x := Classical.byContradiction fun n239 => c3811 h n239 n157 p189 n151 n137 n49 n76 n117 n153 n46
  c3988 h n93 p239 n94 p189

theorem c3991 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e70 x) → (¬ e240 x) → (¬ e238 x) → (¬ e236 x) → (¬ e119 x) → (¬ e64 x) → (¬ e159 x) → (¬ e155 x) → (¬ e137 x) → (¬ e79 x) → (¬ e151 x) → (¬ e157 x) → e41 x → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n239 n70 n240 n238 n236 n119 n64 n159 n155 n137 n79 n151 n157 p41 n76 n117 n153 n46 =>
  let n73 : ¬ e73 x := fun p73 => c255 h p41 p73
  let n49 : ¬ e49 x := fun p49 => c249 h p41 p49
  let p235 : e235 x := Classical.byContradiction fun n235 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  c3833 h p235 n157 n239 n240 n159 n79 n137 n49 n76 n46

theorem c3992 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e119 x) → (¬ e64 x) → (¬ e95 x) → (¬ e159 x) → (¬ e155 x) → (¬ e137 x) → (¬ e79 x) → (¬ e115 x) → (¬ e151 x) → (¬ e157 x) → e41 x → (¬ e39 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p125 n119 n64 n95 n159 n155 n137 n79 n115 n151 n157 p41 n39 n76 n117 n153 n46 n42 =>
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n93 : ¬ e93 x := fun p93 => c800 h p93 p125
  let n96 : ¬ e96 x := fun p96 => c884 h p96 p125
  let n101 : ¬ e101 x := fun p101 => c925 h p101 p125
  let n103 : ¬ e103 x := fun p103 => c971 h p103 p125
  let n104 : ¬ e104 x := fun p104 => c996 h p104 p125
  let n120 : ¬ e120 x := fun p120 => c1170 h p120 p125
  let n236 : ¬ e236 x := fun p236 => c1262 h p125 p236
  let n238 : ¬ e238 x := fun p238 => c1263 h p125 p238
  let n240 : ¬ e240 x := fun p240 => c1264 h p125 p240
  let n70 : ¬ e70 x := fun p70 => c3845 h p70 p125 n157 n115 n151 n117 n153
  let p239 : e239 x := Classical.byContradiction fun n239 => c3991 h n239 n70 n240 n238 n236 n119 n64 n159 n155 n137 n79 n151 n157 p41 n76 n117 n153 n46
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94

theorem c3993 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e119 x) → (¬ e64 x) → (¬ e159 x) → (¬ e155 x) → (¬ e137 x) → (¬ e79 x) → (¬ e151 x) → (¬ e157 x) → (¬ e135 x) → e41 x → (¬ e39 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p127 n119 n64 n159 n155 n137 n79 n151 n157 n135 p41 n39 n76 n117 n153 n46 n42 =>
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n136 : ¬ e136 x := fun p136 => c1276 h p127 p136
  let n143 : ¬ e143 x := fun p143 => c1279 h p127 p143
  let n144 : ¬ e144 x := fun p144 => c1280 h p127 p144
  let n160 : ¬ e160 x := fun p160 => c1286 h p127 p160
  let n236 : ¬ e236 x := fun p236 => c1293 h p127 p236
  let n238 : ¬ e238 x := fun p238 => c1294 h p127 p238
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n70 : ¬ e70 x := fun p70 => c3841 h p70 n157 p127 n117 n153
  let p239 : e239 x := Classical.byContradiction fun n239 => c3991 h n239 n70 n240 n238 n236 n119 n64 n159 n155 n137 n79 n151 n157 p41 n76 n117 n153 n46
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n141 : ¬ e141 x := fun p141 => c1536 h p141 p239
  let n142 : ¬ e142 x := fun p142 => c1558 h p142 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4009 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → (¬ e154 x) → (¬ e75 x) → e64 x → (¬ e159 x) → (¬ e155 x) → (¬ e79 x) → (¬ e151 x) → (¬ e157 x) → e41 x → (¬ e76 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → False :=
  fun p179 n154 n75 p64 n159 n155 n79 n151 n157 p41 n76 n153 n46 n63 =>
  let n152 : ¬ e152 x := fun p152 => c1691 h p152 p179
  let n156 : ¬ e156 x := fun p156 => c1746 h p156 p179
  let n160 : ¬ e160 x := fun p160 => c1779 h p160 p179
  c3973 h n75 n154 n160 n156 n152 p64 n155 n159 n79 n151 n157 p41 n76 n153 n46 n63

theorem c4010 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e179 x) → (¬ e240 x) → (¬ e173 x) → (¬ e158 x) → (¬ e75 x) → (¬ e175 x) → e64 x → (¬ e159 x) → (¬ e137 x) → (¬ e79 x) → (¬ e123 x) → (¬ e43 x) → (¬ e157 x) → (¬ e135 x) → (¬ e309 x) → (¬ e307 x) → (¬ e134 x) → (¬ e40 x) → (¬ e39 x) → (¬ e121 x) → (¬ e308 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p304 n179 n240 n173 n158 n75 n175 p64 n159 n137 n79 n123 n43 n157 n135 n309 n307 n134 n40 n39 n121 n308 n76 n42 =>
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n143 : ¬ e143 x := fun p143 => c3793 h p304 n309 n179 p143 n135 n308
  let p177 : e177 x := Classical.byContradiction fun n177 => c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177
  let n136 : ¬ e136 x := fun p136 => c1438 h p136 p177
  let n141 : ¬ e141 x := fun p141 => c1524 h p141 p177
  let n144 : ¬ e144 x := fun p144 => c1592 h p144 p177
  let n160 : ¬ e160 x := fun p160 => c1778 h p160 p177
  let n228 : ¬ e228 x := fun p228 => c1901 h p177 p228
  let n232 : ¬ e232 x := fun p232 => c1902 h p177 p232
  let p142 : e142 x := Classical.byContradiction fun n142 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let n239 : ¬ e239 x := fun p239 => c1558 h p142 p239
  c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76

theorem c4018 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → e304 x → e239 x → (¬ e119 x) → (¬ e95 x) → (¬ e94 x) → (¬ e39 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p179 p304 p239 n119 n95 n94 n39 n117 n42 =>
  let n118 : ¬ e118 x := fun p118 => c1145 h p118 p239
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n120 : ¬ e120 x := fun p120 => c1184 h p120 p179
  let n93 : ¬ e93 x := fun p93 => c2617 h p93 p179 p304
  let n96 : ¬ e96 x := fun p96 => c2633 h p96 p179 p304
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c4019 {x : ℕ → ℤ} (h : OddEvenBad x) : e177 x → e239 x → (¬ e119 x) → (¬ e95 x) → (¬ e94 x) → (¬ e39 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p177 p239 n119 n95 n94 n39 n117 n42 =>
  let n118 : ¬ e118 x := fun p118 => c1145 h p118 p239
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n93 : ¬ e93 x := fun p93 => c808 h p93 p177
  let n96 : ¬ e96 x := fun p96 => c894 h p96 p177
  let n120 : ¬ e120 x := fun p120 => c1183 h p120 p177
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c4030 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → e123 x → (¬ e157 x) → e41 x → (¬ e153 x) → (¬ e63 x) → False :=
  fun p239 p123 n157 p41 n153 n63 =>
  let n160 : ¬ e160 x := fun p160 => c1224 h p123 p160
  let n159 : ¬ e159 x := fun p159 => c1223 h p123 p159
  let n156 : ¬ e156 x := fun p156 => c1222 h p123 p156
  let n155 : ¬ e155 x := fun p155 => c1221 h p123 p155
  let n152 : ¬ e152 x := fun p152 => c1220 h p123 p152
  let n151 : ¬ e151 x := fun p151 => c1219 h p123 p151
  let n78 : ¬ e78 x := fun p78 => c709 h p78 p123
  let n72 : ¬ e72 x := fun p72 => c645 h p72 p123
  let n150 : ¬ e150 x := fun p150 => c261 h p41 p150
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n69 : ¬ e69 x := fun p69 => c619 h p69 p239
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  let n154 : ¬ e154 x := fun p154 => c1722 h p154 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4034 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → (¬ e79 x) → (¬ e77 x) → e157 x → e41 x → (¬ e76 x) → (¬ e46 x) → False :=
  fun p64 n79 n77 p157 p41 n76 n46 =>
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  let n49 : ¬ e49 x := fun p49 => c249 h p41 p49
  let n48 : ¬ e48 x := fun p48 => c248 h p41 p48
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n59 : ¬ e59 x := fun p59 => c2502 h p59 p64 p157
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c4035 {x : ℕ → ℤ} (h : OddEvenBad x) : e151 x → (¬ e77 x) → e157 x → e41 x → (¬ e76 x) → (¬ e117 x) → (¬ e46 x) → (¬ e63 x) → False :=
  fun p151 n77 p157 p41 n76 n117 n46 n63 =>
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n110 : ¬ e110 x := fun p110 => c259 h p41 p110
  let n74 : ¬ e74 x := fun p74 => c256 h p41 p74
  let n73 : ¬ e73 x := fun p73 => c255 h p41 p73
  let n68 : ¬ e68 x := fun p68 => c254 h p41 p68
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let n79 : ¬ e79 x := fun p79 => c732 h p79 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n64 : ¬ e64 x := fun p64 => c4034 h p64 n79 n77 p157 p41 n76 n46
  let p71 : e71 x := Classical.byContradiction fun n71 => c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79
  let n114 : ¬ e114 x := fun p114 => c637 h p71 p114
  let n118 : ¬ e118 x := fun p118 => c638 h p71 p118
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c4045 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → (¬ e75 x) → (¬ e157 x) → (¬ e280 x) → (¬ e278 x) → (¬ e276 x) → (¬ e160 x) → (¬ e159 x) → (¬ e156 x) → (¬ e155 x) → (¬ e152 x) → (¬ e151 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e79 x) → e41 x → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → False :=
  fun p64 n75 n157 n280 n278 n276 n160 n159 n156 n155 n152 n151 n119 n115 n111 n79 p41 n76 n117 n153 n46 n63 =>
  let n154 : ¬ e154 x := fun p154 => c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153
  c3973 h n75 n154 n160 n156 n152 p64 n155 n159 n79 n151 n157 p41 n76 n153 n46 n63

theorem c4047 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e317 x) → (¬ e195 x) → (¬ e193 x) → (¬ e181 x) → (¬ e145 x) → (¬ e183 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e304 x) → (¬ e143 x) → (¬ e141 x) → e151 x → (¬ e303 x) → (¬ e153 x) → False :=
  fun n317 n195 n193 n181 n145 n183 n318 n314 n312 n306 n304 n143 n141 p151 n303 n153 =>
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let p311 : e311 x := Classical.byContradiction fun n311 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n147 : ¬ e147 x := fun p147 => c1628 h p147 p311
  c3608 h p311 n193 n317 n147 n318 n314 n306 p151 n153 n145

theorem c4048 {x : ℕ → ℤ} (h : OddEvenBad x) : e53 x → (¬ e96 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e93 x) → (¬ e75 x) → (¬ e54 x) → (¬ e39 x) → (¬ e95 x) → (¬ e120 x) → (¬ e119 x) → (¬ e78 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p53 n96 n104 n103 n101 n93 n75 n54 n39 n95 n120 n119 n78 n117 n42 =>
  let n102 : ¬ e102 x := fun p102 => c435 h p53 p102
  c3853 h p53 n102 n75 n78 n54 n120 n119 n104 n103 n101 n96 n95 n93 n39 n117 n42

theorem c4051 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → e77 x → (¬ e40 x) → (¬ e93 x) → (¬ e103 x) → (¬ e101 x) → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e95 x) → (¬ e220 x) → (¬ e119 x) → (¬ e79 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117 =>
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n208 : ¬ e208 x := fun p208 => c833 h p94 p208
  let n212 : ¬ e212 x := fun p212 => c834 h p94 p212
  let n211 : ¬ e211 x := fun p211 => c2604 h p77 p94 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c4052 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e40 x) → (¬ e96 x) → (¬ e93 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e75 x) → (¬ e43 x) → (¬ e95 x) → (¬ e44 x) → (¬ e220 x) → (¬ e159 x) → (¬ e120 x) → (¬ e119 x) → (¬ e116 x) → (¬ e115 x) → (¬ e112 x) → (¬ e111 x) → (¬ e80 x) → (¬ e78 x) → (¬ e72 x) → (¬ e66 x) → (¬ e79 x) → (¬ e41 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n39 n40 n96 n93 n113 n104 n103 n101 n69 n56 n55 n54 n52 n75 n43 n95 n44 n220 n159 n120 n119 n116 n115 n112 n111 n80 n78 n72 n66 n79 n41 n76 n117 n63 n42 =>
  let n53 : ¬ e53 x := fun p53 => c4048 h p53 n96 n104 n103 n101 n93 n75 n54 n39 n95 n120 n119 n78 n117 n42
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n110 : ¬ e110 x := fun p110 => c950 h p102 p110
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  let n109 : ¬ e109 x := fun p109 => c3755 h p102 n159 n119 p109 n117
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c4053 {x : ℕ → ℤ} (h : OddEvenBad x) : e71 x → (¬ e110 x) → (¬ e109 x) → (¬ e113 x) → (¬ e69 x) → (¬ e75 x) → (¬ e120 x) → (¬ e119 x) → (¬ e116 x) → (¬ e115 x) → (¬ e112 x) → (¬ e111 x) → (¬ e78 x) → (¬ e72 x) → (¬ e66 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun p71 n110 n109 n113 n69 n75 n120 n119 n116 n115 n112 n111 n78 n72 n66 n117 n63 =>
  let n114 : ¬ e114 x := fun p114 => c637 h p71 p114
  let n118 : ¬ e118 x := fun p118 => c638 h p71 p118
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c4056 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e70 x) → (¬ e127 x) → (¬ e304 x) → (¬ e155 x) → (¬ e316 x) → (¬ e240 x) → (¬ e315 x) → (¬ e307 x) → (¬ e235 x) → (¬ e165 x) → (¬ e125 x) → (¬ e109 x) → (¬ e159 x) → (¬ e309 x) → (¬ e175 x) → (¬ e115 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n239 n70 n127 n304 n155 n316 n240 n315 n307 n235 n165 n125 n109 n159 n309 n175 n115 n119 n64 n151 n79 n157 n135 n303 n308 n76 n117 n153 =>
  let n167 : ¬ e167 x := fun p167 => c3815 h n235 n70 n64 n239 n157 p167 n151 n76 n117 n153
  let n191 : ¬ e191 x := fun p191 => c3902 h p191 n64 n119 n115 n235 n240 n159 n239 n79 n155 n151 n157 n76 n117 n153
  c3930 h n307 n167 n165 n191 n125 n155 n239 n79 n127 n159 n175 n151 n309 n235 n109 n64 n316 n304 n315 n157 n135 n303 n308 n76 n117 n153

theorem c4057 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e72 x) → (¬ e69 x) → (¬ e118 x) → e239 x → (¬ e120 x) → e39 x → (¬ e78 x) → (¬ e111 x) → (¬ e115 x) → (¬ e75 x) → (¬ e119 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun p191 n72 n69 n118 p239 n120 p39 n78 n111 n115 n75 n119 n117 n63 =>
  let n114 : ¬ e114 x := fun p114 => c1109 h p114 p239
  let n113 : ¬ e113 x := fun p113 => c1101 h p113 p239
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n109 : ¬ e109 x := fun p109 => c188 h p39 p109
  let n66 : ¬ e66 x := fun p66 => c181 h p39 p66
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n116 : ¬ e116 x := fun p116 => c1137 h p116 p191
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c4058 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e72 x) → (¬ e69 x) → (¬ e118 x) → e239 x → (¬ e120 x) → (¬ e127 x) → (¬ e304 x) → (¬ e316 x) → e39 x → (¬ e78 x) → (¬ e175 x) → (¬ e111 x) → (¬ e115 x) → (¬ e75 x) → (¬ e119 x) → (¬ e151 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun n72 n69 n118 p239 n120 n127 n304 n316 p39 n78 n175 n111 n115 n75 n119 n151 n135 n303 n308 n117 n63 =>
  let n114 : ¬ e114 x := fun p114 => c1109 h p114 p239
  let n113 : ¬ e113 x := fun p113 => c1101 h p113 p239
  let n315 : ¬ e315 x := fun p315 => c210 h p39 p315
  let n307 : ¬ e307 x := fun p307 => c208 h p39 p307
  let n189 : ¬ e189 x := fun p189 => c199 h p39 p189
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n109 : ¬ e109 x := fun p109 => c188 h p39 p109
  let n66 : ¬ e66 x := fun p66 => c181 h p39 p66
  let n191 : ¬ e191 x := fun p191 => c4057 h p191 n72 n69 n118 p239 n120 p39 n78 n111 n115 n75 n119 n117 n63
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n112 : ¬ e112 x := fun p112 => c1083 h p112 p167
  let n116 : ¬ e116 x := fun p116 => c1136 h p116 p167
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c4059 {x : ℕ → ℤ} (h : OddEvenBad x) : e72 x → (¬ e127 x) → (¬ e304 x) → (¬ e316 x) → (¬ e315 x) → (¬ e307 x) → (¬ e189 x) → (¬ e173 x) → (¬ e165 x) → (¬ e125 x) → (¬ e175 x) → (¬ e151 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → False :=
  fun p72 n127 n304 n316 n315 n307 n189 n173 n165 n125 n175 n151 n135 n303 n308 =>
  let n167 : ¬ e167 x := fun p167 => c653 h p72 p167
  let n191 : ¬ e191 x := fun p191 => c654 h p72 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4060 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e120 x) → (¬ e127 x) → (¬ e304 x) → (¬ e316 x) → e39 x → (¬ e78 x) → (¬ e175 x) → (¬ e111 x) → (¬ e115 x) → (¬ e75 x) → (¬ e119 x) → (¬ e151 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun p239 n120 n127 n304 n316 p39 n78 n175 n111 n115 n75 n119 n151 n135 n303 n308 n117 n63 =>
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let n189 : ¬ e189 x := fun p189 => c199 h p39 p189
  let n307 : ¬ e307 x := fun p307 => c208 h p39 p307
  let n315 : ¬ e315 x := fun p315 => c210 h p39 p315
  let n72 : ¬ e72 x := fun p72 => c4059 h p72 n127 n304 n316 n315 n307 n189 n173 n165 n125 n175 n151 n135 n303 n308
  let n69 : ¬ e69 x := fun p69 => c619 h p69 p239
  let n118 : ¬ e118 x := fun p118 => c1145 h p118 p239
  c4058 h n72 n69 n118 p239 n120 n127 n304 n316 p39 n78 n175 n111 n115 n75 n119 n151 n135 n303 n308 n117 n63

theorem c4065 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e240 x) → (¬ e315 x) → (¬ e70 x) → (¬ e155 x) → (¬ e165 x) → (¬ e316 x) → (¬ e125 x) → (¬ e109 x) → (¬ e307 x) → (¬ e127 x) → (¬ e304 x) → (¬ e159 x) → (¬ e309 x) → (¬ e175 x) → (¬ e115 x) → (¬ e137 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n239 n240 n315 n70 n155 n165 n316 n125 n109 n307 n127 n304 n159 n309 n175 n115 n137 n119 n64 n151 n79 n157 n135 n303 n308 n76 n117 n153 n46 =>
  let p235 : e235 x := Classical.byContradiction fun n235 => c4056 h n239 n70 n127 n304 n155 n316 n240 n315 n307 n235 n165 n125 n109 n159 n309 n175 n115 n119 n64 n151 n79 n157 n135 n303 n308 n76 n117 n153
  let n49 : ¬ e49 x := fun p49 => c395 h p49 p235
  c3833 h p235 n157 n239 n240 n159 n79 n137 n49 n76 n46

theorem c4066 {x : ℕ → ℤ} (h : OddEvenBad x) : e110 x → e239 x → (¬ e120 x) → (¬ e39 x) → (¬ e78 x) → (¬ e95 x) → (¬ e75 x) → (¬ e43 x) → (¬ e119 x) → (¬ e79 x) → (¬ e41 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p110 p239 n120 n39 n78 n95 n75 n43 n119 n79 n41 n76 n42 =>
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n55 : ¬ e55 x := fun p55 => c478 h p55 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n40 : ¬ e40 x := fun p40 => c226 h p40 p110
  let n93 : ¬ e93 x := fun p93 => c795 h p93 p110
  let n94 : ¬ e94 x := fun p94 => c825 h p94 p110
  let p44 : e44 x := Classical.byContradiction fun n44 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p96 : e96 x := Classical.byContradiction fun n96 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  c338 h p44 p96

theorem c4067 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e110 x) → (¬ e118 x) → (¬ e114 x) → (¬ e113 x) → (¬ e69 x) → (¬ e72 x) → (¬ e120 x) → (¬ e109 x) → (¬ e78 x) → (¬ e111 x) → (¬ e115 x) → (¬ e75 x) → (¬ e119 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun p167 n110 n118 n114 n113 n69 n72 n120 n109 n78 n111 n115 n75 n119 n117 n63 =>
  let n66 : ¬ e66 x := fun p66 => c576 h p66 p167
  let n112 : ¬ e112 x := fun p112 => c1083 h p112 p167
  let n116 : ¬ e116 x := fun p116 => c1136 h p116 p167
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c4069 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e39 x) → (¬ e159 x) → (¬ e43 x) → (¬ e79 x) → (¬ e157 x) → (¬ e135 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p315 n39 n159 n43 n79 n157 n135 n76 n42 =>
  let n40 : ¬ e40 x := fun p40 => c246 h p40 p315
  let n52 : ¬ e52 x := fun p52 => c433 h p52 p315
  let n55 : ¬ e55 x := fun p55 => c480 h p55 p315
  let n141 : ¬ e141 x := fun p141 => c1552 h p141 p315
  let n143 : ¬ e143 x := fun p143 => c1581 h p143 p315
  let n227 : ¬ e227 x := fun p227 => c2107 h p227 p315
  let n228 : ¬ e228 x := fun p228 => c2109 h p228 p315
  let n231 : ¬ e231 x := fun p231 => c2117 h p231 p315
  let n232 : ¬ e232 x := fun p232 => c2119 h p232 p315
  let n240 : ¬ e240 x := fun p240 => c2140 h p240 p315
  let n239 : ¬ e239 x := fun p239 => c3806 h p239 p315 n39 n42
  c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227

theorem c4070 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → (¬ e70 x) → (¬ e316 x) → (¬ e155 x) → (¬ e165 x) → (¬ e125 x) → (¬ e109 x) → (¬ e307 x) → (¬ e127 x) → (¬ e304 x) → (¬ e39 x) → (¬ e78 x) → (¬ e159 x) → (¬ e309 x) → (¬ e175 x) → (¬ e115 x) → (¬ e137 x) → (¬ e75 x) → (¬ e43 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e135 x) → (¬ e41 x) → (¬ e303 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p189 n70 n316 n155 n165 n125 n109 n307 n127 n304 n39 n78 n159 n309 n175 n115 n137 n75 n43 n119 n64 n151 n79 n157 n135 n41 n303 n308 n76 n117 n153 n46 n42 =>
  let n315 : ¬ e315 x := fun p315 => c4069 h p315 n39 n159 n43 n79 n157 n135 n76 n42
  let n40 : ¬ e40 x := fun p40 => c236 h p40 p189
  let n44 : ¬ e44 x := fun p44 => c353 h p44 p189
  let n240 : ¬ e240 x := fun p240 => c2024 h p189 p240
  let n52 : ¬ e52 x := fun p52 => c3808 h p52 p189 n151 n76 n153
  let p239 : e239 x := Classical.byContradiction fun n239 => c4065 h n239 n240 n315 n70 n155 n165 n316 n125 n109 n307 n127 n304 n159 n309 n175 n115 n137 n119 n64 n151 n79 n157 n135 n303 n308 n76 n117 n153 n46
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n55 : ¬ e55 x := fun p55 => c478 h p55 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4075 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e316 x) → (¬ e70 x) → (¬ e240 x) → (¬ e191 x) → (¬ e125 x) → (¬ e109 x) → (¬ e127 x) → (¬ e304 x) → (¬ e155 x) → (¬ e315 x) → (¬ e159 x) → (¬ e309 x) → (¬ e175 x) → (¬ e137 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n239 n316 n70 n240 n191 n125 n109 n127 n304 n155 n315 n159 n309 n175 n137 n64 n151 n79 n157 n135 n303 n308 n76 n117 n153 n46 =>
  let p235 : e235 x := Classical.byContradiction fun n235 => c3937 h n70 n191 n153 n125 n155 n239 n79 n127 n159 n175 n151 n309 n235 n109 n64 n316 n304 n315 n157 n135 n303 n308 n76 n117
  let n49 : ¬ e49 x := fun p49 => c395 h p49 p235
  c3833 h p235 n157 n239 n240 n159 n79 n137 n49 n76 n46

theorem c4076 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → e165 x → (¬ e39 x) → (¬ e78 x) → (¬ e75 x) → (¬ e43 x) → (¬ e79 x) → (¬ e41 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p239 p165 n39 n78 n75 n43 n79 n41 n76 n42 =>
  let n44 : ¬ e44 x := fun p44 => c348 h p44 p165
  let n40 : ¬ e40 x := fun p40 => c233 h p40 p165
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n55 : ¬ e55 x := fun p55 => c478 h p55 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4077 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e173 x) → (¬ e307 x) → (¬ e155 x) → (¬ e39 x) → (¬ e78 x) → (¬ e159 x) → (¬ e175 x) → (¬ e115 x) → (¬ e137 x) → (¬ e75 x) → (¬ e43 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e135 x) → (¬ e41 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p165 n173 n307 n155 n39 n78 n159 n175 n115 n137 n75 n43 n119 n64 n151 n79 n157 n135 n41 n308 n76 n117 n153 n46 n42 =>
  let n73 : ¬ e73 x := fun p73 => c667 h p73 p165
  let n236 : ¬ e236 x := fun p236 => c1801 h p165 p236
  let n238 : ¬ e238 x := fun p238 => c1802 h p165 p238
  let n240 : ¬ e240 x := fun p240 => c1803 h p165 p240
  let n70 : ¬ e70 x := fun p70 => c3834 h p70 n157 p165 n115 n151 n307 n175 n173 n135 n308 n117 n153
  let n239 : ¬ e239 x := fun p239 => c4076 h p239 p165 n39 n78 n75 n43 n79 n41 n76 n42
  let p235 : e235 x := Classical.byContradiction fun n235 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  let n49 : ¬ e49 x := fun p49 => c395 h p49 p235
  c3833 h p235 n157 n239 n240 n159 n79 n137 n49 n76 n46

theorem c4078 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e70 x) → (¬ e240 x) → (¬ e238 x) → (¬ e236 x) → (¬ e73 x) → (¬ e155 x) → (¬ e159 x) → (¬ e137 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46 =>
  let p235 : e235 x := Classical.byContradiction fun n235 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  let n49 : ¬ e49 x := fun p49 => c395 h p49 p235
  c3833 h p235 n157 n239 n240 n159 n79 n137 n49 n76 n46

theorem c4079 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e155 x) → (¬ e39 x) → (¬ e78 x) → (¬ e159 x) → (¬ e115 x) → (¬ e95 x) → (¬ e137 x) → (¬ e75 x) → (¬ e43 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e41 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p125 n155 n39 n78 n159 n115 n95 n137 n75 n43 n119 n64 n151 n79 n157 n41 n76 n117 n153 n46 n42 =>
  let n40 : ¬ e40 x := fun p40 => c228 h p40 p125
  let n44 : ¬ e44 x := fun p44 => c342 h p44 p125
  let n54 : ¬ e54 x := fun p54 => c448 h p54 p125
  let n55 : ¬ e55 x := fun p55 => c465 h p55 p125
  let n73 : ¬ e73 x := fun p73 => c658 h p73 p125
  let n93 : ¬ e93 x := fun p93 => c800 h p93 p125
  let n96 : ¬ e96 x := fun p96 => c884 h p96 p125
  let n101 : ¬ e101 x := fun p101 => c925 h p101 p125
  let n103 : ¬ e103 x := fun p103 => c971 h p103 p125
  let n104 : ¬ e104 x := fun p104 => c996 h p104 p125
  let n120 : ¬ e120 x := fun p120 => c1170 h p120 p125
  let n236 : ¬ e236 x := fun p236 => c1262 h p125 p236
  let n238 : ¬ e238 x := fun p238 => c1263 h p125 p238
  let n240 : ¬ e240 x := fun p240 => c1264 h p125 p240
  let n70 : ¬ e70 x := fun p70 => c3845 h p70 p125 n157 n115 n151 n117 n153
  let n53 : ¬ e53 x := fun p53 => c4048 h p53 n96 n104 n103 n101 n93 n75 n54 n39 n95 n120 n119 n78 n117 n42
  let p239 : e239 x := Classical.byContradiction fun n239 => c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4082 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e155 x) → (¬ e39 x) → (¬ e78 x) → (¬ e159 x) → (¬ e111 x) → (¬ e115 x) → (¬ e137 x) → (¬ e75 x) → (¬ e43 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e41 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p173 n155 n39 n78 n159 n111 n115 n137 n75 n43 n119 n64 n151 n79 n157 n41 n76 n117 n153 n46 n42 =>
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n44 : ¬ e44 x := fun p44 => c350 h p44 p173
  let n55 : ¬ e55 x := fun p55 => c474 h p55 p173
  let n73 : ¬ e73 x := fun p73 => c669 h p73 p173
  let n236 : ¬ e236 x := fun p236 => c1853 h p173 p236
  let n238 : ¬ e238 x := fun p238 => c1854 h p173 p238
  let n240 : ¬ e240 x := fun p240 => c1855 h p173 p240
  let n276 : ¬ e276 x := fun p276 => c1861 h p173 p276
  let n278 : ¬ e278 x := fun p278 => c1862 h p173 p278
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let n70 : ¬ e70 x := fun p70 => c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153
  let p239 : e239 x := Classical.byContradiction fun n239 => c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4083 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e39 x) → (¬ e78 x) → (¬ e95 x) → (¬ e75 x) → (¬ e43 x) → (¬ e119 x) → (¬ e79 x) → (¬ e41 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p307 n39 n78 n95 n75 n43 n119 n79 n41 n76 n117 n42 =>
  let n40 : ¬ e40 x := fun p40 => c244 h p40 p307
  let n44 : ¬ e44 x := fun p44 => c358 h p44 p307
  let n52 : ¬ e52 x := fun p52 => c432 h p52 p307
  let n53 : ¬ e53 x := fun p53 => c442 h p53 p307
  let n54 : ¬ e54 x := fun p54 => c459 h p54 p307
  let n55 : ¬ e55 x := fun p55 => c479 h p55 p307
  let n56 : ¬ e56 x := fun p56 => c492 h p56 p307
  let n80 : ¬ e80 x := fun p80 => c756 h p80 p307
  let n93 : ¬ e93 x := fun p93 => c821 h p93 p307
  let n94 : ¬ e94 x := fun p94 => c841 h p94 p307
  let n96 : ¬ e96 x := fun p96 => c902 h p96 p307
  let n101 : ¬ e101 x := fun p101 => c944 h p101 p307
  let n102 : ¬ e102 x := fun p102 => c964 h p102 p307
  let n103 : ¬ e103 x := fun p103 => c990 h p103 p307
  let n104 : ¬ e104 x := fun p104 => c1015 h p104 p307
  let n120 : ¬ e120 x := fun p120 => c1188 h p120 p307
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c704 h p77 p118

theorem c4084 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e155 x) → (¬ e39 x) → (¬ e78 x) → (¬ e159 x) → (¬ e95 x) → (¬ e137 x) → (¬ e75 x) → (¬ e43 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e41 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p127 n155 n39 n78 n159 n95 n137 n75 n43 n119 n64 n151 n79 n157 n41 n76 n117 n153 n46 n42 =>
  let n44 : ¬ e44 x := fun p44 => c343 h p44 p127
  let n55 : ¬ e55 x := fun p55 => c466 h p55 p127
  let n73 : ¬ e73 x := fun p73 => c659 h p73 p127
  let n96 : ¬ e96 x := fun p96 => c885 h p96 p127
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n104 : ¬ e104 x := fun p104 => c997 h p104 p127
  let n120 : ¬ e120 x := fun p120 => c1171 h p120 p127
  let n236 : ¬ e236 x := fun p236 => c1293 h p127 p236
  let n238 : ¬ e238 x := fun p238 => c1294 h p127 p238
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n70 : ¬ e70 x := fun p70 => c3841 h p70 n157 p127 n117 n153
  let p239 : e239 x := Classical.byContradiction fun n239 => c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let p40 : e40 x := Classical.byContradiction fun n40 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n93 : ¬ e93 x := fun p93 => c223 h p40 p93
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94

theorem c4086 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → (¬ e80 x) → (¬ e77 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e53 x) → (¬ e52 x) → e304 x → (¬ e39 x) → (¬ e78 x) → (¬ e75 x) → (¬ e43 x) → (¬ e79 x) → (¬ e41 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p179 n80 n77 n56 n55 n54 n53 n52 p304 n39 n78 n75 n43 n79 n41 n76 n42 =>
  let n44 : ¬ e44 x := fun p44 => c2483 h p44 p179 p304
  let n40 : ¬ e40 x := fun p40 => c2458 h p40 p179 p304
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4090 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e155 x) → (¬ e239 x) → (¬ e159 x) → (¬ e111 x) → (¬ e115 x) → (¬ e137 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p173 n155 n239 n159 n111 n115 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46 =>
  let n73 : ¬ e73 x := fun p73 => c669 h p73 p173
  let n236 : ¬ e236 x := fun p236 => c1853 h p173 p236
  let n238 : ¬ e238 x := fun p238 => c1854 h p173 p238
  let n240 : ¬ e240 x := fun p240 => c1855 h p173 p240
  let n276 : ¬ e276 x := fun p276 => c1861 h p173 p276
  let n278 : ¬ e278 x := fun p278 => c1862 h p173 p278
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let p70 : e70 x := Classical.byContradiction fun n70 => c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46
  c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153

theorem c4091 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e240 x) → (¬ e318 x) → (¬ e316 x) → (¬ e191 x) → (¬ e155 x) → (¬ e315 x) → (¬ e239 x) → (¬ e189 x) → (¬ e159 x) → (¬ e137 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p307 n240 n318 n316 n191 n155 n315 n239 n189 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46 =>
  let n73 : ¬ e73 x := fun p73 => c676 h p73 p307
  let n195 : ¬ e195 x := fun p195 => c2069 h p195 p307
  let n199 : ¬ e199 x := fun p199 => c2082 h p199 p307
  let n236 : ¬ e236 x := fun p236 => c2126 h p236 p307
  let n238 : ¬ e238 x := fun p238 => c2135 h p238 p307
  let p70 : e70 x := Classical.byContradiction fun n70 => c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46
  let n197 : ¬ e197 x := fun p197 => c629 h p70 p197
  c3931 h p70 n195 n191 n197 n155 n189 n199 n159 n151 n318 n316 n315 n157 n153

theorem c4094 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e95 x) → (¬ e137 x) → (¬ e119 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p309 n95 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42 =>
  let n39 : ¬ e39 x := fun p39 => c209 h p39 p309
  let n49 : ¬ e49 x := fun p49 => c396 h p49 p309
  let n73 : ¬ e73 x := fun p73 => c677 h p73 p309
  let n93 : ¬ e93 x := fun p93 => c822 h p93 p309
  let n94 : ¬ e94 x := fun p94 => c842 h p94 p309
  let n96 : ¬ e96 x := fun p96 => c903 h p96 p309
  let n101 : ¬ e101 x := fun p101 => c945 h p101 p309
  let n102 : ¬ e102 x := fun p102 => c965 h p102 p309
  let n103 : ¬ e103 x := fun p103 => c991 h p103 p309
  let n104 : ¬ e104 x := fun p104 => c1016 h p104 p309
  let n120 : ¬ e120 x := fun p120 => c1189 h p120 p309
  let n145 : ¬ e145 x := fun p145 => c1611 h p145 p309
  let n147 : ¬ e147 x := fun p147 => c1627 h p147 p309
  let n155 : ¬ e155 x := fun p155 => c1739 h p155 p309
  let n159 : ¬ e159 x := fun p159 => c1772 h p159 p309
  let n229 : ¬ e229 x := fun p229 => c2111 h p229 p309
  let n230 : ¬ e230 x := fun p230 => c2113 h p230 p309
  let n233 : ¬ e233 x := fun p233 => c2122 h p233 p309
  let n234 : ¬ e234 x := fun p234 => c2124 h p234 p309
  let n236 : ¬ e236 x := fun p236 => c2127 h p236 p309
  let n238 : ¬ e238 x := fun p238 => c2136 h p238 p309
  let n240 : ¬ e240 x := fun p240 => c2139 h p240 p309
  let n239 : ¬ e239 x := fun p239 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  c3861 h n157 n239 n240 n238 n236 n234 n233 n230 n229 n159 n155 n151 n147 n145 n119 n79 n73 n137 n49 n76 n117 n153 n46

theorem c4096 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e159 x) → (¬ e43 x) → (¬ e79 x) → (¬ e157 x) → (¬ e135 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p315 n159 n43 n79 n157 n135 n76 n42 =>
  let n39 : ¬ e39 x := fun p39 => c210 h p39 p315
  c4069 h p315 n39 n159 n43 n79 n157 n135 n76 n42

theorem c4100 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e127 x) → e175 x → (¬ e43 x) → (¬ e64 x) → (¬ e151 x) → (¬ e135 x) → (¬ e28 x) → (¬ e36 x) → (¬ e33 x) → (¬ e46 x) → (¬ e63 x) → False :=
  fun p39 n127 p175 n43 n64 n151 n135 n28 n36 n33 n46 n63 =>
  let n236 : ¬ e236 x := fun p236 => c1875 h p175 p236
  let n228 : ¬ e228 x := fun p228 => c1873 h p175 p228
  let n68 : ¬ e68 x := fun p68 => c607 h p68 p175
  let n66 : ¬ e66 x := fun p66 => c578 h p66 p175
  let n34 : ¬ e34 x := fun p34 => c159 h p34 p39
  let n35 : ¬ e35 x := fun p35 => c164 h p35 p39
  let n40 : ¬ e40 x := fun p40 => c173 h p39 p40
  let n45 : ¬ e45 x := fun p45 => c174 h p39 p45
  let n47 : ¬ e47 x := fun p47 => c176 h p39 p47
  let n48 : ¬ e48 x := fun p48 => c177 h p39 p48
  let n65 : ¬ e65 x := fun p65 => c180 h p39 p65
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n223 : ¬ e223 x := fun p223 => c203 h p39 p223
  let n227 : ¬ e227 x := fun p227 => c204 h p39 p227
  let n235 : ¬ e235 x := fun p235 => c205 h p39 p235
  let n224 : ¬ e224 x := fun p224 => c2448 h p39 p175 p224
  let p31 : e31 x := Classical.byContradiction fun n31 => c3626 h n31 n28 n236 n64 n228 n227 n127 n40 n43 n125 n135 n235 n224 n151 n223
  let n37 : ¬ e37 x := fun p37 => c143 h p31 p37
  let n38 : ¬ e38 x := fun p38 => c144 h p31 p38
  let n49 : ¬ e49 x := fun p49 => c147 h p31 p49
  let n50 : ¬ e50 x := fun p50 => c148 h p31 p50
  c3022 h n38 n33 n66 n68 n36 n34 n35 n37 n45 n46 n47 n48 n49 n50 n64 n63 n65

theorem c4101 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → e239 x → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e96 x) → (¬ e80 x) → (¬ e55 x) → (¬ e54 x) → (¬ e44 x) → (¬ e95 x) → (¬ e75 x) → (¬ e43 x) → (¬ e119 x) → (¬ e79 x) → (¬ e41 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun n39 p239 n120 n104 n103 n96 n80 n55 n54 n44 n95 n75 n43 n119 n79 n41 n76 n42 =>
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let p40 : e40 x := Classical.byContradiction fun n40 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n93 : ¬ e93 x := fun p93 => c223 h p40 p93
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94

theorem c4110 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e189 x) → (¬ e240 x) → (¬ e318 x) → (¬ e316 x) → (¬ e155 x) → (¬ e315 x) → (¬ e159 x) → (¬ e137 x) → (¬ e239 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p307 n189 n240 n318 n316 n155 n315 n159 n137 n239 n119 n64 n151 n79 n157 n76 n117 n153 n46 =>
  let n191 : ¬ e191 x := fun p191 => c2048 h p191 p307
  c4091 h p307 n240 n318 n316 n191 n155 n315 n239 n189 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4112 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e155 x) → (¬ e159 x) → (¬ e115 x) → (¬ e137 x) → (¬ e239 x) → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p173 n155 n159 n115 n137 n239 n119 n64 n151 n79 n157 n76 n117 n153 n46 =>
  let n111 : ¬ e111 x := fun p111 => c1063 h p111 p173
  c4090 h p173 n155 n239 n159 n111 n115 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4114 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e137 x) → (¬ e119 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42 =>
  let n95 : ¬ e95 x := fun p95 => c879 h p95 p309
  c4094 h p309 n95 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42

theorem c4123 {x : ℕ → ℤ} (h : OddEvenBad x) : e158 x → (¬ e75 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e44 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p158 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42 =>
  let n53 : ¬ e53 x := fun p53 => c437 h p53 p158
  let n77 : ¬ e77 x := fun p77 => c705 h p77 p158
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4124 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e154 x) → (¬ e158 x) → (¬ e75 x) → (¬ e155 x) → (¬ e159 x) → e64 x → (¬ e151 x) → (¬ e157 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun p167 n154 n158 n75 n155 n159 p64 n151 n157 n153 n63 =>
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n152 : ¬ e152 x := fun p152 => c1688 h p152 p167
  let n156 : ¬ e156 x := fun p156 => c1743 h p156 p167
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4125 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e154 x) → (¬ e158 x) → (¬ e75 x) → (¬ e155 x) → (¬ e159 x) → e64 x → (¬ e151 x) → (¬ e157 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun p191 n154 n158 n75 n155 n159 p64 n151 n157 n153 n63 =>
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n152 : ¬ e152 x := fun p152 => c1692 h p152 p191
  let n156 : ¬ e156 x := fun p156 => c1747 h p156 p191
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4126 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e154 x) → (¬ e158 x) → (¬ e75 x) → (¬ e155 x) → (¬ e159 x) → e64 x → (¬ e151 x) → (¬ e157 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun p165 n154 n158 n75 n155 n159 p64 n151 n157 n153 n63 =>
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n152 : ¬ e152 x := fun p152 => c1687 h p152 p165
  let n156 : ¬ e156 x := fun p156 => c1742 h p156 p165
  let n160 : ¬ e160 x := fun p160 => c1774 h p160 p165
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4127 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e154 x) → (¬ e304 x) → (¬ e316 x) → (¬ e127 x) → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e158 x) → (¬ e75 x) → (¬ e155 x) → (¬ e159 x) → e64 x → (¬ e151 x) → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun n154 n304 n316 n127 n307 n173 n175 n158 n75 n155 n159 p64 n151 n157 n135 n303 n308 n153 n63 =>
  let n315 : ¬ e315 x := fun p315 => c564 h p64 p315
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n167 : ¬ e167 x := fun p167 => c4124 h p167 n154 n158 n75 n155 n159 p64 n151 n157 n153 n63
  let n191 : ¬ e191 x := fun p191 => c4125 h p191 n154 n158 n75 n155 n159 p64 n151 n157 n153 n63
  let n165 : ¬ e165 x := fun p165 => c4126 h p165 n154 n158 n75 n155 n159 p64 n151 n157 n153 n63
  let p125 : e125 x := Classical.byContradiction fun n125 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n152 : ¬ e152 x := fun p152 => c1252 h p125 p152
  let n156 : ¬ e156 x := fun p156 => c1254 h p125 p156
  let n160 : ¬ e160 x := fun p160 => c1256 h p125 p160
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4128 {x : ℕ → ℤ} (h : OddEvenBad x) : e280 x → (¬ e304 x) → (¬ e316 x) → (¬ e127 x) → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → e64 x → (¬ e151 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → False :=
  fun p280 n304 n316 n127 n307 n173 n175 p64 n151 n135 n303 n308 =>
  let n315 : ¬ e315 x := fun p315 => c564 h p64 p315
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n125 : ¬ e125 x := fun p125 => c1269 h p125 p280
  let n165 : ¬ e165 x := fun p165 => c1807 h p165 p280
  let n167 : ¬ e167 x := fun p167 => c1828 h p167 p280
  let n191 : ¬ e191 x := fun p191 => c2043 h p191 p280
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4129 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → e154 x → (¬ e239 x) → (¬ e240 x) → (¬ e75 x) → (¬ e159 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e44 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → (¬ e157 x) → (¬ e135 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p167 p154 n239 n240 n75 n159 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n157 n135 n41 n43 n76 n42 =>
  let n232 : ¬ e232 x := fun p232 => c1720 h p154 p232
  let n144 : ¬ e144 x := fun p144 => c1586 h p144 p154
  let n143 : ¬ e143 x := fun p143 => c1565 h p143 p154
  let n142 : ¬ e142 x := fun p142 => c1555 h p142 p154
  let n141 : ¬ e141 x := fun p141 => c1515 h p141 p154
  let n158 : ¬ e158 x := fun p158 => c4123 h p158 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let n136 : ¬ e136 x := fun p136 => c1435 h p136 p167
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  let n228 : ¬ e228 x := fun p228 => c1817 h p167 p228
  let p134 : e134 x := Classical.byContradiction fun n134 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let n227 : ¬ e227 x := fun p227 => c1370 h p134 p227
  let p231 : e231 x := Classical.byContradiction fun n231 => c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227
  let n53 : ¬ e53 x := fun p53 => c439 h p53 p231
  let n77 : ¬ e77 x := fun p77 => c2606 h p77 p134 p231
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4130 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → e154 x → (¬ e95 x) → (¬ e239 x) → (¬ e240 x) → (¬ e75 x) → (¬ e159 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e44 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → (¬ e119 x) → (¬ e157 x) → (¬ e135 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p165 p154 n95 n239 n240 n75 n159 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n119 n157 n135 n41 n43 n76 n117 n42 =>
  let n232 : ¬ e232 x := fun p232 => c1720 h p154 p232
  let n144 : ¬ e144 x := fun p144 => c1586 h p144 p154
  let n143 : ¬ e143 x := fun p143 => c1565 h p143 p154
  let n142 : ¬ e142 x := fun p142 => c1555 h p142 p154
  let n141 : ¬ e141 x := fun p141 => c1515 h p141 p154
  let n158 : ¬ e158 x := fun p158 => c4123 h p158 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let n93 : ¬ e93 x := fun p93 => c806 h p93 p165
  let n96 : ¬ e96 x := fun p96 => c890 h p96 p165
  let n101 : ¬ e101 x := fun p101 => c933 h p101 p165
  let n103 : ¬ e103 x := fun p103 => c981 h p103 p165
  let n104 : ¬ e104 x := fun p104 => c1009 h p104 p165
  let n120 : ¬ e120 x := fun p120 => c1179 h p120 p165
  let n136 : ¬ e136 x := fun p136 => c1434 h p136 p165
  let n160 : ¬ e160 x := fun p160 => c1774 h p160 p165
  let n228 : ¬ e228 x := fun p228 => c1800 h p165 p228
  let n53 : ¬ e53 x := fun p53 => c4048 h p53 n96 n104 n103 n101 n93 n75 n54 n39 n95 n120 n119 n78 n117 n42
  let p134 : e134 x := Classical.byContradiction fun n134 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n227 : ¬ e227 x := fun p227 => c1370 h p134 p227
  let n231 : ¬ e231 x := fun p231 => c2606 h p77 p134 p231
  c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227

theorem c4133 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e179 x) → e304 x → (¬ e95 x) → (¬ e307 x) → (¬ e239 x) → (¬ e240 x) → (¬ e173 x) → (¬ e175 x) → (¬ e75 x) → (¬ e159 x) → (¬ e123 x) → (¬ e309 x) → (¬ e137 x) → e64 x → (¬ e79 x) → (¬ e119 x) → (¬ e157 x) → (¬ e135 x) → (¬ e41 x) → (¬ e43 x) → (¬ e121 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun n179 p304 n95 n307 n239 n240 n173 n175 n75 n159 n123 n309 n137 p64 n79 n119 n157 n135 n41 n43 n121 n308 n76 n117 n42 =>
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n158 : ¬ e158 x := fun p158 => c4123 h p158 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let p177 : e177 x := Classical.byContradiction fun n177 => c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177
  let n143 : ¬ e143 x := fun p143 => c3793 h p304 n309 n179 p143 n135 n308
  let p134 : e134 x := Classical.byContradiction fun n134 => c4010 h p304 n179 n240 n173 n158 n75 n175 p64 n159 n137 n79 n123 n43 n157 n135 n309 n307 n134 n40 n39 n121 n308 n76 n42
  let n93 : ¬ e93 x := fun p93 => c808 h p93 p177
  let n96 : ¬ e96 x := fun p96 => c894 h p96 p177
  let n101 : ¬ e101 x := fun p101 => c935 h p101 p177
  let n103 : ¬ e103 x := fun p103 => c984 h p103 p177
  let n104 : ¬ e104 x := fun p104 => c1012 h p104 p177
  let n120 : ¬ e120 x := fun p120 => c1183 h p120 p177
  let n141 : ¬ e141 x := fun p141 => c1524 h p141 p177
  let n228 : ¬ e228 x := fun p228 => c1901 h p177 p228
  let n232 : ¬ e232 x := fun p232 => c1902 h p177 p232
  let n227 : ¬ e227 x := fun p227 => c1370 h p134 p227
  let n53 : ¬ e53 x := fun p53 => c4048 h p53 n96 n104 n103 n101 n93 n75 n54 n39 n95 n120 n119 n78 n117 n42
  let p231 : e231 x := Classical.byContradiction fun n231 => c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  c2606 h p77 p134 p231

theorem c4134 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e95 x) → (¬ e307 x) → (¬ e239 x) → (¬ e240 x) → (¬ e173 x) → (¬ e111 x) → (¬ e175 x) → (¬ e115 x) → (¬ e75 x) → (¬ e155 x) → (¬ e159 x) → (¬ e123 x) → (¬ e309 x) → (¬ e137 x) → e64 x → (¬ e79 x) → (¬ e119 x) → (¬ e151 x) → (¬ e157 x) → (¬ e135 x) → (¬ e41 x) → (¬ e43 x) → (¬ e121 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p304 n95 n307 n239 n240 n173 n111 n175 n115 n75 n155 n159 n123 n309 n137 p64 n79 n119 n151 n157 n135 n41 n43 n121 n308 n76 n117 n153 n63 n42 =>
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n158 : ¬ e158 x := fun p158 => c4123 h p158 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n276 : ¬ e276 x := fun p276 => c3575 h p304 n307 n308 p276 n135
  let p179 : e179 x := Classical.byContradiction fun n179 => c4133 h n179 p304 n95 n307 n239 n240 n173 n175 n75 n159 n123 n309 n137 p64 n79 n119 n157 n135 n41 n43 n121 n308 n76 n117 n42
  let n152 : ¬ e152 x := fun p152 => c1691 h p152 p179
  let n156 : ¬ e156 x := fun p156 => c1746 h p156 p179
  let n160 : ¬ e160 x := fun p160 => c1779 h p160 p179
  let n280 : ¬ e280 x := fun p280 => c1929 h p179 p280
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let p278 : e278 x := Classical.byContradiction fun n278 => c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153
  c1928 h p179 p278

theorem c4135 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e123 x) → (¬ e309 x) → (¬ e137 x) → (¬ e135 x) → (¬ e121 x) → (¬ e308 x) → False :=
  fun p316 n307 n173 n175 n123 n309 n137 n135 n121 n308 =>
  let n177 : ¬ e177 x := fun p177 => c1912 h p177 p316
  c3677 h p316 n309 n307 n121 n175 n173 n137 n123 n177 n308 n135

theorem c4138 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e111 x) → (¬ e115 x) → (¬ e158 x) → (¬ e75 x) → (¬ e155 x) → (¬ e159 x) → e64 x → (¬ e119 x) → (¬ e151 x) → (¬ e157 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun p127 n111 n115 n158 n75 n155 n159 p64 n119 n151 n157 n117 n153 n63 =>
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n152 : ¬ e152 x := fun p152 => c1282 h p127 p152
  let n156 : ¬ e156 x := fun p156 => c1284 h p127 p156
  let n160 : ¬ e160 x := fun p160 => c1286 h p127 p160
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153

theorem c4140 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e75 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e44 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p239 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42 =>
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4143 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e75 x) → (¬ e78 x) → (¬ e39 x) → (¬ e79 x) → (¬ e119 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p307 n75 n78 n39 n79 n119 n41 n43 n76 n117 n42 =>
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  c4083 h p307 n39 n78 n95 n75 n43 n119 n79 n41 n76 n117 n42

theorem c4144 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e115 x) → (¬ e158 x) → (¬ e75 x) → (¬ e155 x) → (¬ e159 x) → e64 x → (¬ e119 x) → (¬ e151 x) → (¬ e157 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun p173 n115 n158 n75 n155 n159 p64 n119 n151 n157 n117 n153 n63 =>
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n111 : ¬ e111 x := fun p111 => c1063 h p111 p173
  let n152 : ¬ e152 x := fun p152 => c1689 h p152 p173
  let n156 : ¬ e156 x := fun p156 => c1744 h p156 p173
  let n160 : ¬ e160 x := fun p160 => c1776 h p160 p173
  let n276 : ¬ e276 x := fun p276 => c1861 h p173 p276
  let n278 : ¬ e278 x := fun p278 => c1862 h p173 p278
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153

theorem c4147 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → e302 x → (¬ e249 x) → (¬ e199 x) → (¬ e179 x) → (¬ e177 x) → e75 x → (¬ e159 x) → (¬ e309 x) → (¬ e137 x) → (¬ e49 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e46 x) → False :=
  fun p183 p302 n249 n199 n179 n177 p75 n159 n309 n137 n49 n79 n157 n76 n46 =>
  let p250 : e250 x := Classical.byContradiction fun n250 => c3922 h p183 n199 n250 n249 n179 n177 n159 n79 n309 n49 n137 p302 n157 n76 n46
  c2559 h p75 p183 p250

theorem c4153 {x : ℕ → ℤ} (h : OddEvenBad x) : e280 x → e304 x → (¬ e173 x) → (¬ e175 x) → (¬ e307 x) → (¬ e123 x) → (¬ e309 x) → (¬ e137 x) → (¬ e135 x) → (¬ e121 x) → (¬ e308 x) → False :=
  fun p280 p304 n173 n175 n307 n123 n309 n137 n135 n121 n308 =>
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n177 : ¬ e177 x := fun p177 => c1910 h p177 p280
  let n179 : ¬ e179 x := fun p179 => c1929 h p179 p280
  c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177

theorem c4154 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e302 x) → (¬ e173 x) → (¬ e175 x) → (¬ e307 x) → (¬ e123 x) → (¬ e309 x) → (¬ e137 x) → (¬ e135 x) → (¬ e121 x) → (¬ e308 x) → False :=
  fun p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308 =>
  let n177 : ¬ e177 x := fun p177 => c1899 h p177 p191
  c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308

theorem c4155 {x : ℕ → ℤ} (h : OddEvenBad x) : e278 x → e304 x → (¬ e173 x) → (¬ e175 x) → (¬ e307 x) → (¬ e123 x) → (¬ e309 x) → (¬ e137 x) → (¬ e135 x) → (¬ e121 x) → (¬ e308 x) → False :=
  fun p278 p304 n173 n175 n307 n123 n309 n137 n135 n121 n308 =>
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n177 : ¬ e177 x := fun p177 => c1909 h p177 p278
  let n179 : ¬ e179 x := fun p179 => c1928 h p179 p278
  c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177

theorem c4160 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e115 x) → e75 x → (¬ e155 x) → (¬ e159 x) → e64 x → (¬ e119 x) → (¬ e151 x) → (¬ e157 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p175 n115 p75 n155 n159 p64 n119 n151 n157 n117 n153 =>
  let n315 : ¬ e315 x := fun p315 => c564 h p64 p315
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n199 : ¬ e199 x := fun p199 => c1871 h p175 p199
  let n276 : ¬ e276 x := fun p276 => c1881 h p175 p276
  let n278 : ¬ e278 x := fun p278 => c1882 h p175 p278
  let n280 : ¬ e280 x := fun p280 => c1883 h p175 p280
  let n316 : ¬ e316 x := fun p316 => c1890 h p175 p316
  let n318 : ¬ e318 x := fun p318 => c1891 h p175 p318
  c3847 h p75 p64 n280 n278 n199 n195 n159 n155 n119 n111 n276 n318 n191 n316 n157 n189 n115 n151 n315 n117 n153

theorem c4163 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e154 x) → (¬ e160 x) → (¬ e159 x) → (¬ e156 x) → (¬ e155 x) → (¬ e152 x) → (¬ e150 x) → (¬ e80 x) → (¬ e78 x) → (¬ e72 x) → (¬ e69 x) → (¬ e66 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e44 x) → (¬ e40 x) → (¬ e39 x) → (¬ e79 x) → (¬ e151 x) → (¬ e157 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e153 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n75 n154 n160 n159 n156 n155 n152 n150 n80 n78 n72 n69 n66 n56 n55 n54 n52 n44 n40 n39 n79 n151 n157 n41 n43 n76 n153 n63 n42 =>
  let n158 : ¬ e158 x := fun p158 => c4123 h p158 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4167 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e64 x) → (¬ e109 x) → (¬ e119 x) → (¬ e112 x) → (¬ e111 x) → (¬ e79 x) → (¬ e68 x) → (¬ e66 x) → (¬ e77 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun p39 n64 n109 n119 n112 n111 n79 n68 n66 n77 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n76 n117 n63 =>
  let n65 : ¬ e65 x := fun p65 => c180 h p39 p65
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let p71 : e71 x := Classical.byContradiction fun n71 => c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79
  c4053 h p71 n110 n109 n113 n69 n75 n120 n119 n116 n115 n112 n111 n78 n72 n66 n117 n63

theorem c4168 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e109 x) → (¬ e44 x) → (¬ e119 x) → (¬ e112 x) → (¬ e111 x) → (¬ e79 x) → (¬ e68 x) → (¬ e66 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n64 n109 n44 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42 =>
  let n39 : ¬ e39 x := fun p39 => c4167 h p39 n64 n109 n119 n112 n111 n79 n68 n66 n77 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n76 n117 n63
  let p40 : e40 x := Classical.byContradiction fun n40 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n65 : ¬ e65 x := fun p65 => c217 h p40 p65
  let n110 : ¬ e110 x := fun p110 => c226 h p40 p110
  let p71 : e71 x := Classical.byContradiction fun n71 => c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79
  c4053 h p71 n110 n109 n113 n69 n75 n120 n119 n116 n115 n112 n111 n78 n72 n66 n117 n63

theorem c4169 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → (¬ e44 x) → (¬ e42 x) → (¬ e119 x) → (¬ e112 x) → (¬ e111 x) → (¬ e79 x) → (¬ e68 x) → (¬ e66 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 =>
  let p64 : e64 x := Classical.byContradiction fun n64 => c4168 h n64 n109 n44 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4171 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e66 x) → (¬ e44 x) → (¬ e111 x) → (¬ e79 x) → (¬ e109 x) → (¬ e119 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p167 n66 n44 n111 n79 n109 n119 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42 =>
  let n68 : ¬ e68 x := fun p68 => c606 h p68 p167
  let n112 : ¬ e112 x := fun p112 => c1083 h p112 p167
  c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63

theorem c4172 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e66 x) → (¬ e44 x) → (¬ e111 x) → (¬ e79 x) → (¬ e109 x) → (¬ e119 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p191 n66 n44 n111 n79 n109 n119 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42 =>
  let n68 : ¬ e68 x := fun p68 => c608 h p68 p191
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63

theorem c4173 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e44 x) → (¬ e189 x) → (¬ e127 x) → (¬ e315 x) → (¬ e40 x) → (¬ e173 x) → (¬ e175 x) → (¬ e307 x) → (¬ e309 x) → (¬ e137 x) → (¬ e123 x) → (¬ e111 x) → (¬ e79 x) → (¬ e109 x) → (¬ e119 x) → (¬ e151 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e135 x) → (¬ e41 x) → (¬ e43 x) → (¬ e303 x) → (¬ e121 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n44 n189 n127 n315 n40 n173 n175 n307 n309 n137 n123 n111 n79 n109 n119 n151 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n135 n41 n43 n303 n121 n308 n76 n117 n63 n42 =>
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p39 : e39 x := Classical.byContradiction fun n39 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n66 : ¬ e66 x := fun p66 => c181 h p39 p66
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n177 : ¬ e177 x := fun p177 => c198 h p39 p177
  let n167 : ¬ e167 x := fun p167 => c4171 h p167 n66 n44 n111 n79 n109 n119 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42
  let n191 : ¬ e191 x := fun p191 => c4172 h p191 n66 n44 n111 n79 n109 n119 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n179 : ¬ e179 x := fun p179 => c2449 h p39 p179 p304
  c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177

theorem c4174 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e236 x) → e44 x → (¬ e127 x) → (¬ e40 x) → (¬ e64 x) → (¬ e151 x) → (¬ e135 x) → (¬ e43 x) → (¬ e28 x) → False :=
  fun p191 n236 p44 n127 n40 n64 n151 n135 n43 n28 =>
  let n235 : ¬ e235 x := fun p235 => c357 h p44 p235
  let n227 : ¬ e227 x := fun p227 => c356 h p44 p227
  let n223 : ¬ e223 x := fun p223 => c355 h p44 p223
  let n125 : ¬ e125 x := fun p125 => c342 h p44 p125
  let n31 : ¬ e31 x := fun p31 => c146 h p31 p44
  let n224 : ¬ e224 x := fun p224 => c2484 h p44 p191 p224
  let n228 : ¬ e228 x := fun p228 => c2485 h p44 p191 p228
  c3626 h n31 n28 n236 n64 n228 n227 n127 n40 n43 n125 n135 n235 n224 n151 n223

theorem c4176 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → (¬ e40 x) → (¬ e79 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p189 n40 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42 =>
  let n39 : ¬ e39 x := fun p39 => c199 h p39 p189
  let n44 : ¬ e44 x := fun p44 => c353 h p44 p189
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4181 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e79 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42 =>
  let n39 : ¬ e39 x := fun p39 => c197 h p39 p173
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n44 : ¬ e44 x := fun p44 => c350 h p44 p173
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4182 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e111 x) → (¬ e79 x) → (¬ e109 x) → (¬ e119 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p175 n111 n79 n109 n119 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42 =>
  let n44 : ¬ e44 x := fun p44 => c351 h p44 p175
  let n66 : ¬ e66 x := fun p66 => c578 h p66 p175
  let n68 : ¬ e68 x := fun p68 => c607 h p68 p175
  let n112 : ¬ e112 x := fun p112 => c1084 h p112 p175
  c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63

theorem c4183 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e79 x) → (¬ e119 x) → (¬ e78 x) → (¬ e75 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p307 n79 n119 n78 n75 n41 n43 n76 n117 n42 =>
  let n39 : ¬ e39 x := fun p39 => c208 h p39 p307
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  c4083 h p307 n39 n78 n95 n75 n43 n119 n79 n41 n76 n117 n42

theorem c4184 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e79 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p309 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42 =>
  let n39 : ¬ e39 x := fun p39 => c209 h p39 p309
  let n40 : ¬ e40 x := fun p40 => c245 h p40 p309
  let n44 : ¬ e44 x := fun p44 => c359 h p44 p309
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4185 {x : ℕ → ℤ} (h : OddEvenBad x) : e137 x → (¬ e79 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e41 x) → (¬ e43 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p137 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42 =>
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n40 : ¬ e40 x := fun p40 => c231 h p40 p137
  let n44 : ¬ e44 x := fun p44 => c346 h p44 p137
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4186 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e216 x) → (¬ e208 x) → (¬ e204 x) → (¬ e95 x) → (¬ e87 x) → (¬ e44 x) → (¬ e31 x) → (¬ e111 x) → (¬ e64 x) → (¬ e79 x) → (¬ e109 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e41 x) → (¬ e43 x) → (¬ e28 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun n40 n216 n208 n204 n95 n87 n44 n31 n111 n64 n79 n109 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n28 n76 n42 =>
  let p39 : e39 x := Classical.byContradiction fun n39 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n85 : ¬ e85 x := fun p85 => c182 h p39 p85
  let n93 : ¬ e93 x := fun p93 => c185 h p39 p93
  let n203 : ¬ e203 x := fun p203 => c200 h p39 p203
  let n207 : ¬ e207 x := fun p207 => c201 h p39 p207
  let n215 : ¬ e215 x := fun p215 => c202 h p39 p215
  c3035 h n204 n215 n28 n216 n85 n31 n40 n93 n208 n43 n95 n87 n64 n109 n203 n111 n207

theorem c4193 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e75 x) → (¬ e157 x) → (¬ e160 x) → (¬ e159 x) → (¬ e156 x) → (¬ e155 x) → (¬ e152 x) → (¬ e151 x) → (¬ e150 x) → (¬ e78 x) → (¬ e72 x) → (¬ e66 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun p239 n75 n157 n160 n159 n156 n155 n152 n151 n150 n78 n72 n66 n153 n63 =>
  let n69 : ¬ e69 x := fun p69 => c619 h p69 p239
  let n154 : ¬ e154 x := fun p154 => c1722 h p154 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4195 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → (¬ e64 x) → (¬ e113 x) → (¬ e70 x) → (¬ e69 x) → (¬ e75 x) → (¬ e220 x) → (¬ e218 x) → (¬ e216 x) → (¬ e120 x) → (¬ e119 x) → (¬ e116 x) → (¬ e115 x) → (¬ e112 x) → (¬ e111 x) → (¬ e80 x) → (¬ e78 x) → (¬ e72 x) → (¬ e79 x) → e41 x → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun n109 n64 n113 n70 n69 n75 n220 n218 n216 n120 n119 n116 n115 n112 n111 n80 n78 n72 n79 p41 n76 n117 n63 =>
  let n215 : ¬ e215 x := fun p215 => c263 h p41 p215
  let n110 : ¬ e110 x := fun p110 => c259 h p41 p110
  let n74 : ¬ e74 x := fun p74 => c256 h p41 p74
  let n73 : ¬ e73 x := fun p73 => c255 h p41 p73
  let n68 : ¬ e68 x := fun p68 => c254 h p41 p68
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let n71 : ¬ e71 x := fun p71 => c4053 h p71 n110 n109 n113 n69 n75 n120 n119 n116 n115 n112 n111 n78 n72 n66 n117 n63
  let p77 : e77 x := Classical.byContradiction fun n77 => c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let p114 : e114 x := Classical.byContradiction fun n114 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let p217 : e217 x := Classical.byContradiction fun n217 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  c1107 h p114 p217

theorem c4196 {x : ℕ → ℤ} (h : OddEvenBad x) : e109 x → (¬ e96 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e56 x) → (¬ e54 x) → (¬ e52 x) → (¬ e75 x) → (¬ e95 x) → (¬ e93 x) → (¬ e159 x) → (¬ e120 x) → (¬ e119 x) → (¬ e78 x) → (¬ e94 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p109 n96 n104 n103 n101 n56 n54 n52 n75 n95 n93 n159 n120 n119 n78 n94 n76 n117 n42 =>
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n102 : ¬ e102 x := fun p102 => c3755 h p102 n159 n119 p109 n117
  let n118 : ¬ e118 x := fun p118 => c3782 h p118 n56 n54 n52 n75 n78 n76 p109
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c4197 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e118 x) → (¬ e39 x) → (¬ e109 x) → (¬ e96 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e69 x) → (¬ e54 x) → (¬ e75 x) → (¬ e95 x) → (¬ e93 x) → (¬ e120 x) → (¬ e119 x) → (¬ e116 x) → (¬ e115 x) → (¬ e112 x) → (¬ e111 x) → (¬ e78 x) → (¬ e72 x) → e41 x → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n118 n39 n109 n96 n113 n104 n103 n101 n69 n54 n75 n95 n93 n120 n119 n116 n115 n112 n111 n78 n72 p41 n117 n63 n42 =>
  let n110 : ¬ e110 x := fun p110 => c259 h p41 p110
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let p114 : e114 x := Classical.byContradiction fun n114 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c951 h p102 p114

theorem c4203 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → e70 x → (¬ e111 x) → (¬ e115 x) → (¬ e119 x) → (¬ e151 x) → (¬ e157 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p123 p70 n111 n115 n119 n151 n157 n117 n153 =>
  let n155 : ¬ e155 x := fun p155 => c1221 h p123 p155
  let n159 : ¬ e159 x := fun p159 => c1223 h p123 p159
  let n276 : ¬ e276 x := fun p276 => c1241 h p123 p276
  let n278 : ¬ e278 x := fun p278 => c1242 h p123 p278
  let n280 : ¬ e280 x := fun p280 => c1243 h p123 p280
  c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153

theorem c4208 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e154 x) → (¬ e240 x) → (¬ e175 x) → (¬ e173 x) → (¬ e127 x) → (¬ e155 x) → (¬ e159 x) → (¬ e123 x) → (¬ e137 x) → e64 x → (¬ e75 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → e41 x → (¬ e43 x) → (¬ e303 x) → (¬ e121 x) → (¬ e308 x) → (¬ e76 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n154 n240 n175 n173 n127 n155 n159 n123 n137 p64 n75 n151 n135 n79 n157 p41 n43 n303 n121 n308 n76 n153 n46 n63 n42 =>
  let n309 : ¬ e309 x := fun p309 => c269 h p41 p309
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n158 : ¬ e158 x := fun p158 => c3966 h p158 n75 p64 n79 p41 n76 n46
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n179 : ¬ e179 x := fun p179 => c4009 h p179 n154 n75 p64 n159 n155 n79 n151 n157 p41 n76 n153 n46 n63
  let p304 : e304 x := Classical.byContradiction fun n304 => c4127 h n154 n304 n316 n127 n307 n173 n175 n158 n75 n155 n159 p64 n151 n157 n135 n303 n308 n153 n63
  c4010 h p304 n179 n240 n173 n158 n75 n175 p64 n159 n137 n79 n123 n43 n157 n135 n309 n307 n134 n40 n39 n121 n308 n76 n42

theorem c4209 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → e154 x → (¬ e159 x) → (¬ e158 x) → (¬ e54 x) → (¬ e39 x) → (¬ e78 x) → (¬ e75 x) → (¬ e135 x) → (¬ e157 x) → (¬ e134 x) → (¬ e42 x) → False :=
  fun p167 p154 n159 n158 n54 n39 n78 n75 n135 n157 n134 n42 =>
  let n144 : ¬ e144 x := fun p144 => c1586 h p144 p154
  let n143 : ¬ e143 x := fun p143 => c1565 h p143 p154
  let n142 : ¬ e142 x := fun p142 => c1555 h p142 p154
  let n141 : ¬ e141 x := fun p141 => c1515 h p141 p154
  let n136 : ¬ e136 x := fun p136 => c1435 h p136 p167
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4210 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → e154 x → (¬ e159 x) → (¬ e158 x) → (¬ e54 x) → (¬ e39 x) → (¬ e78 x) → (¬ e75 x) → (¬ e135 x) → (¬ e157 x) → (¬ e134 x) → (¬ e42 x) → False :=
  fun p165 p154 n159 n158 n54 n39 n78 n75 n135 n157 n134 n42 =>
  let n144 : ¬ e144 x := fun p144 => c1586 h p144 p154
  let n143 : ¬ e143 x := fun p143 => c1565 h p143 p154
  let n142 : ¬ e142 x := fun p142 => c1555 h p142 p154
  let n141 : ¬ e141 x := fun p141 => c1515 h p141 p154
  let n136 : ¬ e136 x := fun p136 => c1434 h p136 p165
  let n160 : ¬ e160 x := fun p160 => c1774 h p160 p165
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4211 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e165 x) → (¬ e167 x) → (¬ e279 x) → (¬ e277 x) → (¬ e113 x) → (¬ e316 x) → (¬ e276 x) → (¬ e175 x) → (¬ e173 x) → (¬ e125 x) → (¬ e127 x) → (¬ e155 x) → (¬ e159 x) → e64 x → (¬ e111 x) → (¬ e115 x) → (¬ e119 x) → (¬ e151 x) → (¬ e135 x) → (¬ e157 x) → (¬ e315 x) → (¬ e307 x) → (¬ e303 x) → (¬ e308 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n304 n165 n167 n279 n277 n113 n316 n276 n175 n173 n125 n127 n155 n159 p64 n111 n115 n119 n151 n135 n157 n315 n307 n303 n308 n117 n153 =>
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n280 : ¬ e280 x := fun p280 => c4128 h p280 n304 n316 n127 n307 n173 n175 p64 n151 n135 n303 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let p278 : e278 x := Classical.byContradiction fun n278 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  c2042 h p191 p278

theorem c4221 {x : ℕ → ℤ} (h : OddEvenBad x) : e79 x → (¬ e315 x) → (¬ e309 x) → (¬ e307 x) → (¬ e303 x) → (¬ e121 x) → (¬ e308 x) → False :=
  fun p79 n315 n309 n307 n303 n121 n308 =>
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
  let n189 : ¬ e189 x := fun p189 => c739 h p79 p189
  let n191 : ¬ e191 x := fun p191 => c740 h p79 p191
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177

theorem c4232 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e155 x) → (¬ e153 x) → (¬ e315 x) → (¬ e304 x) → (¬ e117 x) → (¬ e79 x) → (¬ e127 x) → (¬ e159 x) → (¬ e175 x) → (¬ e151 x) → (¬ e309 x) → (¬ e235 x) → (¬ e70 x) → (¬ e125 x) → (¬ e316 x) → (¬ e109 x) → (¬ e64 x) → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e76 x) → False :=
  fun n239 n155 n153 n315 n304 n117 n79 n127 n159 n175 n151 n309 n235 n70 n125 n316 n109 n64 n157 n135 n303 n308 n76 =>
  let p191 : e191 x := Classical.byContradiction fun n191 => c3937 h n70 n191 n153 n125 n155 n239 n79 n127 n159 n175 n151 n309 n235 n109 n64 n316 n304 n315 n157 n135 n303 n308 n76 n117
  c3935 h p191 n155 n239 n79 n159 n151 n235 n64 n157 n76 n117 n153

theorem c4233 {x : ℕ → ℤ} (h : OddEvenBad x) : e120 x → (¬ e304 x) → (¬ e127 x) → (¬ e316 x) → e39 x → (¬ e307 x) → (¬ e315 x) → (¬ e303 x) → (¬ e175 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p120 n304 n127 n316 p39 n307 n315 n303 n175 n151 n135 n308 =>
  let n189 : ¬ e189 x := fun p189 => c199 h p39 p189
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n167 : ¬ e167 x := fun p167 => c1180 h p120 p167
  let n191 : ¬ e191 x := fun p191 => c1186 h p120 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4234 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e127 x) → (¬ e316 x) → e39 x → (¬ e307 x) → (¬ e315 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e309 x) → (¬ e119 x) → (¬ e64 x) → (¬ e75 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun n304 n127 n316 p39 n307 n315 n70 n159 n303 n78 n175 n115 n111 n309 n119 n64 n75 n151 n135 n79 n157 n308 n76 n117 n153 n63 =>
  let n235 : ¬ e235 x := fun p235 => c205 h p39 p235
  let n189 : ¬ e189 x := fun p189 => c199 h p39 p189
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n109 : ¬ e109 x := fun p109 => c188 h p39 p109
  let n120 : ¬ e120 x := fun p120 => c4233 h p120 n304 n127 n316 p39 n307 n315 n303 n175 n151 n135 n308
  let n239 : ¬ e239 x := fun p239 => c4060 h p239 n120 n127 n304 n316 p39 n78 n175 n111 n115 n75 n119 n151 n135 n303 n308 n117 n63
  let p155 : e155 x := Classical.byContradiction fun n155 => c4232 h n239 n155 n153 n315 n304 n117 n79 n127 n159 n175 n151 n309 n235 n70 n125 n316 n109 n64 n157 n135 n303 n308 n76
  let n167 : ¬ e167 x := fun p167 => c3815 h n235 n70 n64 n239 n157 p167 n151 n76 n117 n153
  let n191 : ¬ e191 x := fun p191 => c1736 h p155 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4235 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e123 x) → e39 x → (¬ e307 x) → (¬ e175 x) → (¬ e309 x) → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p304 n123 p39 n307 n175 n309 n137 n135 n308 =>
  let n177 : ¬ e177 x := fun p177 => c198 h p39 p177
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let n121 : ¬ e121 x := fun p121 => c190 h p39 p121
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n179 : ¬ e179 x := fun p179 => c2449 h p39 p179 p304
  c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177

theorem c4236 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → e39 x → (¬ e111 x) → (¬ e63 x) → False :=
  fun p127 p39 n111 n63 =>
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n109 : ¬ e109 x := fun p109 => c188 h p39 p109
  let n98 : ¬ e98 x := fun p98 => c187 h p39 p98
  let n97 : ¬ e97 x := fun p97 => c186 h p39 p97
  let n90 : ¬ e90 x := fun p90 => c184 h p39 p90
  let n89 : ¬ e89 x := fun p89 => c183 h p39 p89
  let n66 : ¬ e66 x := fun p66 => c181 h p39 p66
  let n48 : ¬ e48 x := fun p48 => c177 h p39 p48
  let n45 : ¬ e45 x := fun p45 => c174 h p39 p45
  let n33 : ¬ e33 x := fun p33 => c158 h p33 p39
  let n36 : ¬ e36 x := fun p36 => c165 h p36 p127
  let n91 : ¬ e91 x := fun p91 => c785 h p91 p127
  let n92 : ¬ e92 x := fun p92 => c787 h p92 p127
  let n99 : ¬ e99 x := fun p99 => c913 h p99 p127
  let n100 : ¬ e100 x := fun p100 => c919 h p100 p127
  let n112 : ¬ e112 x := fun p112 => c1077 h p112 p127
  c18 h n33 n89 n90 n36 n91 n92 n45 n97 n98 n48 n99 n100 n63 n109 n110 n66 n111 n112

theorem c4237 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → e39 x → (¬ e307 x) → (¬ e315 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun n123 p39 n307 n315 n70 n159 n303 n78 n175 n115 n111 n309 n119 n137 n64 n75 n151 n135 n79 n157 n308 n76 n117 n153 n63 =>
  let n127 : ¬ e127 x := fun p127 => c4236 h p127 p39 n111 n63
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let n121 : ¬ e121 x := fun p121 => c190 h p39 p121
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n304 : ¬ e304 x := fun p304 => c4235 h p304 n123 p39 n307 n175 n309 n137 n135 n308
  c4234 h n304 n127 n316 p39 n307 n315 n70 n159 n303 n78 n175 n115 n111 n309 n119 n64 n75 n151 n135 n79 n157 n308 n76 n117 n153 n63

theorem c4238 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e95 x) → (¬ e28 x) → (¬ e307 x) → (¬ e315 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun p39 n95 n28 n307 n315 n43 n70 n159 n303 n78 n175 n115 n111 n309 n119 n137 n64 n75 n151 n135 n79 n157 n308 n76 n117 n153 n63 =>
  let n40 : ¬ e40 x := fun p40 => c173 h p39 p40
  let n85 : ¬ e85 x := fun p85 => c182 h p39 p85
  let n93 : ¬ e93 x := fun p93 => c185 h p39 p93
  let n109 : ¬ e109 x := fun p109 => c188 h p39 p109
  let n203 : ¬ e203 x := fun p203 => c200 h p39 p203
  let n207 : ¬ e207 x := fun p207 => c201 h p39 p207
  let n215 : ¬ e215 x := fun p215 => c202 h p39 p215
  let p123 : e123 x := Classical.byContradiction fun n123 => c4237 h n123 p39 n307 n315 n70 n159 n303 n78 n175 n115 n111 n309 n119 n137 n64 n75 n151 n135 n79 n157 n308 n76 n117 n153 n63
  let n31 : ¬ e31 x := fun p31 => c151 h p31 p123
  let n87 : ¬ e87 x := fun p87 => c778 h p87 p123
  let n204 : ¬ e204 x := fun p204 => c1225 h p123 p204
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  let n216 : ¬ e216 x := fun p216 => c1228 h p123 p216
  c3035 h n204 n215 n28 n216 n85 n31 n40 n93 n208 n43 n95 n87 n64 n109 n203 n111 n207

theorem c4239 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e120 x) → (¬ e189 x) → (¬ e165 x) → (¬ e125 x) → (¬ e155 x) → (¬ e316 x) → (¬ e173 x) → (¬ e109 x) → (¬ e304 x) → (¬ e127 x) → (¬ e39 x) → (¬ e95 x) → (¬ e307 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun n191 n120 n189 n165 n125 n155 n316 n173 n109 n304 n127 n39 n95 n307 n43 n70 n159 n303 n175 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n42 =>
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n309 : ¬ e309 x := fun p309 => c4114 h p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n44 : ¬ e44 x := fun p44 => c349 h p44 p167
  let n96 : ¬ e96 x := fun p96 => c891 h p96 p167
  let n240 : ¬ e240 x := fun p240 => c1820 h p167 p240
  let p239 : e239 x := Classical.byContradiction fun n239 => c4075 h n239 n316 n70 n240 n191 n125 n109 n127 n304 n155 n315 n159 n309 n175 n137 n64 n151 n79 n157 n135 n303 n308 n76 n117 n153 n46
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n55 : ¬ e55 x := fun p55 => c478 h p55 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  c4101 h n39 p239 n120 n104 n103 n96 n80 n55 n54 n44 n95 n75 n43 n119 n79 n41 n76 n42

theorem c4240 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e120 x) → (¬ e73 x) → (¬ e155 x) → (¬ e316 x) → (¬ e173 x) → (¬ e109 x) → (¬ e304 x) → (¬ e127 x) → (¬ e39 x) → (¬ e95 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n120 n73 n155 n316 n173 n109 n304 n127 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n125 : ¬ e125 x := fun p125 => c4079 h p125 n155 n39 n78 n159 n115 n95 n137 n75 n43 n119 n64 n151 n79 n157 n41 n76 n117 n153 n46 n42
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n165 : ¬ e165 x := fun p165 => c4077 h p165 n173 n307 n155 n39 n78 n159 n175 n115 n137 n75 n43 n119 n64 n151 n79 n157 n135 n41 n308 n76 n117 n153 n46 n42
  let n309 : ¬ e309 x := fun p309 => c4114 h p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42
  let n189 : ¬ e189 x := fun p189 => c4070 h p189 n70 n316 n155 n165 n125 n109 n307 n127 n304 n39 n78 n159 n309 n175 n115 n137 n75 n43 n119 n64 n151 n79 n157 n135 n41 n303 n308 n76 n117 n153 n46 n42
  let n72 : ¬ e72 x := fun p72 => c4059 h p72 n127 n304 n316 n315 n307 n189 n173 n165 n125 n175 n151 n135 n303 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c4239 h n191 n120 n189 n165 n125 n155 n316 n173 n109 n304 n127 n39 n95 n307 n43 n70 n159 n303 n175 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n42
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n116 : ¬ e116 x := fun p116 => c1137 h p116 p191
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n238 : ¬ e238 x := fun p238 => c2036 h p191 p238
  let n240 : ¬ e240 x := fun p240 => c2037 h p191 p240
  let p239 : e239 x := Classical.byContradiction fun n239 => c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46
  let n69 : ¬ e69 x := fun p69 => c619 h p69 p239
  let n113 : ¬ e113 x := fun p113 => c1101 h p113 p239
  let n114 : ¬ e114 x := fun p114 => c1109 h p114 p239
  let n118 : ¬ e118 x := fun p118 => c1145 h p118 p239
  let n110 : ¬ e110 x := fun p110 => c4066 h p110 p239 n120 n39 n78 n95 n75 n43 n119 n79 n41 n76 n42
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c4241 {x : ℕ → ℤ} (h : OddEvenBad x) : e120 x → (¬ e189 x) → (¬ e165 x) → (¬ e125 x) → (¬ e316 x) → (¬ e173 x) → (¬ e304 x) → (¬ e127 x) → (¬ e307 x) → (¬ e315 x) → (¬ e303 x) → (¬ e175 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p120 n189 n165 n125 n316 n173 n304 n127 n307 n315 n303 n175 n151 n135 n308 =>
  let n167 : ¬ e167 x := fun p167 => c1180 h p120 p167
  let n191 : ¬ e191 x := fun p191 => c1186 h p120 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4242 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → (¬ e316 x) → (¬ e173 x) → (¬ e109 x) → (¬ e304 x) → (¬ e127 x) → (¬ e39 x) → (¬ e95 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n155 n316 n173 n109 n304 n127 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n309 : ¬ e309 x := fun p309 => c4114 h p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42
  let n125 : ¬ e125 x := fun p125 => c4079 h p125 n155 n39 n78 n159 n115 n95 n137 n75 n43 n119 n64 n151 n79 n157 n41 n76 n117 n153 n46 n42
  let n165 : ¬ e165 x := fun p165 => c4077 h p165 n173 n307 n155 n39 n78 n159 n175 n115 n137 n75 n43 n119 n64 n151 n79 n157 n135 n41 n308 n76 n117 n153 n46 n42
  let n189 : ¬ e189 x := fun p189 => c4070 h p189 n70 n316 n155 n165 n125 n109 n307 n127 n304 n39 n78 n159 n309 n175 n115 n137 n75 n43 n119 n64 n151 n79 n157 n135 n41 n303 n308 n76 n117 n153 n46 n42
  let n120 : ¬ e120 x := fun p120 => c4241 h p120 n189 n165 n125 n316 n173 n304 n127 n307 n315 n303 n175 n151 n135 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c4239 h n191 n120 n189 n165 n125 n155 n316 n173 n109 n304 n127 n39 n95 n307 n43 n70 n159 n303 n175 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n42
  let p73 : e73 x := Classical.byContradiction fun n73 => c4240 h n120 n73 n155 n316 n173 n109 n304 n127 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  c674 h p73 p191

theorem c4243 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e316 x) → (¬ e173 x) → (¬ e109 x) → (¬ e304 x) → (¬ e127 x) → (¬ e39 x) → (¬ e95 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n316 n173 n109 n304 n127 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let p155 : e155 x := Classical.byContradiction fun n155 => c4242 h n155 n316 n173 n109 n304 n127 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  let n125 : ¬ e125 x := fun p125 => c1253 h p125 p155
  let n165 : ¬ e165 x := fun p165 => c1726 h p155 p165
  let n167 : ¬ e167 x := fun p167 => c1727 h p155 p167
  let n189 : ¬ e189 x := fun p189 => c1735 h p155 p189
  let n191 : ¬ e191 x := fun p191 => c1736 h p155 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4244 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e39 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e78 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p121 n39 n43 n70 n159 n78 n119 n137 n64 n75 n41 n151 n79 n157 n76 n117 n153 n46 n42 =>
  let n40 : ¬ e40 x := fun p40 => c227 h p40 p121
  let n44 : ¬ e44 x := fun p44 => c340 h p44 p121
  let n55 : ¬ e55 x := fun p55 => c463 h p55 p121
  let n73 : ¬ e73 x := fun p73 => c656 h p73 p121
  let n155 : ¬ e155 x := fun p155 => c1199 h p121 p155
  let n236 : ¬ e236 x := fun p236 => c1204 h p121 p236
  let n238 : ¬ e238 x := fun p238 => c1205 h p121 p238
  let n240 : ¬ e240 x := fun p240 => c1206 h p121 p240
  let p239 : e239 x := Classical.byContradiction fun n239 => c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  c4140 h p239 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42

theorem c4245 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e109 x) → (¬ e304 x) → (¬ e127 x) → (¬ e123 x) → (¬ e39 x) → (¬ e95 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n173 n109 n304 n127 n123 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n121 : ¬ e121 x := fun p121 => c4244 h p121 n39 n43 n70 n159 n78 n119 n137 n64 n75 n41 n151 n79 n157 n76 n117 n153 n46 n42
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n309 : ¬ e309 x := fun p309 => c4114 h p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42
  let p316 : e316 x := Classical.byContradiction fun n316 => c4243 h n316 n173 n109 n304 n127 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308

theorem c4246 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e39 x) → (¬ e43 x) → (¬ e159 x) → (¬ e78 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p173 n39 n43 n159 n78 n115 n111 n119 n137 n64 n75 n41 n151 n79 n157 n76 n117 n153 n46 n42 =>
  let n155 : ¬ e155 x := fun p155 => c1728 h p155 p173
  c4082 h p173 n155 n39 n78 n159 n111 n115 n137 n75 n43 n119 n64 n151 n79 n157 n41 n76 n117 n153 n46 n42

theorem c4247 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e165 x) → (¬ e125 x) → (¬ e155 x) → e109 x → (¬ e304 x) → (¬ e127 x) → (¬ e316 x) → (¬ e173 x) → (¬ e307 x) → (¬ e315 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → False :=
  fun n191 n165 n125 n155 p109 n304 n127 n316 n173 n307 n315 n70 n159 n303 n78 n175 n119 n137 n64 n75 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 =>
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n150 : ¬ e150 x := fun p150 => c1044 h p109 p150
  let n72 : ¬ e72 x := fun p72 => c643 h p72 p109
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n238 : ¬ e238 x := fun p238 => c3768 h p238 n315 n304 n316 n175 n151 n191 n307 n173 n165 n127 n125 n135 p109
  let n236 : ¬ e236 x := fun p236 => c3769 h p236 n315 n304 n316 n175 n151 n191 n307 n173 n165 n127 n125 n135 p109
  let n66 : ¬ e66 x := fun p66 => c576 h p66 p167
  let n73 : ¬ e73 x := fun p73 => c668 h p73 p167
  let n152 : ¬ e152 x := fun p152 => c1688 h p152 p167
  let n156 : ¬ e156 x := fun p156 => c1743 h p156 p167
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  let n240 : ¬ e240 x := fun p240 => c1820 h p167 p240
  let n239 : ¬ e239 x := fun p239 => c4193 h p239 n75 n157 n160 n159 n156 n155 n152 n151 n150 n78 n72 n66 n153 n63
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4248 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → e109 x → (¬ e304 x) → (¬ e127 x) → (¬ e316 x) → (¬ e173 x) → (¬ e39 x) → (¬ e95 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n155 p109 n304 n127 n316 n173 n39 n95 n43 n70 n159 n303 n78 n175 n115 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n237 : ¬ e237 x := fun p237 => c3616 h n79 p237 n119 p109 n117
  let n150 : ¬ e150 x := fun p150 => c1044 h p109 p150
  let n72 : ¬ e72 x := fun p72 => c643 h p72 p109
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n125 : ¬ e125 x := fun p125 => c4079 h p125 n155 n39 n78 n159 n115 n95 n137 n75 n43 n119 n64 n151 n79 n157 n41 n76 n117 n153 n46 n42
  let n165 : ¬ e165 x := fun p165 => c4077 h p165 n173 n307 n155 n39 n78 n159 n175 n115 n137 n75 n43 n119 n64 n151 n79 n157 n135 n41 n308 n76 n117 n153 n46 n42
  let p191 : e191 x := Classical.byContradiction fun n191 => c4247 h n191 n165 n125 n155 p109 n304 n127 n316 n173 n307 n315 n70 n159 n303 n78 n175 n119 n137 n64 n75 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n152 : ¬ e152 x := fun p152 => c1692 h p152 p191
  let n156 : ¬ e156 x := fun p156 => c1747 h p156 p191
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  let p239 : e239 x := Classical.byContradiction fun n239 => c3735 h p191 n153 n239 n159 n157 n76 n237 p109
  c4193 h p239 n75 n157 n160 n159 n156 n155 n152 n151 n150 n78 n72 n66 n153 n63

theorem c4249 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e127 x) → (¬ e123 x) → (¬ e39 x) → (¬ e95 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n304 n127 n123 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n121 : ¬ e121 x := fun p121 => c4244 h p121 n39 n43 n70 n159 n78 n119 n137 n64 n75 n41 n151 n79 n157 n76 n117 n153 n46 n42
  let n309 : ¬ e309 x := fun p309 => c4114 h p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n173 : ¬ e173 x := fun p173 => c4246 h p173 n39 n43 n159 n78 n115 n111 n119 n137 n64 n75 n41 n151 n79 n157 n76 n117 n153 n46 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let p109 : e109 x := Classical.byContradiction fun n109 => c4245 h n173 n109 n304 n127 n123 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  let n237 : ¬ e237 x := fun p237 => c3616 h n79 p237 n119 p109 n117
  let n179 : ¬ e179 x := fun p179 => c3706 h p179 n137 n151 n157 n76 n237 p109
  let p155 : e155 x := Classical.byContradiction fun n155 => c4248 h n155 p109 n304 n127 n316 n173 n39 n95 n43 n70 n159 n303 n78 n175 n115 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  let n125 : ¬ e125 x := fun p125 => c1253 h p125 p155
  let n165 : ¬ e165 x := fun p165 => c1726 h p155 p165
  let n177 : ¬ e177 x := fun p177 => c1730 h p155 p177
  let n191 : ¬ e191 x := fun p191 => c1736 h p155 p191
  c3765 h p155 n179 n151 n191 n307 n177 n173 n165 n127 n125 n123 n121 n315 n135 n137 p109

theorem c4250 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → (¬ e240 x) → (¬ e239 x) → (¬ e73 x) → (¬ e155 x) → (¬ e70 x) → (¬ e159 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p179 n240 n239 n73 n155 n70 n159 n119 n137 n64 n151 n79 n157 n76 n117 n153 n46 =>
  let n236 : ¬ e236 x := fun p236 => c1921 h p179 p236
  let n238 : ¬ e238 x := fun p238 => c1922 h p179 p238
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4251 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e240 x) → (¬ e239 x) → (¬ e73 x) → (¬ e155 x) → e304 x → (¬ e123 x) → (¬ e173 x) → (¬ e121 x) → (¬ e307 x) → (¬ e70 x) → (¬ e159 x) → (¬ e175 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n240 n239 n73 n155 p304 n123 n173 n121 n307 n70 n159 n175 n309 n119 n137 n64 n151 n135 n79 n157 n308 n76 n117 n153 n46 =>
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n179 : ¬ e179 x := fun p179 => c4250 h p179 n240 n239 n73 n155 n70 n159 n119 n137 n64 n151 n79 n157 n76 n117 n153 n46
  let p177 : e177 x := Classical.byContradiction fun n177 => c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177
  let n236 : ¬ e236 x := fun p236 => c1903 h p177 p236
  let n238 : ¬ e238 x := fun p238 => c1904 h p177 p238
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4252 {x : ℕ → ℤ} (h : OddEvenBad x) : e240 x → e304 x → (¬ e123 x) → (¬ e173 x) → (¬ e121 x) → (¬ e307 x) → (¬ e175 x) → (¬ e309 x) → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p240 p304 n123 n173 n121 n307 n175 n309 n137 n135 n308 =>
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n177 : ¬ e177 x := fun p177 => c1905 h p177 p240
  let n179 : ¬ e179 x := fun p179 => c1923 h p179 p240
  c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177

theorem c4253 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → e304 x → (¬ e123 x) → (¬ e173 x) → (¬ e121 x) → (¬ e39 x) → (¬ e307 x) → (¬ e43 x) → (¬ e78 x) → (¬ e175 x) → (¬ e309 x) → (¬ e137 x) → (¬ e75 x) → (¬ e41 x) → (¬ e135 x) → (¬ e79 x) → (¬ e308 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p239 p304 n123 n173 n121 n39 n307 n43 n78 n175 n309 n137 n75 n41 n135 n79 n308 n76 n42 =>
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n55 : ¬ e55 x := fun p55 => c478 h p55 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n179 : ¬ e179 x := fun p179 => c4086 h p179 n80 n77 n56 n55 n54 n53 n52 p304 n39 n78 n75 n43 n79 n41 n76 n42
  let p177 : e177 x := Classical.byContradiction fun n177 => c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177
  let n40 : ¬ e40 x := fun p40 => c235 h p40 p177
  let n44 : ¬ e44 x := fun p44 => c352 h p44 p177
  c4140 h p239 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42

theorem c4254 {x : ℕ → ℤ} (h : OddEvenBad x) : e73 x → e304 x → (¬ e123 x) → (¬ e173 x) → (¬ e121 x) → (¬ e307 x) → (¬ e175 x) → (¬ e309 x) → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p73 p304 n123 n173 n121 n307 n175 n309 n137 n135 n308 =>
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n177 : ¬ e177 x := fun p177 => c671 h p73 p177
  let n179 : ¬ e179 x := fun p179 => c672 h p73 p179
  c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177

theorem c4255 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e123 x) → (¬ e173 x) → (¬ e39 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e78 x) → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p304 n123 n173 n39 n43 n70 n159 n78 n175 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n42 =>
  let n121 : ¬ e121 x := fun p121 => c4244 h p121 n39 n43 n70 n159 n78 n119 n137 n64 n75 n41 n151 n79 n157 n76 n117 n153 n46 n42
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n309 : ¬ e309 x := fun p309 => c4114 h p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n240 : ¬ e240 x := fun p240 => c4252 h p240 p304 n123 n173 n121 n307 n175 n309 n137 n135 n308
  let n239 : ¬ e239 x := fun p239 => c4253 h p239 p304 n123 n173 n121 n39 n307 n43 n78 n175 n309 n137 n75 n41 n135 n79 n308 n76 n42
  let n73 : ¬ e73 x := fun p73 => c4254 h p73 p304 n123 n173 n121 n307 n175 n309 n137 n135 n308
  let p155 : e155 x := Classical.byContradiction fun n155 => c4251 h n240 n239 n73 n155 p304 n123 n173 n121 n307 n70 n159 n175 n309 n119 n137 n64 n151 n135 n79 n157 n308 n76 n117 n153 n46
  let n177 : ¬ e177 x := fun p177 => c1730 h p155 p177
  let n179 : ¬ e179 x := fun p179 => c1731 h p155 p179
  c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177

theorem c4256 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e39 x) → (¬ e95 x) → (¬ e43 x) → (¬ e159 x) → (¬ e78 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p127 n39 n95 n43 n159 n78 n119 n137 n64 n75 n41 n151 n79 n157 n76 n117 n153 n46 n42 =>
  let n155 : ¬ e155 x := fun p155 => c1283 h p127 p155
  c4084 h p127 n155 n39 n78 n159 n95 n137 n75 n43 n119 n64 n151 n79 n157 n41 n76 n117 n153 n46 n42

theorem c4257 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e39 x) → (¬ e95 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n123 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n127 : ¬ e127 x := fun p127 => c4256 h p127 n39 n95 n43 n159 n78 n119 n137 n64 n75 n41 n151 n79 n157 n76 n117 n153 n46 n42
  let n173 : ¬ e173 x := fun p173 => c4246 h p173 n39 n43 n159 n78 n115 n111 n119 n137 n64 n75 n41 n151 n79 n157 n76 n117 n153 n46 n42
  let n304 : ¬ e304 x := fun p304 => c4255 h p304 n123 n173 n39 n43 n70 n159 n78 n175 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n42
  c4249 h n304 n127 n123 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42

theorem c4258 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e95 x) → (¬ e42 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → False :=
  fun n39 n95 n42 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 =>
  let p123 : e123 x := Classical.byContradiction fun n123 => c4257 h n123 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  let n44 : ¬ e44 x := fun p44 => c341 h p44 p123
  let n54 : ¬ e54 x := fun p54 => c447 h p54 p123
  let n55 : ¬ e55 x := fun p55 => c464 h p55 p123
  let n73 : ¬ e73 x := fun p73 => c657 h p73 p123
  let n80 : ¬ e80 x := fun p80 => c747 h p80 p123
  let n96 : ¬ e96 x := fun p96 => c883 h p96 p123
  let n103 : ¬ e103 x := fun p103 => c970 h p103 p123
  let n104 : ¬ e104 x := fun p104 => c995 h p104 p123
  let n120 : ¬ e120 x := fun p120 => c1169 h p120 p123
  let n155 : ¬ e155 x := fun p155 => c1221 h p123 p155
  let n236 : ¬ e236 x := fun p236 => c1234 h p123 p236
  let n238 : ¬ e238 x := fun p238 => c1235 h p123 p238
  let n240 : ¬ e240 x := fun p240 => c1236 h p123 p240
  let n239 : ¬ e239 x := fun p239 => c4101 h n39 p239 n120 n104 n103 n96 n80 n55 n54 n44 n95 n75 n43 n119 n79 n41 n76 n42
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4259 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e28 x) → (¬ e43 x) → (¬ e70 x) → (¬ e159 x) → (¬ e303 x) → (¬ e78 x) → (¬ e175 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n95 n28 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n309 : ¬ e309 x := fun p309 => c4114 h p309 n137 n119 n151 n79 n157 n76 n117 n153 n46 n42
  let n39 : ¬ e39 x := fun p39 => c4238 h p39 n95 n28 n307 n315 n43 n70 n159 n303 n78 n175 n115 n111 n309 n119 n137 n64 n75 n151 n135 n79 n157 n308 n76 n117 n153 n63
  c4258 h n39 n95 n42 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63

theorem c4264 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e316 x) → (¬ e304 x) → (¬ e173 x) → (¬ e165 x) → (¬ e125 x) → (¬ e127 x) → e70 x → (¬ e315 x) → (¬ e307 x) → (¬ e303 x) → (¬ e175 x) → (¬ e151 x) → (¬ e135 x) → (¬ e157 x) → (¬ e308 x) → (¬ e153 x) → False :=
  fun n191 n316 n304 n173 n165 n125 n127 p70 n315 n307 n303 n175 n151 n135 n157 n308 n153 =>
  let n189 : ¬ e189 x := fun p189 => c627 h p70 p189
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c3817 h p70 n157 p167 n189 n151 n191 n316 n315 n153

theorem c4266 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e70 x → (¬ e159 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e151 x) → (¬ e157 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p191 p70 n159 n115 n111 n119 n151 n157 n117 n153 =>
  let n155 : ¬ e155 x := fun p155 => c1736 h p155 p191
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  let n280 : ¬ e280 x := fun p280 => c2043 h p191 p280
  c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153

theorem c4267 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → e70 x → (¬ e159 x) → (¬ e115 x) → (¬ e111 x) → (¬ e119 x) → (¬ e151 x) → (¬ e157 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p121 p70 n159 n115 n111 n119 n151 n157 n117 n153 =>
  let n155 : ¬ e155 x := fun p155 => c1199 h p121 p155
  let n276 : ¬ e276 x := fun p276 => c1209 h p121 p276
  let n278 : ¬ e278 x := fun p278 => c1210 h p121 p278
  let n280 : ¬ e280 x := fun p280 => c1211 h p121 p280
  c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153

theorem c4270 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → e303 x → False :=
  fun p239 p303 =>
  let n94 : ¬ e94 x := fun p94 => c840 h p94 p303
  let n93 : ¬ e93 x := fun p93 => c820 h p93 p303
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  c3073 h p239 p303 n93 n104 n94

theorem c4273 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e155 x) → (¬ e70 x) → (¬ e159 x) → e78 x → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p165 n155 n70 n159 p78 n119 n64 n151 n79 n157 n76 n117 n153 =>
  let n239 : ¬ e239 x := fun p239 => c721 h p78 p239
  let n235 : ¬ e235 x := fun p235 => c719 h p78 p235
  let n73 : ¬ e73 x := fun p73 => c667 h p73 p165
  let n236 : ¬ e236 x := fun p236 => c1801 h p165 p236
  let n238 : ¬ e238 x := fun p238 => c1802 h p165 p238
  let n240 : ¬ e240 x := fun p240 => c1803 h p165 p240
  c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153

theorem c4274 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e155 x) → (¬ e70 x) → (¬ e159 x) → e78 x → (¬ e119 x) → (¬ e64 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p125 n155 n70 n159 p78 n119 n64 n151 n79 n157 n76 n117 n153 =>
  let n239 : ¬ e239 x := fun p239 => c721 h p78 p239
  let n235 : ¬ e235 x := fun p235 => c719 h p78 p235
  let n73 : ¬ e73 x := fun p73 => c658 h p73 p125
  let n236 : ¬ e236 x := fun p236 => c1262 h p125 p236
  let n238 : ¬ e238 x := fun p238 => c1263 h p125 p238
  let n240 : ¬ e240 x := fun p240 => c1264 h p125 p240
  c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153

theorem c4275 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → (¬ e127 x) → (¬ e304 x) → (¬ e173 x) → (¬ e307 x) → (¬ e70 x) → (¬ e303 x) → (¬ e159 x) → e78 x → (¬ e175 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n155 n127 n304 n173 n307 n70 n303 n159 p78 n175 n309 n119 n137 n64 n151 n135 n79 n157 n308 n76 n117 n153 =>
  let n239 : ¬ e239 x := fun p239 => c721 h p78 p239
  let n235 : ¬ e235 x := fun p235 => c719 h p78 p235
  let n167 : ¬ e167 x := fun p167 => c3815 h n235 n70 n64 n239 n157 p167 n151 n76 n117 n153
  let n315 : ¬ e315 x := fun p315 => c722 h p78 p315
  let n189 : ¬ e189 x := fun p189 => c718 h p78 p189
  let n123 : ¬ e123 x := fun p123 => c709 h p78 p123
  let n191 : ¬ e191 x := fun p191 => c3935 h p191 n155 n239 n79 n159 n151 n235 n64 n157 n76 n117 n153
  let n165 : ¬ e165 x := fun p165 => c4273 h p165 n155 n70 n159 p78 n119 n64 n151 n79 n157 n76 n117 n153
  let n125 : ¬ e125 x := fun p125 => c4274 h p125 n155 n70 n159 p78 n119 n64 n151 n79 n157 n76 n117 n153
  let p316 : e316 x := Classical.byContradiction fun n316 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let p121 : e121 x := Classical.byContradiction fun n121 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n73 : ¬ e73 x := fun p73 => c656 h p73 p121
  let n236 : ¬ e236 x := fun p236 => c1204 h p121 p236
  let n238 : ¬ e238 x := fun p238 => c1205 h p121 p238
  let n240 : ¬ e240 x := fun p240 => c1206 h p121 p240
  c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153


end Erdos789.Ten
