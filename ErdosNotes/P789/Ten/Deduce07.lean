import ErdosNotes.P789.Ten.Deduce06

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c4276 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e304 x) → (¬ e173 x) → (¬ e307 x) → (¬ e70 x) → (¬ e303 x) → (¬ e159 x) → e78 x → (¬ e175 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n127 n304 n173 n307 n70 n303 n159 p78 n175 n309 n119 n137 n64 n151 n135 n79 n157 n308 n76 n117 n153 =>
  let n239 : ¬ e239 x := fun p239 => c721 h p78 p239
  let n235 : ¬ e235 x := fun p235 => c719 h p78 p235
  let n167 : ¬ e167 x := fun p167 => c3815 h n235 n70 n64 n239 n157 p167 n151 n76 n117 n153
  let n315 : ¬ e315 x := fun p315 => c722 h p78 p315
  let n189 : ¬ e189 x := fun p189 => c718 h p78 p189
  let n123 : ¬ e123 x := fun p123 => c709 h p78 p123
  let p155 : e155 x := Classical.byContradiction fun n155 => c4275 h n155 n127 n304 n173 n307 n70 n303 n159 p78 n175 n309 n119 n137 n64 n151 n135 n79 n157 n308 n76 n117 n153
  let n121 : ¬ e121 x := fun p121 => c1199 h p121 p155
  let n125 : ¬ e125 x := fun p125 => c1253 h p125 p155
  let n165 : ¬ e165 x := fun p165 => c1726 h p155 p165
  let n191 : ¬ e191 x := fun p191 => c1736 h p155 p191
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4278 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e155 x) → e304 x → (¬ e173 x) → (¬ e307 x) → (¬ e70 x) → (¬ e159 x) → (¬ e239 x) → (¬ e123 x) → (¬ e175 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e64 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n121 n155 p304 n173 n307 n70 n159 n239 n123 n175 n309 n119 n137 n64 n151 n135 n79 n157 n308 n76 n117 n153 n46 =>
  let n240 : ¬ e240 x := fun p240 => c4252 h p240 p304 n123 n173 n121 n307 n175 n309 n137 n135 n308
  let n73 : ¬ e73 x := fun p73 => c4254 h p73 p304 n123 n173 n121 n307 n175 n309 n137 n135 n308
  c4251 h n240 n239 n73 n155 p304 n123 n173 n121 n307 n70 n159 n175 n309 n119 n137 n64 n151 n135 n79 n157 n308 n76 n117 n153 n46

theorem c4285 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e179 x) → e304 x → (¬ e308 x) → (¬ e177 x) → (¬ e123 x) → (¬ e175 x) → (¬ e173 x) → (¬ e309 x) → (¬ e307 x) → (¬ e121 x) → (¬ e135 x) → (¬ e137 x) → False :=
  fun n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137 =>
  let p161 : e161 x := Classical.byContradiction fun n161 => c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177
  c1786 h p161 p304

theorem c4298 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → e154 x → (¬ e159 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e44 x) → (¬ e43 x) → (¬ e40 x) → (¬ e39 x) → (¬ e75 x) → (¬ e41 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p167 p154 n159 n80 n78 n56 n55 n54 n52 n44 n43 n40 n39 n75 n41 n135 n79 n157 n76 n42 =>
  let n239 : ¬ e239 x := fun p239 => c4140 h p239 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let n240 : ¬ e240 x := fun p240 => c1820 h p167 p240
  c4129 h p167 p154 n239 n240 n75 n159 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n157 n135 n41 n43 n76 n42

theorem c4299 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → e154 x → (¬ e159 x) → (¬ e119 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e44 x) → (¬ e43 x) → (¬ e40 x) → (¬ e39 x) → (¬ e75 x) → (¬ e41 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p165 p154 n159 n119 n80 n78 n56 n55 n54 n52 n44 n43 n40 n39 n75 n41 n135 n79 n157 n76 n117 n42 =>
  let n239 : ¬ e239 x := fun p239 => c4140 h p239 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let n95 : ¬ e95 x := fun p95 => c861 h p95 p165
  let n240 : ¬ e240 x := fun p240 => c1803 h p165 p240
  c4130 h p165 p154 n95 n239 n240 n75 n159 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n119 n157 n135 n41 n43 n76 n117 n42

theorem c4300 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e125 x) → (¬ e165 x) → (¬ e167 x) → (¬ e279 x) → (¬ e277 x) → (¬ e113 x) → (¬ e304 x) → (¬ e316 x) → (¬ e127 x) → (¬ e155 x) → (¬ e173 x) → (¬ e115 x) → (¬ e303 x) → (¬ e111 x) → (¬ e175 x) → (¬ e159 x) → (¬ e307 x) → (¬ e119 x) → e64 x → (¬ e151 x) → (¬ e135 x) → (¬ e157 x) → (¬ e308 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n125 n165 n167 n279 n277 n113 n304 n316 n127 n155 n173 n115 n303 n111 n175 n159 n307 n119 p64 n151 n135 n157 n308 n117 n153 =>
  let n315 : ¬ e315 x := fun p315 => c564 h p64 p315
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let p276 : e276 x := Classical.byContradiction fun n276 => c4211 h n304 n165 n167 n279 n277 n113 n316 n276 n175 n173 n125 n127 n155 n159 p64 n111 n115 n119 n151 n135 n157 n315 n307 n303 n308 n117 n153
  c2041 h p191 p276

theorem c4301 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e316 x) → (¬ e155 x) → (¬ e173 x) → (¬ e115 x) → (¬ e303 x) → (¬ e111 x) → (¬ e175 x) → (¬ e159 x) → (¬ e119 x) → e64 x → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n304 n316 n155 n173 n115 n303 n111 n175 n159 n119 p64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n63 n42 =>
  let n43 : ¬ e43 x := fun p43 => c302 h p43 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n158 : ¬ e158 x := fun p158 => c4123 h p158 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let n127 : ¬ e127 x := fun p127 => c4138 h p127 n111 n115 n158 n75 n155 n159 p64 n119 n151 n157 n117 n153 n63
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n280 : ¬ e280 x := fun p280 => c4128 h p280 n304 n316 n127 n307 n173 n175 p64 n151 n135 n303 n308
  let p154 : e154 x := Classical.byContradiction fun n154 => c4127 h n154 n304 n316 n127 n307 n173 n175 n158 n75 n155 n159 p64 n151 n157 n135 n303 n308 n153 n63
  let n113 : ¬ e113 x := fun p113 => c1091 h p113 p154
  let n277 : ¬ e277 x := fun p277 => c1723 h p154 p277
  let n279 : ¬ e279 x := fun p279 => c1724 h p154 p279
  let n167 : ¬ e167 x := fun p167 => c4298 h p167 p154 n159 n80 n78 n56 n55 n54 n52 n44 n43 n40 n39 n75 n41 n135 n79 n157 n76 n42
  let n165 : ¬ e165 x := fun p165 => c4299 h p165 p154 n159 n119 n80 n78 n56 n55 n54 n52 n44 n43 n40 n39 n75 n41 n135 n79 n157 n76 n117 n42
  let p125 : e125 x := Classical.byContradiction fun n125 => c4300 h n125 n165 n167 n279 n277 n113 n304 n316 n127 n155 n173 n115 n303 n111 n175 n159 n307 n119 p64 n151 n135 n157 n308 n117 n153
  let n276 : ¬ e276 x := fun p276 => c1267 h p125 p276
  let n278 : ¬ e278 x := fun p278 => c1268 h p125 p278
  c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153

theorem c4303 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e70 x) → (¬ e111 x) → (¬ e119 x) → (¬ e30 x) → e64 x → (¬ e75 x) → (¬ e41 x) → (¬ e79 x) → (¬ e32 x) → (¬ e27 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p121 n70 n111 n119 n30 p64 n75 n41 n79 n32 n27 n76 n117 n63 n42 =>
  let n110 : ¬ e110 x := fun p110 => c558 h p64 p110
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n74 : ¬ e74 x := fun p74 => c554 h p64 p74
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n43 : ¬ e43 x := fun p43 => c302 h p43 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n28 : ¬ e28 x := fun p28 => c124 h p28 p121
  let n31 : ¬ e31 x := fun p31 => c150 h p31 p121
  let n73 : ¬ e73 x := fun p73 => c656 h p73 p121
  let n85 : ¬ e85 x := fun p85 => c771 h p85 p121
  let n87 : ¬ e87 x := fun p87 => c777 h p87 p121
  let n88 : ¬ e88 x := fun p88 => c779 h p88 p121
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  let n96 : ¬ e96 x := fun p96 => c882 h p96 p121
  let n101 : ¬ e101 x := fun p101 => c924 h p101 p121
  let n103 : ¬ e103 x := fun p103 => c969 h p103 p121
  let n104 : ¬ e104 x := fun p104 => c994 h p104 p121
  let n112 : ¬ e112 x := fun p112 => c1076 h p112 p121
  let n120 : ¬ e120 x := fun p120 => c1168 h p120 p121
  let n94 : ¬ e94 x := fun p94 => c2523 h p64 p94 p121
  let n53 : ¬ e53 x := fun p53 => c4048 h p53 n96 n104 n103 n101 n93 n75 n54 n39 n95 n120 n119 n78 n117 n42
  let p86 : e86 x := Classical.byContradiction fun n86 => c15 h n27 n85 n86 n30 n87 n88 n39 n93 n94 n42 n95 n96 n63 n109 n110 n66 n111 n112
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n29 : ¬ e29 x := fun p29 => c130 h p29 p86
  let n71 : ¬ e71 x := fun p71 => c636 h p71 p77
  c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73

theorem c4305 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e115 x) → (¬ e111 x) → (¬ e159 x) → (¬ e119 x) → (¬ e30 x) → e64 x → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e32 x) → (¬ e27 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p121 n115 n111 n159 n119 n30 p64 n75 n41 n151 n79 n157 n32 n27 n76 n117 n153 n63 n42 =>
  let n70 : ¬ e70 x := fun p70 => c4267 h p121 p70 n159 n115 n111 n119 n151 n157 n117 n153
  c4303 h p121 n70 n111 n119 n30 p64 n75 n41 n79 n32 n27 n76 n117 n63 n42

theorem c4307 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e53 x) → (¬ e70 x) → e303 x → (¬ e30 x) → (¬ e80 x) → (¬ e78 x) → (¬ e74 x) → (¬ e72 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e44 x) → (¬ e43 x) → (¬ e40 x) → (¬ e39 x) → (¬ e75 x) → (¬ e41 x) → (¬ e79 x) → (¬ e32 x) → (¬ e27 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun n53 n70 p303 n30 n80 n78 n74 n72 n69 n56 n55 n54 n52 n44 n43 n40 n39 n75 n41 n79 n32 n27 n76 n42 =>
  let n73 : ¬ e73 x := fun p73 => c675 h p73 p303
  let n31 : ¬ e31 x := fun p31 => c152 h p31 p303
  let n29 : ¬ e29 x := fun p29 => c131 h p29 p303
  let n28 : ¬ e28 x := fun p28 => c126 h p28 p303
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p71 : e71 x := Classical.byContradiction fun n71 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  c636 h p71 p77

theorem c4308 {x : ℕ → ℤ} (h : OddEvenBad x) : e53 x → (¬ e232 x) → (¬ e240 x) → (¬ e228 x) → (¬ e143 x) → (¬ e141 x) → (¬ e159 x) → (¬ e239 x) → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e40 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → False :=
  fun p53 n232 n240 n228 n143 n141 n159 n239 n55 n52 n43 n40 n135 n79 n157 n76 =>
  let n227 : ¬ e227 x := fun p227 => c438 h p53 p227
  let n231 : ¬ e231 x := fun p231 => c439 h p53 p231
  c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227

theorem c4309 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e175 x) → (¬ e159 x) → (¬ e119 x) → (¬ e30 x) → e64 x → (¬ e75 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e32 x) → (¬ e27 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p303 n175 n159 n119 n30 p64 n75 n41 n151 n135 n79 n157 n32 n27 n308 n76 n117 n153 n63 n42 =>
  let n43 : ¬ e43 x := fun p43 => c302 h p43 p64
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n239 : ¬ e239 x := fun p239 => c4140 h p239 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let n158 : ¬ e158 x := fun p158 => c4123 h p158 n75 n80 n78 n56 n55 n54 n52 n44 n40 n39 n79 n41 n43 n76 n42
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n74 : ¬ e74 x := fun p74 => c554 h p64 p74
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n141 : ¬ e141 x := fun p141 => c1549 h p141 p303
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  let n152 : ¬ e152 x := fun p152 => c1693 h p152 p303
  let n155 : ¬ e155 x := fun p155 => c1737 h p155 p303
  let n156 : ¬ e156 x := fun p156 => c1749 h p156 p303
  let n160 : ¬ e160 x := fun p160 => c1782 h p160 p303
  let n181 : ¬ e181 x := fun p181 => c1951 h p181 p303
  let n183 : ¬ e183 x := fun p183 => c1988 h p183 p303
  let n199 : ¬ e199 x := fun p199 => c2081 h p199 p303
  let n228 : ¬ e228 x := fun p228 => c2108 h p228 p303
  let n240 : ¬ e240 x := fun p240 => c2137 h p240 p303
  let n311 : ¬ e311 x := fun p311 => c2222 h p303 p311
  let n312 : ¬ e312 x := fun p312 => c2223 h p303 p312
  let p154 : e154 x := Classical.byContradiction fun n154 => c4163 h n75 n154 n160 n159 n156 n155 n152 n150 n80 n78 n72 n69 n66 n56 n55 n54 n52 n44 n40 n39 n79 n151 n157 n41 n43 n76 n153 n63 n42
  let n232 : ¬ e232 x := fun p232 => c1720 h p154 p232
  let n53 : ¬ e53 x := fun p53 => c4308 h p53 n232 n240 n228 n143 n141 n159 n239 n55 n52 n43 n40 n135 n79 n157 n76
  let p70 : e70 x := Classical.byContradiction fun n70 => c4307 h n53 n70 p303 n30 n80 n78 n74 n72 n69 n56 n55 n54 n52 n44 n43 n40 n39 n75 n41 n79 n32 n27 n76 n42
  let n197 : ¬ e197 x := fun p197 => c629 h p70 p197
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  let p173 : e173 x := Classical.byContradiction fun n173 => c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199
  let n115 : ¬ e115 x := fun p115 => c1125 h p115 p173
  c4144 h p173 n115 n158 n75 n155 n159 p64 n119 n151 n157 n117 n153 n63

theorem c4316 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e70 x) → (¬ e155 x) → (¬ e159 x) → (¬ e64 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p167 n70 n155 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46 =>
  let n73 : ¬ e73 x := fun p73 => c668 h p73 p167
  let n236 : ¬ e236 x := fun p236 => c1818 h p167 p236
  let n238 : ¬ e238 x := fun p238 => c1819 h p167 p238
  let n240 : ¬ e240 x := fun p240 => c1820 h p167 p240
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4317 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → (¬ e165 x) → (¬ e125 x) → (¬ e70 x) → (¬ e304 x) → (¬ e127 x) → (¬ e316 x) → (¬ e307 x) → (¬ e155 x) → (¬ e315 x) → (¬ e303 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p189 n165 n125 n70 n304 n127 n316 n307 n155 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46 =>
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n109 : ¬ e109 x := fun p109 => c1045 h p109 p189
  let n240 : ¬ e240 x := fun p240 => c2024 h p189 p240
  c4065 h n239 n240 n315 n70 n155 n165 n316 n125 n109 n307 n127 n304 n159 n309 n175 n115 n137 n119 n64 n151 n79 n157 n135 n303 n308 n76 n117 n153 n46

theorem c4318 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e70 x) → (¬ e155 x) → (¬ e159 x) → (¬ e64 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p191 n70 n155 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46 =>
  let n73 : ¬ e73 x := fun p73 => c674 h p73 p191
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n238 : ¬ e238 x := fun p238 => c2036 h p191 p238
  let n240 : ¬ e240 x := fun p240 => c2037 h p191 p240
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4319 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e165 x) → (¬ e125 x) → (¬ e70 x) → (¬ e304 x) → (¬ e127 x) → (¬ e316 x) → (¬ e307 x) → (¬ e155 x) → (¬ e173 x) → (¬ e315 x) → (¬ e303 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n165 n125 n70 n304 n127 n316 n307 n155 n173 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46 =>
  let n191 : ¬ e191 x := fun p191 => c4318 h p191 n70 n155 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46
  let n167 : ¬ e167 x := fun p167 => c4316 h p167 n70 n155 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46
  let n189 : ¬ e189 x := fun p189 => c4317 h p189 n165 n125 n70 n304 n127 n316 n307 n155 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4320 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e70 x) → (¬ e155 x) → (¬ e159 x) → (¬ e64 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p165 n70 n155 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46 =>
  let n73 : ¬ e73 x := fun p73 => c667 h p73 p165
  let n236 : ¬ e236 x := fun p236 => c1801 h p165 p236
  let n238 : ¬ e238 x := fun p238 => c1802 h p165 p238
  let n240 : ¬ e240 x := fun p240 => c1803 h p165 p240
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4321 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e165 x) → (¬ e70 x) → (¬ e46 x) → (¬ e304 x) → (¬ e127 x) → (¬ e316 x) → (¬ e307 x) → (¬ e155 x) → (¬ e173 x) → (¬ e315 x) → (¬ e303 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n165 n70 n46 n304 n127 n316 n307 n155 n173 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 =>
  let p125 : e125 x := Classical.byContradiction fun n125 => c4319 h n165 n125 n70 n304 n127 n316 n307 n155 n173 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46
  let n73 : ¬ e73 x := fun p73 => c658 h p73 p125
  let n236 : ¬ e236 x := fun p236 => c1262 h p125 p236
  let n238 : ¬ e238 x := fun p238 => c1263 h p125 p238
  let n240 : ¬ e240 x := fun p240 => c1264 h p125 p240
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4322 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e70 x) → (¬ e304 x) → (¬ e127 x) → (¬ e316 x) → (¬ e307 x) → (¬ e155 x) → (¬ e173 x) → (¬ e315 x) → (¬ e303 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n70 n304 n127 n316 n307 n155 n173 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46 =>
  let n165 : ¬ e165 x := fun p165 => c4320 h p165 n70 n155 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46
  c4321 h n165 n70 n46 n304 n127 n316 n307 n155 n173 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153

theorem c4323 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e127 x) → (¬ e316 x) → (¬ e307 x) → (¬ e155 x) → (¬ e173 x) → (¬ e315 x) → (¬ e303 x) → (¬ e111 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n304 n127 n316 n307 n155 n173 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46 =>
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p70 : e70 x := Classical.byContradiction fun n70 => c4322 h n70 n304 n127 n316 n307 n155 n173 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46
  let n165 : ¬ e165 x := fun p165 => c3834 h p70 n157 p165 n115 n151 n307 n175 n173 n135 n308 n117 n153
  let n125 : ¬ e125 x := fun p125 => c3845 h p70 p125 n157 n115 n151 n117 n153
  let n191 : ¬ e191 x := fun p191 => c4266 h p191 p70 n159 n115 n111 n119 n151 n157 n117 n153
  c4264 h n191 n316 n304 n173 n165 n125 n127 p70 n315 n307 n303 n175 n151 n135 n157 n308 n153

theorem c4324 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e121 x) → (¬ e115 x) → (¬ e307 x) → (¬ e155 x) → (¬ e173 x) → (¬ e123 x) → (¬ e111 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p304 n121 n115 n307 n155 n173 n123 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46 =>
  let n276 : ¬ e276 x := fun p276 => c3575 h p304 n307 n308 p276 n135
  let n280 : ¬ e280 x := fun p280 => c4153 h p280 p304 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n278 : ¬ e278 x := fun p278 => c4155 h p278 p304 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let p70 : e70 x := Classical.byContradiction fun n70 => c4278 h n121 n155 p304 n173 n307 n70 n159 n239 n123 n175 n309 n119 n137 n64 n151 n135 n79 n157 n308 n76 n117 n153 n46
  c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153

theorem c4325 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e155 x) → (¬ e159 x) → (¬ e64 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p127 n155 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46 =>
  let n73 : ¬ e73 x := fun p73 => c659 h p73 p127
  let n236 : ¬ e236 x := fun p236 => c1293 h p127 p236
  let n238 : ¬ e238 x := fun p238 => c1294 h p127 p238
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n70 : ¬ e70 x := fun p70 => c3841 h p70 n157 p127 n117 n153
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4326 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e307 x) → (¬ e155 x) → (¬ e173 x) → (¬ e123 x) → (¬ e315 x) → (¬ e303 x) → (¬ e111 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n121 n307 n155 n173 n123 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46 =>
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n127 : ¬ e127 x := fun p127 => c4325 h p127 n155 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n304 : ¬ e304 x := fun p304 => c4324 h p304 n121 n115 n307 n155 n173 n123 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46
  c4323 h n304 n127 n316 n307 n155 n173 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46

theorem c4327 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e155 x) → (¬ e173 x) → (¬ e123 x) → (¬ e315 x) → (¬ e303 x) → (¬ e111 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n307 n155 n173 n123 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46 =>
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p121 : e121 x := Classical.byContradiction fun n121 => c4326 h n121 n307 n155 n173 n123 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46
  let n73 : ¬ e73 x := fun p73 => c656 h p73 p121
  let n236 : ¬ e236 x := fun p236 => c1204 h p121 p236
  let n238 : ¬ e238 x := fun p238 => c1205 h p121 p238
  let n240 : ¬ e240 x := fun p240 => c1206 h p121 p240
  let n70 : ¬ e70 x := fun p70 => c4267 h p121 p70 n159 n115 n111 n119 n151 n157 n117 n153
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4328 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → (¬ e173 x) → (¬ e46 x) → (¬ e123 x) → (¬ e315 x) → (¬ e303 x) → (¬ e111 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n155 n173 n46 n123 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 =>
  let p307 : e307 x := Classical.byContradiction fun n307 => c4327 h n307 n155 n173 n123 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46
  let n73 : ¬ e73 x := fun p73 => c676 h p73 p307
  let n236 : ¬ e236 x := fun p236 => c2126 h p236 p307
  let n238 : ¬ e238 x := fun p238 => c2135 h p238 p307
  let n240 : ¬ e240 x := fun p240 => c2138 h p240 p307
  let n316 : ¬ e316 x := fun p316 => c2237 h p307 p316
  let n318 : ¬ e318 x := fun p318 => c2238 h p307 p318
  let p70 : e70 x := Classical.byContradiction fun n70 => c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46
  let p189 : e189 x := Classical.byContradiction fun n189 => c4110 h p307 n189 n240 n318 n316 n155 n315 n159 n137 n239 n119 n64 n151 n79 n157 n76 n117 n153 n46
  c627 h p70 p189

theorem c4329 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e123 x) → (¬ e46 x) → (¬ e153 x) → (¬ e315 x) → (¬ e303 x) → (¬ e111 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun n173 n123 n46 n153 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 =>
  let p155 : e155 x := Classical.byContradiction fun n155 => c4328 h n155 n173 n46 n123 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153
  let n121 : ¬ e121 x := fun p121 => c1199 h p121 p155
  let n125 : ¬ e125 x := fun p125 => c1253 h p125 p155
  let n127 : ¬ e127 x := fun p127 => c1283 h p127 p155
  let n165 : ¬ e165 x := fun p165 => c1726 h p155 p165
  let n167 : ¬ e167 x := fun p167 => c1727 h p155 p167
  let n177 : ¬ e177 x := fun p177 => c1730 h p155 p177
  let n179 : ¬ e179 x := fun p179 => c1731 h p155 p179
  let n189 : ¬ e189 x := fun p189 => c1735 h p155 p189
  let n191 : ¬ e191 x := fun p191 => c1736 h p155 p191
  let n307 : ¬ e307 x := fun p307 => c1738 h p155 p307
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4330 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e159 x) → (¬ e64 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p173 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46 =>
  let n115 : ¬ e115 x := fun p115 => c1125 h p115 p173
  let n155 : ¬ e155 x := fun p155 => c1728 h p155 p173
  c4112 h p173 n155 n159 n115 n137 n239 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4331 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e155 x) → (¬ e123 x) → (¬ e315 x) → (¬ e303 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n307 n155 n123 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46 =>
  let n173 : ¬ e173 x := fun p173 => c4330 h p173 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46
  let p111 : e111 x := Classical.byContradiction fun n111 => c4329 h n173 n123 n46 n153 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n177 : ¬ e177 x := fun p177 => c1065 h p111 p177
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n125 : ¬ e125 x := fun p125 => c1048 h p111 p125
  let n121 : ¬ e121 x := fun p121 => c1046 h p111 p121
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p70 : e70 x := Classical.byContradiction fun n70 => c4322 h n70 n304 n127 n316 n307 n155 n173 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46
  c4264 h n191 n316 n304 n173 n165 n125 n127 p70 n315 n307 n303 n175 n151 n135 n157 n308 n153

theorem c4332 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → (¬ e123 x) → (¬ e46 x) → (¬ e315 x) → (¬ e303 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n155 n123 n46 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 =>
  let p307 : e307 x := Classical.byContradiction fun n307 => c4331 h n307 n155 n123 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46
  let n73 : ¬ e73 x := fun p73 => c676 h p73 p307
  let n236 : ¬ e236 x := fun p236 => c2126 h p236 p307
  let n238 : ¬ e238 x := fun p238 => c2135 h p238 p307
  let n240 : ¬ e240 x := fun p240 => c2138 h p240 p307
  let n316 : ¬ e316 x := fun p316 => c2237 h p307 p316
  let n318 : ¬ e318 x := fun p318 => c2238 h p307 p318
  let p70 : e70 x := Classical.byContradiction fun n70 => c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46
  let p189 : e189 x := Classical.byContradiction fun n189 => c4110 h p307 n189 n240 n318 n316 n155 n315 n159 n137 n239 n119 n64 n151 n79 n157 n76 n117 n153 n46
  c627 h p70 p189

theorem c4333 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e303 x) → (¬ e46 x) → (¬ e153 x) → (¬ e173 x) → (¬ e117 x) → (¬ e315 x) → (¬ e175 x) → (¬ e159 x) → (¬ e64 x) → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → False :=
  fun n123 n303 n46 n153 n173 n117 n315 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 =>
  let p111 : e111 x := Classical.byContradiction fun n111 => c4329 h n173 n123 n46 n153 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117
  let n121 : ¬ e121 x := fun p121 => c1046 h p111 p121
  let n125 : ¬ e125 x := fun p125 => c1048 h p111 p125
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n177 : ¬ e177 x := fun p177 => c1065 h p111 p177
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let p155 : e155 x := Classical.byContradiction fun n155 => c4332 h n155 n123 n46 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153
  let n189 : ¬ e189 x := fun p189 => c1735 h p155 p189
  let n307 : ¬ e307 x := fun p307 => c1738 h p155 p307
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4334 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e159 x) → (¬ e64 x) → (¬ e119 x) → (¬ e137 x) → (¬ e239 x) → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p123 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46 =>
  let n73 : ¬ e73 x := fun p73 => c657 h p73 p123
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  let n115 : ¬ e115 x := fun p115 => c1112 h p115 p123
  let n155 : ¬ e155 x := fun p155 => c1221 h p123 p155
  let n236 : ¬ e236 x := fun p236 => c1234 h p123 p236
  let n238 : ¬ e238 x := fun p238 => c1235 h p123 p238
  let n240 : ¬ e240 x := fun p240 => c1236 h p123 p240
  let n70 : ¬ e70 x := fun p70 => c4203 h p123 p70 n111 n115 n119 n151 n157 n117 n153
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4338 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → (¬ e309 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p159 n309 n137 n151 n135 n308 =>
  let n121 : ¬ e121 x := fun p121 => c1200 h p121 p159
  let n123 : ¬ e123 x := fun p123 => c1223 h p123 p159
  let n127 : ¬ e127 x := fun p127 => c1285 h p127 p159
  let n173 : ¬ e173 x := fun p173 => c1763 h p159 p173
  let n175 : ¬ e175 x := fun p175 => c1764 h p159 p175
  let n177 : ¬ e177 x := fun p177 => c1765 h p159 p177
  let n179 : ¬ e179 x := fun p179 => c1766 h p159 p179
  let n189 : ¬ e189 x := fun p189 => c1768 h p159 p189
  let n303 : ¬ e303 x := fun p303 => c1770 h p159 p303
  let n307 : ¬ e307 x := fun p307 => c1771 h p159 p307
  let n315 : ¬ e315 x := fun p315 => c1773 h p159 p315
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  c3907 h p159 n189 n151 n175 n127 n316 n304 n315 n135 n303 n308

theorem c4339 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e125 x) → (¬ e165 x) → (¬ e304 x) → (¬ e127 x) → (¬ e111 x) → (¬ e316 x) → (¬ e307 x) → (¬ e155 x) → (¬ e173 x) → (¬ e303 x) → (¬ e175 x) → e64 x → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → e75 x → (¬ e151 x) → (¬ e135 x) → (¬ e157 x) → (¬ e308 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n191 n125 n165 n304 n127 n111 n316 n307 n155 n173 n303 n175 p64 n309 n119 n137 p75 n151 n135 n157 n308 n117 n153 =>
  let n280 : ¬ e280 x := fun p280 => c4128 h p280 n304 n316 n127 n307 n173 n175 p64 n151 n135 n303 n308
  let n315 : ¬ e315 x := fun p315 => c564 h p64 p315
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n276 : ¬ e276 x := fun p276 => c1827 h p167 p276
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let p278 : e278 x := Classical.byContradiction fun n278 => c3847 h p75 p64 n280 n278 n199 n195 n159 n155 n119 n111 n276 n318 n191 n316 n157 n189 n115 n151 n315 n117 n153
  let p193 : e193 x := Classical.byContradiction fun n193 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let n177 : ¬ e177 x := fun p177 => c1909 h p177 p278
  let n145 : ¬ e145 x := fun p145 => c1600 h p145 p193
  c3819 h p75 n145 p64 n157 p167 n189 n151 n191 n309 n316 n307 n177 n175 n173 n137 n315 n135 n308 n153

theorem c4341 {x : ℕ → ℤ} (h : OddEvenBad x) : e227 x → e125 x → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e40 x) → (¬ e119 x) → (¬ e219 x) → (¬ e79 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun p227 p125 n55 n52 n43 n40 n119 n219 n79 n76 n117 =>
  let n220 : ¬ e220 x := fun p220 => c1259 h p125 p220
  let n212 : ¬ e212 x := fun p212 => c1258 h p125 p212
  let n208 : ¬ e208 x := fun p208 => c1257 h p125 p208
  let n103 : ¬ e103 x := fun p103 => c971 h p103 p125
  let n101 : ¬ e101 x := fun p101 => c925 h p101 p125
  let n95 : ¬ e95 x := fun p95 => c855 h p95 p125
  let n93 : ¬ e93 x := fun p93 => c800 h p93 p125
  let n207 : ¬ e207 x := fun p207 => c2090 h p207 p227
  let n211 : ¬ e211 x := fun p211 => c2095 h p211 p227
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c4342 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e280 x) → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e40 x) → (¬ e159 x) → (¬ e119 x) → e75 x → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun p125 n280 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117 =>
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n219 : ¬ e219 x := fun p219 => c688 h p75 p219
  let n93 : ¬ e93 x := fun p93 => c800 h p93 p125
  let n95 : ¬ e95 x := fun p95 => c855 h p95 p125
  let n101 : ¬ e101 x := fun p101 => c925 h p101 p125
  let n103 : ¬ e103 x := fun p103 => c971 h p103 p125
  let n141 : ¬ e141 x := fun p141 => c1249 h p125 p141
  let n143 : ¬ e143 x := fun p143 => c1250 h p125 p143
  let n228 : ¬ e228 x := fun p228 => c1260 h p125 p228
  let n232 : ¬ e232 x := fun p232 => c1261 h p125 p232
  let n240 : ¬ e240 x := fun p240 => c1264 h p125 p240
  let n268 : ¬ e268 x := fun p268 => c1265 h p125 p268
  let n272 : ¬ e272 x := fun p272 => c1266 h p125 p272
  let n227 : ¬ e227 x := fun p227 => c4341 h p227 p125 n55 n52 n43 n40 n119 n219 n79 n76 n117
  let p231 : e231 x := Classical.byContradiction fun n231 => c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227
  let n267 : ¬ e267 x := fun p267 => c2115 h p231 p267
  let n271 : ¬ e271 x := fun p271 => c2116 h p231 p271
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4343 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e127 x) → (¬ e191 x) → (¬ e111 x) → (¬ e316 x) → (¬ e307 x) → (¬ e155 x) → (¬ e173 x) → (¬ e303 x) → (¬ e175 x) → e64 x → (¬ e309 x) → (¬ e119 x) → (¬ e137 x) → e75 x → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n304 n127 n191 n111 n316 n307 n155 n173 n303 n175 p64 n309 n119 n137 p75 n151 n135 n79 n157 n308 n76 n117 n153 =>
  let n315 : ¬ e315 x := fun p315 => c564 h p64 p315
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n43 : ¬ e43 x := fun p43 => c302 h p43 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n280 : ¬ e280 x := fun p280 => c4128 h p280 n304 n316 n127 n307 n173 n175 p64 n151 n135 n303 n308
  let n125 : ¬ e125 x := fun p125 => c4342 h p125 n280 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let p165 : e165 x := Classical.byContradiction fun n165 => c4339 h n191 n125 n165 n304 n127 n111 n316 n307 n155 n173 n303 n175 p64 n309 n119 n137 p75 n151 n135 n157 n308 n117 n153
  let n93 : ¬ e93 x := fun p93 => c806 h p93 p165
  let n95 : ¬ e95 x := fun p95 => c861 h p95 p165
  let n101 : ¬ e101 x := fun p101 => c933 h p101 p165
  let n103 : ¬ e103 x := fun p103 => c981 h p103 p165
  let n141 : ¬ e141 x := fun p141 => c1520 h p141 p165
  let n143 : ¬ e143 x := fun p143 => c1569 h p143 p165
  let n181 : ¬ e181 x := fun p181 => c1796 h p165 p181
  let n199 : ¬ e199 x := fun p199 => c1798 h p165 p199
  let n208 : ¬ e208 x := fun p208 => c1799 h p165 p208
  let n268 : ¬ e268 x := fun p268 => c1804 h p165 p268
  let n272 : ¬ e272 x := fun p272 => c1805 h p165 p272
  let n276 : ¬ e276 x := fun p276 => c1806 h p165 p276
  let n312 : ¬ e312 x := fun p312 => c1809 h p165 p312
  c3827 h p75 p64 n52 n157 n312 n280 n276 n272 n268 n208 n199 n181 n159 n155 n143 n141 n119 n111 n103 n101 n95 n93 n79 n189 n115 n151 n191 n316 n307 n175 n173 n315 n135 n43 n40 n308 n76 n117 n153

theorem c4345 {x : ℕ → ℤ} (h : OddEvenBad x) : e227 x → (¬ e93 x) → (¬ e95 x) → (¬ e220 x) → (¬ e212 x) → (¬ e103 x) → (¬ e101 x) → (¬ e208 x) → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e40 x) → (¬ e119 x) → (¬ e219 x) → (¬ e79 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun p227 n93 n95 n220 n212 n103 n101 n208 n55 n52 n43 n40 n119 n219 n79 n76 n117 =>
  let n207 : ¬ e207 x := fun p207 => c2090 h p207 p227
  let n211 : ¬ e211 x := fun p211 => c2095 h p211 p227
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c4347 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e141 x) → (¬ e212 x) → (¬ e101 x) → (¬ e280 x) → (¬ e272 x) → (¬ e268 x) → (¬ e240 x) → (¬ e232 x) → (¬ e228 x) → (¬ e220 x) → (¬ e208 x) → (¬ e143 x) → (¬ e103 x) → (¬ e95 x) → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e40 x) → (¬ e159 x) → (¬ e119 x) → e75 x → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun n93 n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117 =>
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n219 : ¬ e219 x := fun p219 => c688 h p75 p219
  let n227 : ¬ e227 x := fun p227 => c4345 h p227 n93 n95 n220 n212 n103 n101 n208 n55 n52 n43 n40 n119 n219 n79 n76 n117
  let p231 : e231 x := Classical.byContradiction fun n231 => c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227
  let n267 : ¬ e267 x := fun p267 => c2115 h p231 p267
  let n271 : ¬ e271 x := fun p271 => c2116 h p231 p271
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4348 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e212 x) → (¬ e101 x) → (¬ e280 x) → (¬ e272 x) → (¬ e268 x) → (¬ e240 x) → (¬ e232 x) → (¬ e228 x) → (¬ e220 x) → (¬ e208 x) → (¬ e143 x) → (¬ e103 x) → (¬ e95 x) → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e40 x) → (¬ e159 x) → (¬ e119 x) → e75 x → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117 =>
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let p93 : e93 x := Classical.byContradiction fun n93 => c4347 h n93 n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let n227 : ¬ e227 x := fun p227 => c814 h p93 p227
  let n231 : ¬ e231 x := fun p231 => c2539 h p75 p93 p231
  c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227

theorem c4349 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e111 x) → (¬ e115 x) → (¬ e155 x) → (¬ e277 x) → (¬ e275 x) → (¬ e109 x) → (¬ e55 x) → (¬ e52 x) → (¬ e49 x) → (¬ e43 x) → (¬ e40 x) → (¬ e159 x) → (¬ e119 x) → (¬ e137 x) → e75 x → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p127 n111 n115 n155 n277 n275 n109 n55 n52 n49 n43 n40 n159 n119 n137 p75 n151 n135 n79 n157 n76 n117 n153 n46 =>
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n73 : ¬ e73 x := fun p73 => c659 h p73 p127
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n143 : ¬ e143 x := fun p143 => c1279 h p127 p143
  let n208 : ¬ e208 x := fun p208 => c1287 h p127 p208
  let n220 : ¬ e220 x := fun p220 => c1288 h p127 p220
  let n228 : ¬ e228 x := fun p228 => c1290 h p127 p228
  let n230 : ¬ e230 x := fun p230 => c1291 h p127 p230
  let n232 : ¬ e232 x := fun p232 => c1292 h p127 p232
  let n236 : ¬ e236 x := fun p236 => c1293 h p127 p236
  let n238 : ¬ e238 x := fun p238 => c1294 h p127 p238
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n268 : ¬ e268 x := fun p268 => c1297 h p127 p268
  let n272 : ¬ e272 x := fun p272 => c1299 h p127 p272
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n101 : ¬ e101 x := fun p101 => c922 h p101 p113
  let n212 : ¬ e212 x := fun p212 => c1097 h p113 p212
  let p141 : e141 x := Classical.byContradiction fun n141 => c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n229 : ¬ e229 x := fun p229 => c1532 h p141 p229
  let n233 : ¬ e233 x := fun p233 => c1533 h p141 p233
  let n234 : ¬ e234 x := fun p234 => c1534 h p141 p234
  c3861 h n157 n239 n240 n238 n236 n234 n233 n230 n229 n159 n155 n151 n147 n145 n119 n79 n73 n137 n49 n76 n117 n153 n46

theorem c4354 {x : ℕ → ℤ} (h : OddEvenBad x) : e267 x → (¬ e220 x) → (¬ e212 x) → (¬ e208 x) → (¬ e103 x) → (¬ e101 x) → (¬ e93 x) → (¬ e95 x) → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e40 x) → (¬ e119 x) → (¬ e219 x) → (¬ e79 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun p267 n220 n212 n208 n103 n101 n93 n95 n55 n52 n43 n40 n119 n219 n79 n76 n117 =>
  let n207 : ¬ e207 x := fun p207 => c2091 h p207 p267
  let n211 : ¬ e211 x := fun p211 => c2097 h p211 p267
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c4355 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e181 x) → (¬ e287 x) → (¬ e183 x) → (¬ e199 x) → (¬ e311 x) → (¬ e95 x) → e121 x → (¬ e307 x) → (¬ e173 x) → (¬ e175 x) → (¬ e159 x) → (¬ e119 x) → e75 x → (¬ e135 x) → (¬ e157 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n181 n287 n183 n199 n311 n95 p121 n307 n173 n175 n159 n119 p75 n135 n157 n308 n117 =>
  let n143 : ¬ e143 x := fun p143 => c1196 h p121 p143
  let n141 : ¬ e141 x := fun p141 => c1195 h p121 p141
  let n103 : ¬ e103 x := fun p103 => c969 h p103 p121
  let n101 : ¬ e101 x := fun p101 => c924 h p101 p121
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n299 : ¬ e299 x := fun p299 => c692 h p75 p299
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let p312 : e312 x := Classical.byContradiction fun n312 => c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199
  let n288 : ¬ e288 x := fun p288 => c2190 h p288 p312
  let n291 : ¬ e291 x := fun p291 => c2195 h p291 p312
  let n292 : ¬ e292 x := fun p292 => c2199 h p292 p312
  let n300 : ¬ e300 x := fun p300 => c2662 h p121 p300 p312
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c4359 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e40 x) → (¬ e159 x) → (¬ e119 x) → e75 x → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun p173 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117 =>
  let n95 : ¬ e95 x := fun p95 => c863 h p95 p173
  let n101 : ¬ e101 x := fun p101 => c934 h p101 p173
  let n103 : ¬ e103 x := fun p103 => c982 h p103 p173
  let n141 : ¬ e141 x := fun p141 => c1522 h p141 p173
  let n143 : ¬ e143 x := fun p143 => c1571 h p143 p173
  let n208 : ¬ e208 x := fun p208 => c1848 h p173 p208
  let n212 : ¬ e212 x := fun p212 => c1849 h p173 p212
  let n220 : ¬ e220 x := fun p220 => c1850 h p173 p220
  let n228 : ¬ e228 x := fun p228 => c1851 h p173 p228
  let n232 : ¬ e232 x := fun p232 => c1852 h p173 p232
  let n240 : ¬ e240 x := fun p240 => c1855 h p173 p240
  let n268 : ¬ e268 x := fun p268 => c1859 h p173 p268
  let n272 : ¬ e272 x := fun p272 => c1860 h p173 p272
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c4365 {x : ℕ → ℤ} (h : OddEvenBad x) : e208 x → (¬ e127 x) → (¬ e191 x) → (¬ e304 x) → (¬ e167 x) → (¬ e316 x) → (¬ e173 x) → (¬ e175 x) → (¬ e189 x) → (¬ e315 x) → (¬ e307 x) → (¬ e303 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p208 n127 n191 n304 n167 n316 n173 n175 n189 n315 n307 n303 n151 n135 n308 =>
  let n125 : ¬ e125 x := fun p125 => c1257 h p125 p208
  let n165 : ¬ e165 x := fun p165 => c1799 h p165 p208
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4366 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e95 x) → (¬ e155 x) → (¬ e64 x) → (¬ e119 x) → (¬ e159 x) → (¬ e137 x) → (¬ e115 x) → e41 x → (¬ e151 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p125 n95 n155 n64 n119 n159 n137 n115 p41 n151 n79 n157 n76 n117 n153 n46 n42 =>
  let n39 : ¬ e39 x := fun p39 => c191 h p39 p125
  c3992 h p125 n119 n64 n95 n159 n155 n137 n79 n115 n151 n157 p41 n39 n76 n117 n153 n46 n42

theorem c4367 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e125 x) → (¬ e95 x) → (¬ e191 x) → (¬ e304 x) → (¬ e111 x) → (¬ e316 x) → (¬ e173 x) → e239 x → (¬ e175 x) → (¬ e119 x) → (¬ e159 x) → (¬ e189 x) → (¬ e75 x) → e41 x → (¬ e151 x) → (¬ e135 x) → (¬ e157 x) → (¬ e308 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n127 n125 n95 n191 n304 n111 n316 n173 p239 n175 n119 n159 n189 n75 p41 n151 n135 n157 n308 n117 n153 n63 n42 =>
  let n315 : ¬ e315 x := fun p315 => c270 h p41 p315
  let n309 : ¬ e309 x := fun p309 => c269 h p41 p309
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n167 : ¬ e167 x := fun p167 => c3984 h p167 p239 n111 n75 n119 n159 n115 n151 n157 n135 p41 n117 n153 n63
  let p165 : e165 x := Classical.byContradiction fun n165 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let p39 : e39 x := Classical.byContradiction fun n39 => c3986 h p239 n189 n111 n75 n125 n127 n191 n119 n175 n95 n316 n304 n159 n151 n157 n135 p41 n39 n303 n308 n117 n153 n63 n42
  c196 h p39 p165

theorem c4368 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e111 x) → (¬ e155 x) → (¬ e64 x) → (¬ e119 x) → (¬ e159 x) → (¬ e137 x) → e41 x → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p127 n111 n155 n64 n119 n159 n137 p41 n151 n135 n79 n157 n76 n117 n153 n46 n63 n42 =>
  let p39 : e39 x := Classical.byContradiction fun n39 => c3993 h p127 n119 n64 n159 n155 n137 n79 n151 n157 n135 p41 n39 n76 n117 n153 n46 n42
  c4236 h p127 p39 n111 n63

theorem c4369 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e191 x) → (¬ e304 x) → (¬ e111 x) → (¬ e316 x) → (¬ e155 x) → (¬ e173 x) → e239 x → (¬ e64 x) → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e75 x) → e41 x → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n95 n191 n304 n111 n316 n155 n173 p239 n64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n309 : ¬ e309 x := fun p309 => c269 h p41 p309
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n127 : ¬ e127 x := fun p127 => c4368 h p127 n111 n155 n64 n119 n159 n137 p41 n151 n135 n79 n157 n76 n117 n153 n46 n63 n42
  let n189 : ¬ e189 x := fun p189 => c3989 h p189 n137 n151 n157 p41 n76 n117 n153 n46
  let n315 : ¬ e315 x := fun p315 => c270 h p41 p315
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n125 : ¬ e125 x := fun p125 => c4366 h p125 n95 n155 n64 n119 n159 n137 n115 p41 n151 n79 n157 n76 n117 n153 n46 n42
  c4367 h n127 n125 n95 n191 n304 n111 n316 n173 p239 n175 n119 n159 n189 n75 p41 n151 n135 n157 n308 n117 n153 n63 n42

theorem c4370 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e304 x) → (¬ e111 x) → (¬ e316 x) → (¬ e155 x) → (¬ e173 x) → e239 x → (¬ e64 x) → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e75 x) → e41 x → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n191 n304 n111 n316 n155 n173 p239 n64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n309 : ¬ e309 x := fun p309 => c269 h p41 p309
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n127 : ¬ e127 x := fun p127 => c4368 h p127 n111 n155 n64 n119 n159 n137 p41 n151 n135 n79 n157 n76 n117 n153 n46 n63 n42
  let n315 : ¬ e315 x := fun p315 => c270 h p41 p315
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n167 : ¬ e167 x := fun p167 => c3984 h p167 p239 n111 n75 n119 n159 n115 n151 n157 n135 p41 n117 n153 n63
  let n189 : ¬ e189 x := fun p189 => c3989 h p189 n137 n151 n157 p41 n76 n117 n153 n46
  let p95 : e95 x := Classical.byContradiction fun n95 => c4369 h n95 n191 n304 n111 n316 n155 n173 p239 n64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4371 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e155 x) → e239 x → (¬ e159 x) → (¬ e75 x) → (¬ e150 x) → (¬ e66 x) → (¬ e151 x) → (¬ e157 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun p191 n155 p239 n159 n75 n150 n66 n151 n157 n153 n63 =>
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n72 : ¬ e72 x := fun p72 => c654 h p72 p191
  let n152 : ¬ e152 x := fun p152 => c1692 h p152 p191
  let n156 : ¬ e156 x := fun p156 => c1747 h p156 p191
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  c4193 h p239 n75 n157 n160 n159 n156 n155 n152 n151 n150 n78 n72 n66 n153 n63

theorem c4372 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → e304 x → (¬ e173 x) → (¬ e123 x) → e239 x → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e309 x) → (¬ e307 x) → (¬ e94 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun n95 p304 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n117 n42 =>
  let n39 : ¬ e39 x := fun p39 => c4235 h p304 n123 p39 n307 n175 n309 n137 n135 n308
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n179 : ¬ e179 x := fun p179 => c4018 h p179 p304 p239 n119 n95 n94 n39 n117 n42
  let n177 : ¬ e177 x := fun p177 => c4019 h p177 p239 n119 n95 n94 n39 n117 n42
  let p121 : e121 x := Classical.byContradiction fun n121 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n96 : ¬ e96 x := fun p96 => c882 h p96 p121
  let n120 : ¬ e120 x := fun p120 => c1168 h p120 p121
  c3055 h p239 n117 n120 n119 n103 n101 n96 n95 n78 n42 n39 n93 n102 n104 n94

theorem c4373 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e191 x) → (¬ e173 x) → (¬ e123 x) → e239 x → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e309 x) → (¬ e307 x) → (¬ e94 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p304 n191 n173 n123 p239 n175 n119 n137 n309 n307 n94 n151 n135 n308 n117 n42 =>
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let p95 : e95 x := Classical.byContradiction fun n95 => c4372 h n95 p304 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n117 n42
  let n179 : ¬ e179 x := fun p179 => c2627 h p95 p179 p304
  c3675 h p95 n161 n179 n191 n163 n302 n151

theorem c4374 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e316 x) → (¬ e155 x) → (¬ e173 x) → e239 x → (¬ e64 x) → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e75 x) → e41 x → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n316 n155 n173 p239 n64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n309 : ¬ e309 x := fun p309 => c269 h p41 p309
  let n123 : ¬ e123 x := fun p123 => c4030 h p239 p123 n157 p41 n153 n63
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n150 : ¬ e150 x := fun p150 => c261 h p41 p150
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n191 : ¬ e191 x := fun p191 => c4371 h p191 n155 p239 n159 n75 n150 n66 n151 n157 n153 n63
  let n304 : ¬ e304 x := fun p304 => c4373 h p304 n191 n173 n123 p239 n175 n119 n137 n309 n307 n94 n151 n135 n308 n117 n42
  let n189 : ¬ e189 x := fun p189 => c3989 h p189 n137 n151 n157 p41 n76 n117 n153 n46
  let n315 : ¬ e315 x := fun p315 => c270 h p41 p315
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let p111 : e111 x := Classical.byContradiction fun n111 => c4370 h n191 n304 n111 n316 n155 n173 p239 n64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  let n125 : ¬ e125 x := fun p125 => c1048 h p111 p125
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4375 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e173 x) → (¬ e123 x) → e239 x → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e309 x) → (¬ e307 x) → (¬ e94 x) → (¬ e135 x) → (¬ e308 x) → (¬ e42 x) → False :=
  fun p316 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n42 =>
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n179 : ¬ e179 x := fun p179 => c1931 h p179 p316
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let p121 : e121 x := Classical.byContradiction fun n121 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n95 : ¬ e95 x := fun p95 => c3674 h p316 p95 n302 n179
  let n39 : ¬ e39 x := fun p39 => c190 h p39 p121
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n96 : ¬ e96 x := fun p96 => c882 h p96 p121
  let n120 : ¬ e120 x := fun p120 => c1168 h p120 p121
  c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94

theorem c4376 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → e239 x → (¬ e64 x) → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e75 x) → e41 x → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n173 p239 n64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n123 : ¬ e123 x := fun p123 => c4030 h p239 p123 n157 p41 n153 n63
  let n189 : ¬ e189 x := fun p189 => c3989 h p189 n137 n151 n157 p41 n76 n117 n153 n46
  let n315 : ¬ e315 x := fun p315 => c270 h p41 p315
  let n309 : ¬ e309 x := fun p309 => c269 h p41 p309
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n316 : ¬ e316 x := fun p316 => c4375 h p316 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n42
  let p155 : e155 x := Classical.byContradiction fun n155 => c4374 h n316 n155 n173 p239 n64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  let n121 : ¬ e121 x := fun p121 => c1199 h p121 p155
  let n125 : ¬ e125 x := fun p125 => c1253 h p125 p155
  let n127 : ¬ e127 x := fun p127 => c1283 h p127 p155
  let n165 : ¬ e165 x := fun p165 => c1726 h p155 p165
  let n167 : ¬ e167 x := fun p167 => c1727 h p155 p167
  let n177 : ¬ e177 x := fun p177 => c1730 h p155 p177
  let n179 : ¬ e179 x := fun p179 => c1731 h p155 p179
  let n191 : ¬ e191 x := fun p191 => c1736 h p155 p191
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4378 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e191 x) → (¬ e304 x) → (¬ e316 x) → (¬ e155 x) → (¬ e173 x) → (¬ e158 x) → e64 x → (¬ e175 x) → (¬ e159 x) → (¬ e189 x) → (¬ e75 x) → (¬ e315 x) → (¬ e307 x) → (¬ e303 x) → (¬ e134 x) → (¬ e151 x) → (¬ e135 x) → (¬ e157 x) → (¬ e308 x) → (¬ e153 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n127 n191 n304 n316 n155 n173 n158 p64 n175 n159 n189 n75 n315 n307 n303 n134 n151 n135 n157 n308 n153 n63 n42 =>
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let p154 : e154 x := Classical.byContradiction fun n154 => c4127 h n154 n304 n316 n127 n307 n173 n175 n158 n75 n155 n159 p64 n151 n157 n135 n303 n308 n153 n63
  let n141 : ¬ e141 x := fun p141 => c1515 h p141 p154
  let n142 : ¬ e142 x := fun p142 => c1555 h p142 p154
  let n143 : ¬ e143 x := fun p143 => c1565 h p143 p154
  let n144 : ¬ e144 x := fun p144 => c1586 h p144 p154
  let n167 : ¬ e167 x := fun p167 => c4209 h p167 p154 n159 n158 n54 n39 n78 n75 n135 n157 n134 n42
  let n165 : ¬ e165 x := fun p165 => c4210 h p165 p154 n159 n158 n54 n39 n78 n75 n135 n157 n134 n42
  let p125 : e125 x := Classical.byContradiction fun n125 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n136 : ¬ e136 x := fun p136 => c1247 h p125 p136
  let n160 : ¬ e160 x := fun p160 => c1256 h p125 p160
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4379 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e155 x) → (¬ e158 x) → e64 x → (¬ e119 x) → (¬ e159 x) → (¬ e75 x) → (¬ e115 x) → (¬ e151 x) → (¬ e157 x) → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun p127 n155 n158 p64 n119 n159 n75 n115 n151 n157 n117 n153 n63 =>
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  c4138 h p127 n111 n115 n158 n75 n155 n159 p64 n119 n151 n157 n117 n153 n63

theorem c4380 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e316 x) → (¬ e155 x) → (¬ e173 x) → e64 x → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e75 x) → e41 x → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n304 n316 n155 n173 p64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n315 : ¬ e315 x := fun p315 => c270 h p41 p315
  let n309 : ¬ e309 x := fun p309 => c269 h p41 p309
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n158 : ¬ e158 x := fun p158 => c3966 h p158 n75 p64 n79 p41 n76 n46
  let n127 : ¬ e127 x := fun p127 => c4379 h p127 n155 n158 p64 n119 n159 n75 n115 n151 n157 n117 n153 n63
  let n189 : ¬ e189 x := fun p189 => c3989 h p189 n137 n151 n157 p41 n76 n117 n153 n46
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n280 : ¬ e280 x := fun p280 => c4128 h p280 n304 n316 n127 n307 n173 n175 p64 n151 n135 n303 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c4378 h n127 n191 n304 n316 n155 n173 n158 p64 n175 n159 n189 n75 n315 n307 n303 n134 n151 n135 n157 n308 n153 n63 n42
  let n111 : ¬ e111 x := fun p111 => c1067 h p111 p191
  let n152 : ¬ e152 x := fun p152 => c1692 h p152 p191
  let n156 : ¬ e156 x := fun p156 => c1747 h p156 p191
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  c4045 h p64 n75 n157 n280 n278 n276 n160 n159 n156 n155 n152 n151 n119 n115 n111 n79 p41 n76 n117 n153 n46 n63

theorem c4381 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e123 x) → (¬ e111 x) → e304 x → (¬ e155 x) → (¬ e173 x) → e64 x → (¬ e43 x) → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e75 x) → e41 x → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e157 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n121 n123 n111 p304 n155 n173 p64 n43 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42 =>
  let n307 : ¬ e307 x := fun p307 => c268 h p41 p307
  let n276 : ¬ e276 x := fun p276 => c3575 h p304 n307 n308 p276 n135
  let n315 : ¬ e315 x := fun p315 => c270 h p41 p315
  let n309 : ¬ e309 x := fun p309 => c269 h p41 p309
  let n303 : ¬ e303 x := fun p303 => c267 h p41 p303
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n158 : ¬ e158 x := fun p158 => c3966 h p158 n75 p64 n79 p41 n76 n46
  let n127 : ¬ e127 x := fun p127 => c4379 h p127 n155 n158 p64 n119 n159 n75 n115 n151 n157 n117 n153 n63
  let n280 : ¬ e280 x := fun p280 => c4153 h p280 p304 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n278 : ¬ e278 x := fun p278 => c4155 h p278 p304 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n240 : ¬ e240 x := fun p240 => c4252 h p240 p304 n123 n173 n121 n307 n175 n309 n137 n135 n308
  let n154 : ¬ e154 x := fun p154 => c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153
  c4208 h n154 n240 n175 n173 n127 n155 n159 n123 n137 p64 n75 n151 n135 n79 n157 p41 n43 n303 n121 n308 n76 n153 n46 n63 n42

theorem c4382 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e111 x) → (¬ e30 x) → (¬ e109 x) → (¬ e39 x) → e41 x → (¬ e27 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p121 n111 n30 n109 n39 p41 n27 n63 n42 =>
  let n110 : ¬ e110 x := fun p110 => c259 h p41 p110
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n86 : ¬ e86 x := fun p86 => c257 h p41 p86
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n85 : ¬ e85 x := fun p85 => c771 h p85 p121
  let n87 : ¬ e87 x := fun p87 => c777 h p87 p121
  let n88 : ¬ e88 x := fun p88 => c779 h p88 p121
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n96 : ¬ e96 x := fun p96 => c882 h p96 p121
  let n112 : ¬ e112 x := fun p112 => c1076 h p112 p121
  let p95 : e95 x := Classical.byContradiction fun n95 => c15 h n27 n85 n86 n30 n87 n88 n39 n93 n94 n42 n95 n96 n63 n109 n110 n66 n111 n112
  c853 h p95 p121

theorem c4392 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e277 x) → (¬ e275 x) → (¬ e109 x) → (¬ e119 x) → (¬ e159 x) → (¬ e279 x) → (¬ e115 x) → (¬ e151 x) → (¬ e157 x) → (¬ e117 x) → (¬ e153 x) → e16 x → False :=
  fun p123 n277 n275 n109 n119 n159 n279 n115 n151 n157 n117 n153 p16 =>
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  let n155 : ¬ e155 x := fun p155 => c1221 h p123 p155
  let n276 : ¬ e276 x := fun p276 => c1241 h p123 p276
  let n278 : ¬ e278 x := fun p278 => c1242 h p123 p278
  let n280 : ¬ e280 x := fun p280 => c1243 h p123 p280
  let n113 : ¬ e113 x := fun p113 => c2359 h p16 p113 p123
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c4398 {x : ℕ → ℤ} (h : OddEvenBad x) : e79 x → (¬ e308 x) → False :=
  fun p79 n308 =>
  let n121 : ¬ e121 x := fun p121 => c723 h p79 p121
  let n303 : ¬ e303 x := fun p303 => c741 h p79 p303
  let n307 : ¬ e307 x := fun p307 => c742 h p79 p307
  let n309 : ¬ e309 x := fun p309 => c743 h p79 p309
  let n315 : ¬ e315 x := fun p315 => c744 h p79 p315
  c4221 h p79 n315 n309 n307 n303 n121 n308

theorem c4400 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e125 x) → (¬ e191 x) → (¬ e127 x) → (¬ e315 x) → (¬ e121 x) → (¬ e123 x) → (¬ e316 x) → (¬ e304 x) → (¬ e111 x) → (¬ e43 x) → (¬ e309 x) → (¬ e303 x) → (¬ e175 x) → (¬ e109 x) → (¬ e119 x) → (¬ e137 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p39 n125 n191 n127 n315 n121 n123 n316 n304 n111 n43 n309 n303 n175 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n173 : ¬ e173 x := fun p173 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let n40 : ¬ e40 x := fun p40 => c173 h p39 p40
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n189 : ¬ e189 x := fun p189 => c199 h p39 p189
  let p44 : e44 x := Classical.byContradiction fun n44 => c4173 h n44 n189 n127 n315 n40 n173 n175 n307 n309 n137 n123 n111 n79 n109 n119 n151 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n135 n41 n43 n303 n121 n308 n76 n117 n63 n42
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c349 h p44 p167

theorem c4401 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e111 x) → (¬ e43 x) → (¬ e109 x) → (¬ e119 x) → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p167 n111 n43 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42 =>
  let n44 : ¬ e44 x := fun p44 => c349 h p44 p167
  let n66 : ¬ e66 x := fun p66 => c576 h p66 p167
  c4171 h p167 n66 n44 n111 n79 n109 n119 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42

theorem c4402 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e39 x) → (¬ e43 x) → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p165 n39 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42 =>
  let n40 : ¬ e40 x := fun p40 => c233 h p40 p165
  let n44 : ¬ e44 x := fun p44 => c348 h p44 p165
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4403 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → (¬ e43 x) → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p189 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42 =>
  let n40 : ¬ e40 x := fun p40 => c236 h p40 p189
  c4176 h p189 n40 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42

theorem c4404 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e125 x) → (¬ e121 x) → (¬ e191 x) → (¬ e127 x) → (¬ e123 x) → (¬ e315 x) → (¬ e316 x) → (¬ e304 x) → (¬ e111 x) → (¬ e43 x) → (¬ e309 x) → (¬ e303 x) → (¬ e175 x) → (¬ e109 x) → (¬ e119 x) → (¬ e137 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n125 n121 n191 n127 n123 n315 n316 n304 n111 n43 n309 n303 n175 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n167 : ¬ e167 x := fun p167 => c4401 h p167 n111 n43 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42
  let n189 : ¬ e189 x := fun p189 => c4403 h p189 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n173 : ¬ e173 x := fun p173 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let n39 : ¬ e39 x := fun p39 => c4400 h p39 n125 n191 n127 n315 n121 n123 n316 n304 n111 n43 n309 n303 n175 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42
  let p165 : e165 x := Classical.byContradiction fun n165 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c4402 h p165 n39 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42

theorem c4405 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e43 x) → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p125 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42 =>
  let n39 : ¬ e39 x := fun p39 => c191 h p39 p125
  let n40 : ¬ e40 x := fun p40 => c228 h p40 p125
  let n44 : ¬ e44 x := fun p44 => c342 h p44 p125
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4406 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e127 x) → (¬ e123 x) → (¬ e315 x) → (¬ e316 x) → (¬ e304 x) → (¬ e111 x) → (¬ e43 x) → (¬ e309 x) → (¬ e303 x) → (¬ e175 x) → (¬ e109 x) → (¬ e119 x) → (¬ e137 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n191 n127 n123 n315 n316 n304 n111 n43 n309 n303 n175 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n167 : ¬ e167 x := fun p167 => c4401 h p167 n111 n43 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42
  let n125 : ¬ e125 x := fun p125 => c4405 h p125 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n189 : ¬ e189 x := fun p189 => c4403 h p189 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n173 : ¬ e173 x := fun p173 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let p121 : e121 x := Classical.byContradiction fun n121 => c4404 h n125 n121 n191 n127 n123 n315 n316 n304 n111 n43 n309 n303 n175 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42
  let p165 : e165 x := Classical.byContradiction fun n165 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n39 : ¬ e39 x := fun p39 => c190 h p39 p121
  c4402 h p165 n39 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42

theorem c4407 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e123 x) → (¬ e315 x) → (¬ e316 x) → (¬ e304 x) → (¬ e111 x) → (¬ e43 x) → (¬ e309 x) → (¬ e303 x) → (¬ e175 x) → (¬ e64 x) → (¬ e109 x) → (¬ e119 x) → (¬ e137 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n127 n123 n315 n316 n304 n111 n43 n309 n303 n175 n64 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c4406 h n191 n127 n123 n315 n316 n304 n111 n43 n309 n303 n175 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n68 : ¬ e68 x := fun p68 => c608 h p68 p191
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let p44 : e44 x := Classical.byContradiction fun n44 => c4172 h p191 n66 n44 n111 n79 n109 n119 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42
  let n28 : ¬ e28 x := fun p28 => c121 h p28 p44
  let p40 : e40 x := Classical.byContradiction fun n40 => c4174 h p191 n236 p44 n127 n40 n64 n151 n135 n43 n28
  let n65 : ¬ e65 x := fun p65 => c217 h p40 p65
  let n110 : ¬ e110 x := fun p110 => c226 h p40 p110
  let p71 : e71 x := Classical.byContradiction fun n71 => c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79
  c4053 h p71 n110 n109 n113 n69 n75 n120 n119 n116 n115 n112 n111 n78 n72 n66 n117 n63

theorem c4408 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e111 x) → (¬ e43 x) → (¬ e109 x) → (¬ e119 x) → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p127 n111 n43 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42 =>
  let n44 : ¬ e44 x := fun p44 => c343 h p44 p127
  let n66 : ¬ e66 x := fun p66 => c568 h p66 p127
  let n112 : ¬ e112 x := fun p112 => c1077 h p112 p127
  let n39 : ¬ e39 x := fun p39 => c4236 h p127 p39 n111 n63
  let p40 : e40 x := Classical.byContradiction fun n40 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p68 : e68 x := Classical.byContradiction fun n68 => c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63
  c220 h p40 p68

theorem c4409 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e43 x) → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p165 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42 =>
  let n39 : ¬ e39 x := fun p39 => c196 h p39 p165
  c4402 h p165 n39 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42

theorem c4410 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e315 x) → (¬ e316 x) → (¬ e304 x) → (¬ e111 x) → (¬ e43 x) → (¬ e309 x) → (¬ e303 x) → (¬ e175 x) → (¬ e64 x) → (¬ e109 x) → (¬ e119 x) → (¬ e137 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n315 n316 n304 n111 n43 n309 n303 n175 n64 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n127 : ¬ e127 x := fun p127 => c4408 h p127 n111 n43 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42
  let n167 : ¬ e167 x := fun p167 => c4401 h p167 n111 n43 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42
  let n165 : ¬ e165 x := fun p165 => c4409 h p165 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n125 : ¬ e125 x := fun p125 => c4405 h p125 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n189 : ¬ e189 x := fun p189 => c4403 h p189 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n173 : ¬ e173 x := fun p173 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let p123 : e123 x := Classical.byContradiction fun n123 => c4407 h n127 n123 n315 n316 n304 n111 n43 n309 n303 n175 n64 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n44 : ¬ e44 x := fun p44 => c341 h p44 p123
  let n66 : ¬ e66 x := fun p66 => c567 h p66 p123
  c4172 h p191 n66 n44 n111 n79 n109 n119 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42

theorem c4411 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e43 x) → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p315 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42 =>
  let n39 : ¬ e39 x := fun p39 => c210 h p39 p315
  let n40 : ¬ e40 x := fun p40 => c246 h p40 p315
  let n44 : ¬ e44 x := fun p44 => c360 h p44 p315
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4412 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e43 x) → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p121 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42 =>
  let n39 : ¬ e39 x := fun p39 => c190 h p39 p121
  let n40 : ¬ e40 x := fun p40 => c227 h p40 p121
  let n44 : ¬ e44 x := fun p44 => c340 h p44 p121
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4413 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e216 x) → (¬ e208 x) → (¬ e204 x) → (¬ e87 x) → (¬ e44 x) → (¬ e31 x) → (¬ e95 x) → (¬ e111 x) → (¬ e43 x) → (¬ e64 x) → (¬ e109 x) → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p39 n216 n208 n204 n87 n44 n31 n95 n111 n43 n64 n109 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42 =>
  let n28 : ¬ e28 x := fun p28 => c118 h p28 p39
  let n40 : ¬ e40 x := fun p40 => c173 h p39 p40
  c4186 h n40 n216 n208 n204 n95 n87 n44 n31 n111 n64 n79 n109 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n28 n76 n42

theorem c4414 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e309 x) → (¬ e175 x) → (¬ e64 x) → (¬ e109 x) → (¬ e137 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e308 x) → (¬ e76 x) → (¬ e46 x) → (¬ e42 x) → False :=
  fun p316 n111 n307 n43 n309 n175 n64 n109 n137 n41 n151 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n46 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n121 : ¬ e121 x := fun p121 => c4412 h p121 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n173 : ¬ e173 x := fun p173 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let n179 : ¬ e179 x := fun p179 => c1931 h p179 p316
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let n95 : ¬ e95 x := fun p95 => c3674 h p316 p95 n302 n179
  let p123 : e123 x := Classical.byContradiction fun n123 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n31 : ¬ e31 x := fun p31 => c151 h p31 p123
  let n37 : ¬ e37 x := fun p37 => c171 h p37 p123
  let n44 : ¬ e44 x := fun p44 => c341 h p44 p123
  let n49 : ¬ e49 x := fun p49 => c390 h p49 p123
  let n87 : ¬ e87 x := fun p87 => c778 h p87 p123
  let n131 : ¬ e131 x := fun p131 => c1213 h p123 p131
  let n204 : ¬ e204 x := fun p204 => c1225 h p123 p204
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  let n216 : ¬ e216 x := fun p216 => c1228 h p123 p216
  let n226 : ¬ e226 x := fun p226 => c1230 h p123 p226
  let n230 : ¬ e230 x := fun p230 => c1232 h p123 p230
  let n236 : ¬ e236 x := fun p236 => c1234 h p123 p236
  let n39 : ¬ e39 x := fun p39 => c4413 h p39 n216 n208 n204 n87 n44 n31 n95 n111 n43 n64 n109 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let p40 : e40 x := Classical.byContradiction fun n40 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n34 : ¬ e34 x := fun p34 => c160 h p34 p40
  let n129 : ¬ e129 x := fun p129 => c229 h p40 p129
  let n225 : ¬ e225 x := fun p225 => c237 h p40 p225
  let n229 : ¬ e229 x := fun p229 => c238 h p40 p229
  let n235 : ¬ e235 x := fun p235 => c239 h p40 p235
  c3628 h n34 n226 n235 n64 n225 n229 n129 n137 n131 n46 n230 n37 n49 n151 n236

theorem c4415 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → e304 x → (¬ e307 x) → (¬ e43 x) → (¬ e309 x) → (¬ e175 x) → (¬ e137 x) → (¬ e41 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e308 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun n123 p304 n307 n43 n309 n175 n137 n41 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n42 =>
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n121 : ¬ e121 x := fun p121 => c4412 h p121 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n173 : ¬ e173 x := fun p173 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let n39 : ¬ e39 x := fun p39 => c4235 h p304 n123 p39 n307 n175 n309 n137 n135 n308
  let n179 : ¬ e179 x := fun p179 => c4086 h p179 n80 n77 n56 n55 n54 n53 n52 p304 n39 n78 n75 n43 n79 n41 n76 n42
  let p177 : e177 x := Classical.byContradiction fun n177 => c3635 h n121 n179 n163 n135 n301 n302 n310 n137 n173 n175 n177 n309 n123 n307 n308 n161
  let n40 : ¬ e40 x := fun p40 => c235 h p40 p177
  let n44 : ¬ e44 x := fun p44 => c352 h p44 p177
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4416 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e43 x) → (¬ e309 x) → (¬ e303 x) → (¬ e175 x) → (¬ e64 x) → (¬ e109 x) → (¬ e119 x) → (¬ e137 x) → (¬ e41 x) → (¬ e151 x) → (¬ e135 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e46 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n111 n43 n309 n303 n175 n64 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n46 n63 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n315 : ¬ e315 x := fun p315 => c4411 h p315 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n316 : ¬ e316 x := fun p316 => c4414 h p316 n111 n307 n43 n309 n175 n64 n109 n137 n41 n151 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n46 n42
  let p304 : e304 x := Classical.byContradiction fun n304 => c4410 h n315 n316 n304 n111 n43 n309 n303 n175 n64 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42
  let p123 : e123 x := Classical.byContradiction fun n123 => c4415 h n123 p304 n307 n43 n309 n175 n137 n41 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n42
  let n31 : ¬ e31 x := fun p31 => c151 h p31 p123
  let n37 : ¬ e37 x := fun p37 => c171 h p37 p123
  let n44 : ¬ e44 x := fun p44 => c341 h p44 p123
  let n49 : ¬ e49 x := fun p49 => c390 h p49 p123
  let n87 : ¬ e87 x := fun p87 => c778 h p87 p123
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n131 : ¬ e131 x := fun p131 => c1213 h p123 p131
  let n204 : ¬ e204 x := fun p204 => c1225 h p123 p204
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  let n216 : ¬ e216 x := fun p216 => c1228 h p123 p216
  let n226 : ¬ e226 x := fun p226 => c1230 h p123 p226
  let n230 : ¬ e230 x := fun p230 => c1232 h p123 p230
  let n236 : ¬ e236 x := fun p236 => c1234 h p123 p236
  let n39 : ¬ e39 x := fun p39 => c4413 h p39 n216 n208 n204 n87 n44 n31 n95 n111 n43 n64 n109 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let p40 : e40 x := Classical.byContradiction fun n40 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n34 : ¬ e34 x := fun p34 => c160 h p34 p40
  let n129 : ¬ e129 x := fun p129 => c229 h p40 p129
  let n225 : ¬ e225 x := fun p225 => c237 h p40 p225
  let n229 : ¬ e229 x := fun p229 => c238 h p40 p229
  let n235 : ¬ e235 x := fun p235 => c239 h p40 p235
  c3628 h n34 n226 n235 n64 n225 n229 n129 n137 n131 n46 n230 n37 n49 n151 n236

theorem c4420 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e119 x) → (¬ e53 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e32 x) → (¬ e27 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p303 n119 n53 n120 n104 n103 n101 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n32 n27 n117 n42 =>
  let n28 : ¬ e28 x := fun p28 => c126 h p28 p303
  let n29 : ¬ e29 x := fun p29 => c131 h p29 p303
  let n30 : ¬ e30 x := fun p30 => c141 h p30 p303
  let n31 : ¬ e31 x := fun p31 => c152 h p31 p303
  let n39 : ¬ e39 x := fun p39 => c207 h p39 p303
  let n93 : ¬ e93 x := fun p93 => c820 h p93 p303
  let n94 : ¬ e94 x := fun p94 => c840 h p94 p303
  let n95 : ¬ e95 x := fun p95 => c877 h p95 p303
  let n96 : ¬ e96 x := fun p96 => c901 h p96 p303
  let n102 : ¬ e102 x := fun p102 => c963 h p102 p303
  let p71 : e71 x := Classical.byContradiction fun n71 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c638 h p71 p118

theorem c4424 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e173 x) → (¬ e304 x) → (¬ e316 x) → (¬ e191 x) → (¬ e189 x) → (¬ e127 x) → (¬ e167 x) → (¬ e175 x) → (¬ e315 x) → (¬ e307 x) → (¬ e303 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p39 n173 n304 n316 n191 n189 n127 n167 n175 n315 n307 n303 n151 n135 n308 =>
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4425 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e304 x) → (¬ e316 x) → (¬ e191 x) → (¬ e189 x) → (¬ e127 x) → (¬ e95 x) → (¬ e93 x) → (¬ e167 x) → (¬ e175 x) → (¬ e119 x) → (¬ e118 x) → (¬ e102 x) → (¬ e315 x) → (¬ e307 x) → (¬ e303 x) → (¬ e94 x) → (¬ e151 x) → (¬ e135 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e75 x) → (¬ e54 x) → (¬ e308 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun n173 n304 n316 n191 n189 n127 n95 n93 n167 n175 n119 n118 n102 n315 n307 n303 n94 n151 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42 =>
  let n39 : ¬ e39 x := fun p39 => c4424 h p39 n173 n304 n316 n191 n189 n127 n167 n175 n315 n307 n303 n151 n135 n308
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n125 : ¬ e125 x := fun p125 => c884 h p96 p125
  let n165 : ¬ e165 x := fun p165 => c890 h p96 p165
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4426 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → e112 x → (¬ e119 x) → (¬ e118 x) → (¬ e102 x) → (¬ e94 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e75 x) → (¬ e54 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p173 p112 n119 n118 n102 n94 n120 n104 n103 n101 n78 n75 n54 n117 n42 =>
  let n95 : ¬ e95 x := fun p95 => c852 h p95 p112
  let n93 : ¬ e93 x := fun p93 => c797 h p93 p112
  let n39 : ¬ e39 x := fun p39 => c197 h p39 p173
  let n96 : ¬ e96 x := fun p96 => c892 h p96 p173
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c4427 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e173 x) → (¬ e123 x) → (¬ e121 x) → (¬ e95 x) → (¬ e93 x) → (¬ e175 x) → (¬ e119 x) → (¬ e137 x) → (¬ e118 x) → (¬ e102 x) → (¬ e309 x) → (¬ e307 x) → (¬ e94 x) → (¬ e135 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e75 x) → (¬ e54 x) → (¬ e308 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p304 n173 n123 n121 n95 n93 n175 n119 n137 n118 n102 n309 n307 n94 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42 =>
  let n39 : ¬ e39 x := fun p39 => c4235 h p304 n123 p39 n307 n175 n309 n137 n135 n308
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n177 : ¬ e177 x := fun p177 => c894 h p96 p177
  let n179 : ¬ e179 x := fun p179 => c2633 h p96 p179 p304
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4428 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e175 x) → (¬ e109 x) → (¬ e119 x) → (¬ e137 x) → e71 x → (¬ e64 x) → (¬ e102 x) → (¬ e315 x) → (¬ e309 x) → (¬ e307 x) → (¬ e303 x) → (¬ e215 x) → (¬ e110 x) → (¬ e94 x) → (¬ e66 x) → (¬ e151 x) → (¬ e135 x) → (¬ e220 x) → (¬ e218 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e75 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e54 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n111 n175 n109 n119 n137 p71 n64 n102 n315 n309 n307 n303 n215 n110 n94 n66 n151 n135 n220 n218 n120 n116 n115 n113 n104 n103 n101 n78 n75 n73 n72 n70 n69 n54 n308 n76 n117 n63 n42 =>
  let n219 : ¬ e219 x := fun p219 => c640 h p71 p219
  let n217 : ¬ e217 x := fun p217 => c639 h p71 p217
  let n118 : ¬ e118 x := fun p118 => c638 h p71 p118
  let n114 : ¬ e114 x := fun p114 => c637 h p71 p114
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p112 : e112 x := Classical.byContradiction fun n112 => c4053 h p71 n110 n109 n113 n69 n75 n120 n119 n116 n115 n112 n111 n78 n72 n66 n117 n63
  let n167 : ¬ e167 x := fun p167 => c4067 h p167 n110 n118 n114 n113 n69 n72 n120 n109 n78 n111 n115 n75 n119 n117 n63
  let p216 : e216 x := Classical.byContradiction fun n216 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let n93 : ¬ e93 x := fun p93 => c797 h p93 p112
  let n95 : ¬ e95 x := fun p95 => c852 h p95 p112
  let n121 : ¬ e121 x := fun p121 => c1076 h p112 p121
  let n127 : ¬ e127 x := fun p127 => c1077 h p112 p127
  let n189 : ¬ e189 x := fun p189 => c1085 h p112 p189
  let n191 : ¬ e191 x := fun p191 => c1086 h p112 p191
  let n123 : ¬ e123 x := fun p123 => c1228 h p123 p216
  let n173 : ¬ e173 x := fun p173 => c4426 h p173 p112 n119 n118 n102 n94 n120 n104 n103 n101 n78 n75 n54 n117 n42
  let n304 : ¬ e304 x := fun p304 => c4427 h p304 n173 n123 n121 n95 n93 n175 n119 n137 n118 n102 n309 n307 n94 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  c4425 h n173 n304 n316 n191 n189 n127 n95 n93 n167 n175 n119 n118 n102 n315 n307 n303 n94 n151 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42

theorem c4429 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e316 x) → (¬ e42 x) → (¬ e191 x) → (¬ e173 x) → (¬ e127 x) → (¬ e95 x) → (¬ e93 x) → (¬ e167 x) → (¬ e175 x) → (¬ e119 x) → (¬ e118 x) → (¬ e102 x) → (¬ e315 x) → (¬ e307 x) → (¬ e303 x) → (¬ e94 x) → (¬ e151 x) → (¬ e135 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e75 x) → (¬ e54 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n304 n316 n42 n191 n173 n127 n95 n93 n167 n175 n119 n118 n102 n315 n307 n303 n94 n151 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 =>
  let p189 : e189 x := Classical.byContradiction fun n189 => c4425 h n173 n304 n316 n191 n189 n127 n95 n93 n167 n175 n119 n118 n102 n315 n307 n303 n94 n151 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42
  let n39 : ¬ e39 x := fun p39 => c199 h p39 p189
  let n96 : ¬ e96 x := fun p96 => c895 h p96 p189
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c4430 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e109 x) → (¬ e119 x) → (¬ e137 x) → e71 x → (¬ e64 x) → (¬ e102 x) → (¬ e315 x) → (¬ e309 x) → (¬ e307 x) → (¬ e303 x) → (¬ e215 x) → (¬ e110 x) → (¬ e94 x) → (¬ e66 x) → (¬ e151 x) → (¬ e135 x) → (¬ e220 x) → (¬ e218 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e75 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e54 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n175 n109 n119 n137 p71 n64 n102 n315 n309 n307 n303 n215 n110 n94 n66 n151 n135 n220 n218 n120 n116 n115 n113 n104 n103 n101 n78 n75 n73 n72 n70 n69 n54 n308 n76 n117 n63 n42 =>
  let n118 : ¬ e118 x := fun p118 => c638 h p71 p118
  let p111 : e111 x := Classical.byContradiction fun n111 => c4428 h n111 n175 n109 n119 n137 p71 n64 n102 n315 n309 n307 n303 n215 n110 n94 n66 n151 n135 n220 n218 n120 n116 n115 n113 n104 n103 n101 n78 n75 n73 n72 n70 n69 n54 n308 n76 n117 n63 n42
  let n93 : ¬ e93 x := fun p93 => c796 h p93 p111
  let n95 : ¬ e95 x := fun p95 => c851 h p95 p111
  let n121 : ¬ e121 x := fun p121 => c1046 h p111 p121
  let n123 : ¬ e123 x := fun p123 => c1047 h p111 p123
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n173 : ¬ e173 x := fun p173 => c1063 h p111 p173
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n304 : ¬ e304 x := fun p304 => c4427 h p304 n173 n123 n121 n95 n93 n175 n119 n137 n118 n102 n309 n307 n94 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42
  c4429 h n304 n316 n42 n191 n173 n127 n95 n93 n167 n175 n119 n118 n102 n315 n307 n303 n94 n151 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117

theorem c4431 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → (¬ e119 x) → (¬ e42 x) → (¬ e137 x) → e71 x → (¬ e64 x) → (¬ e102 x) → (¬ e315 x) → (¬ e309 x) → (¬ e307 x) → (¬ e303 x) → (¬ e215 x) → (¬ e110 x) → (¬ e94 x) → (¬ e66 x) → (¬ e151 x) → (¬ e135 x) → (¬ e220 x) → (¬ e218 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e75 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e54 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → False :=
  fun n109 n119 n42 n137 p71 n64 n102 n315 n309 n307 n303 n215 n110 n94 n66 n151 n135 n220 n218 n120 n116 n115 n113 n104 n103 n101 n78 n75 n73 n72 n70 n69 n54 n308 n76 n117 n63 =>
  let p175 : e175 x := Classical.byContradiction fun n175 => c4430 h n175 n109 n119 n137 p71 n64 n102 n315 n309 n307 n303 n215 n110 n94 n66 n151 n135 n220 n218 n120 n116 n115 n113 n104 n103 n101 n78 n75 n73 n72 n70 n69 n54 n308 n76 n117 n63 n42
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n112 : ¬ e112 x := fun p112 => c1084 h p112 p175
  c4053 h p71 n110 n109 n113 n69 n75 n120 n119 n116 n115 n112 n111 n78 n72 n66 n117 n63

theorem c4444 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e109 x) → (¬ e119 x) → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e120 x) → (¬ e116 x) → (¬ e115 x) → (¬ e113 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p175 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42 =>
  let n43 : ¬ e43 x := fun p43 => c320 h p43 p175
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  c4182 h p175 n111 n79 n109 n119 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63 n42

theorem c4445 {x : ℕ → ℤ} (h : OddEvenBad x) : e137 x → (¬ e41 x) → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun p137 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42 =>
  let n43 : ¬ e43 x := fun p43 => c314 h p43 p137
  c4185 h p137 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42

theorem c4449 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e141 x) → e151 x → (¬ e135 x) → (¬ e308 x) → (¬ e157 x) → False :=
  fun p153 n141 p151 n135 n308 n157 =>
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n137 : ¬ e137 x := fun p137 => c1446 h p137 p151
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n309 : ¬ e309 x := fun p309 => c1686 h p151 p309
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n307 : ¬ e307 x := fun p307 => c1685 h p151 p307
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n143 : ¬ e143 x := fun p143 => c3787 h p151 p143 n135 n157 n159 n308
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n199 : ¬ e199 x := fun p199 => c2705 h p153 p199 p302
  let n183 : ¬ e183 x := fun p183 => c2699 h p153 p183 p302
  let n313 : ¬ e313 x := fun p313 => c3731 h p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308
  let p181 : e181 x := Classical.byContradiction fun n181 => c3914 h n319 n181 n197 n183 n199 n141 p151 n175 n309 n137 p302 n157 n135 n308
  c3742 h p181 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157

theorem c4451 {x : ℕ → ℤ} (h : OddEvenBad x) : e228 x → (¬ e123 x) → (¬ e304 x) → (¬ e173 x) → (¬ e309 x) → (¬ e175 x) → (¬ e307 x) → (¬ e137 x) → e153 x → (¬ e303 x) → (¬ e121 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p228 n123 n304 n173 n309 n175 n307 n137 p153 n303 n121 n151 n135 n308 =>
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n125 : ¬ e125 x := fun p125 => c1260 h p125 p228
  let n127 : ¬ e127 x := fun p127 => c1290 h p127 p228
  let n165 : ¬ e165 x := fun p165 => c1800 h p165 p228
  let n167 : ¬ e167 x := fun p167 => c1817 h p167 p228
  let n177 : ¬ e177 x := fun p177 => c1901 h p177 p228
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n163 : ¬ e163 x := fun p163 => c3684 h p163 p153 n308 n307 n303 n316 n173 n167 n165 n125 n175 n135 n151 n127
  let n161 : ¬ e161 x := fun p161 => c1785 h p161 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n301 : ¬ e301 x := fun p301 => c2047 h p191 p301
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n311 : ¬ e311 x := fun p311 => c2703 h p153 p191 p311
  let n313 : ¬ e313 x := fun p313 => c2704 h p153 p191 p313
  let p302 : e302 x := Classical.byContradiction fun n302 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let p312 : e312 x := Classical.byContradiction fun n312 => c3680 h n311 n313 n179 n159 n177 n123 n301 n163 n161 n308 n310 n199 n307 n175 n173 n137 p153 n121 n135 n309 n312
  c2216 h p302 p312

theorem c4453 {x : ℕ → ℤ} (h : OddEvenBad x) : e109 x → (¬ e228 x) → (¬ e77 x) → (¬ e75 x) → (¬ e41 x) → (¬ e159 x) → (¬ e240 x) → (¬ e239 x) → (¬ e232 x) → (¬ e143 x) → (¬ e141 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e43 x) → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p109 n228 n77 n75 n41 n159 n240 n239 n232 n143 n141 n80 n78 n56 n55 n54 n52 n43 n135 n79 n76 n157 n42 =>
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n44 : ¬ e44 x := fun p44 => c339 h p44 p109
  let n53 : ¬ e53 x := fun p53 => c4308 h p53 n232 n240 n228 n143 n141 n159 n239 n55 n52 n43 n40 n135 n79 n157 n76
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4455 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e191 x) → (¬ e64 x) → e153 x → (¬ e79 x) → (¬ e76 x) → False :=
  fun p167 n191 n64 p153 n79 n76 =>
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n256 : ¬ e256 x := fun p256 => c1821 h p167 p256
  let n258 : ¬ e258 x := fun p258 => c1822 h p167 p258
  let n260 : ¬ e260 x := fun p260 => c1823 h p167 p260
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c4456 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e53 x) → (¬ e127 x) → (¬ e167 x) → (¬ e191 x) → (¬ e316 x) → (¬ e304 x) → (¬ e173 x) → (¬ e77 x) → (¬ e175 x) → (¬ e307 x) → (¬ e75 x) → (¬ e41 x) → (¬ e315 x) → (¬ e189 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e43 x) → (¬ e303 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e42 x) → False :=
  fun n53 n127 n167 n191 n316 n304 n173 n77 n175 n307 n75 n41 n315 n189 n80 n78 n56 n55 n54 n52 n43 n303 n151 n135 n308 n76 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n125 : ¬ e125 x := fun p125 => c4405 h p125 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n165 : ¬ e165 x := fun p165 => c4409 h p165 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4457 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e167 x) → (¬ e191 x) → (¬ e228 x) → (¬ e316 x) → (¬ e304 x) → (¬ e173 x) → (¬ e77 x) → (¬ e175 x) → (¬ e307 x) → (¬ e75 x) → (¬ e41 x) → (¬ e159 x) → (¬ e315 x) → (¬ e240 x) → (¬ e239 x) → (¬ e232 x) → (¬ e189 x) → (¬ e143 x) → (¬ e141 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e43 x) → (¬ e303 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun n127 n167 n191 n228 n316 n304 n173 n77 n175 n307 n75 n41 n159 n315 n240 n239 n232 n189 n143 n141 n80 n78 n56 n55 n54 n52 n43 n303 n151 n135 n308 n76 n157 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p53 : e53 x := Classical.byContradiction fun n53 => c4456 h n53 n127 n167 n191 n316 n304 n173 n77 n175 n307 n75 n41 n315 n189 n80 n78 n56 n55 n54 n52 n43 n303 n151 n135 n308 n76 n42
  let p40 : e40 x := Classical.byContradiction fun n40 => c4308 h p53 n232 n240 n228 n143 n141 n159 n239 n55 n52 n43 n40 n135 n79 n157 n76
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let n165 : ¬ e165 x := fun p165 => c233 h p40 p165
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4458 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → (¬ e230 x) → (¬ e226 x) → (¬ e131 x) → (¬ e129 x) → (¬ e37 x) → (¬ e236 x) → (¬ e64 x) → (¬ e137 x) → (¬ e235 x) → (¬ e151 x) → (¬ e46 x) → False :=
  fun p40 n230 n226 n131 n129 n37 n236 n64 n137 n235 n151 n46 =>
  let n34 : ¬ e34 x := fun p34 => c160 h p34 p40
  let n49 : ¬ e49 x := fun p49 => c214 h p40 p49
  let n225 : ¬ e225 x := fun p225 => c237 h p40 p225
  let n229 : ¬ e229 x := fun p229 => c238 h p40 p229
  c3628 h n34 n226 n235 n64 n225 n229 n129 n137 n131 n46 n230 n37 n49 n151 n236

theorem c4462 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e123 x) → e304 x → (¬ e173 x) → (¬ e309 x) → (¬ e175 x) → (¬ e307 x) → (¬ e137 x) → (¬ e121 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308 =>
  let n177 : ¬ e177 x := fun p177 => c808 h p93 p177
  let n179 : ¬ e179 x := fun p179 => c2617 h p93 p179 p304
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4463 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → e304 x → (¬ e173 x) → (¬ e77 x) → (¬ e309 x) → (¬ e175 x) → (¬ e75 x) → (¬ e137 x) → (¬ e41 x) → (¬ e119 x) → e153 x → (¬ e43 x) → (¬ e121 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun n123 p304 n173 n77 n309 n175 n75 n137 n41 n119 p153 n43 n121 n151 n135 n308 n76 n117 n42 =>
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n80 : ¬ e80 x := fun p80 => c751 h p80 p153
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let p53 : e53 x := Classical.byContradiction fun n53 => c4415 h n123 p304 n307 n43 n309 n175 n137 n41 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n42
  let n191 : ¬ e191 x := fun p191 => c4154 h p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n94 : ¬ e94 x := fun p94 => c434 h p53 p94
  let n102 : ¬ e102 x := fun p102 => c435 h p53 p102
  let n118 : ¬ e118 x := fun p118 => c436 h p53 p118
  let n93 : ¬ e93 x := fun p93 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let p95 : e95 x := Classical.byContradiction fun n95 => c4427 h p304 n173 n123 n121 n95 n93 n175 n119 n137 n118 n102 n309 n307 n94 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  c3698 h p95 n161 n302 n163 n127 n151 n191 n135 p153

theorem c4464 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e123 x → (¬ e64 x) → (¬ e137 x) → (¬ e235 x) → (¬ e151 x) → (¬ e46 x) → False :=
  fun p40 p123 n64 n137 n235 n151 n46 =>
  let n236 : ¬ e236 x := fun p236 => c1234 h p123 p236
  let n230 : ¬ e230 x := fun p230 => c1232 h p123 p230
  let n226 : ¬ e226 x := fun p226 => c1230 h p123 p226
  let n131 : ¬ e131 x := fun p131 => c1213 h p123 p131
  let n37 : ¬ e37 x := fun p37 => c171 h p37 p123
  let n129 : ¬ e129 x := fun p129 => c229 h p40 p129
  c4458 h p40 n230 n226 n131 n129 n37 n236 n64 n137 n235 n151 n46

theorem c4465 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e77 x) → (¬ e64 x) → (¬ e75 x) → (¬ e137 x) → (¬ e41 x) → (¬ e159 x) → (¬ e240 x) → (¬ e239 x) → (¬ e235 x) → (¬ e232 x) → (¬ e160 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e43 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p123 n77 n64 n75 n137 n41 n159 n240 n239 n235 n232 n160 n144 n143 n141 n80 n78 n56 n55 n54 n52 n43 n151 n135 n46 n79 n76 n157 n42 =>
  let n31 : ¬ e31 x := fun p31 => c151 h p31 p123
  let n44 : ¬ e44 x := fun p44 => c341 h p44 p123
  let n87 : ¬ e87 x := fun p87 => c778 h p87 p123
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n204 : ¬ e204 x := fun p204 => c1225 h p123 p204
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  let n216 : ¬ e216 x := fun p216 => c1228 h p123 p216
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n28 : ¬ e28 x := fun p28 => c3855 h n75 n80 n78 n56 n54 n52 n240 n232 n228 n160 n159 n144 n143 n141 n136 n79 n55 n157 n135 n43 n41 p28 n76 n42
  let n109 : ¬ e109 x := fun p109 => c4453 h p109 n228 n77 n75 n41 n159 n240 n239 n232 n143 n141 n80 n78 n56 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let n40 : ¬ e40 x := fun p40 => c4464 h p40 p123 n64 n137 n235 n151 n46
  let n53 : ¬ e53 x := fun p53 => c4308 h p53 n232 n240 n228 n143 n141 n159 n239 n55 n52 n43 n40 n135 n79 n157 n76
  c4186 h n40 n216 n208 n204 n95 n87 n44 n31 n111 n64 n79 n109 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n28 n76 n42

theorem c4468 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e39 x) → (¬ e228 x) → (¬ e75 x) → (¬ e231 x) → (¬ e159 x) → (¬ e240 x) → (¬ e239 x) → (¬ e232 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e78 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e43 x) → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42 =>
  let p227 : e227 x := Classical.byContradiction fun n227 => c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let n134 : ¬ e134 x := fun p134 => c1370 h p134 p227
  let n136 : ¬ e136 x := fun p136 => c1439 h p136 p227
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4469 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e127 x) → (¬ e228 x) → (¬ e316 x) → (¬ e304 x) → (¬ e173 x) → (¬ e64 x) → (¬ e175 x) → (¬ e307 x) → (¬ e75 x) → (¬ e231 x) → e153 x → (¬ e43 x) → (¬ e303 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun n191 n127 n228 n316 n304 n173 n64 n175 n307 n75 n231 p153 n43 n303 n151 n135 n308 n76 n157 n42 =>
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
  let n167 : ¬ e167 x := fun p167 => c4455 h p167 n191 n64 p153 n79 n76
  let n39 : ¬ e39 x := fun p39 => c4424 h p39 n173 n304 n316 n191 n189 n127 n167 n175 n315 n307 n303 n151 n135 n308
  let p40 : e40 x := Classical.byContradiction fun n40 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let n165 : ¬ e165 x := fun p165 => c233 h p40 p165
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4470 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e123 x) → (¬ e173 x) → (¬ e309 x) → (¬ e175 x) → (¬ e307 x) → (¬ e137 x) → e153 x → (¬ e121 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308 =>
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n161 : ¬ e161 x := fun p161 => c1785 h p161 p191
  let n163 : ¬ e163 x := fun p163 => c1790 h p163 p191
  let n177 : ¬ e177 x := fun p177 => c1899 h p177 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n301 : ¬ e301 x := fun p301 => c2047 h p191 p301
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n311 : ¬ e311 x := fun p311 => c2703 h p153 p191 p311
  let n313 : ¬ e313 x := fun p313 => c2704 h p153 p191 p313
  let p302 : e302 x := Classical.byContradiction fun n302 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let p312 : e312 x := Classical.byContradiction fun n312 => c3680 h n311 n313 n179 n159 n177 n123 n301 n163 n161 n308 n310 n199 n307 n175 n173 n137 p153 n121 n135 n309 n312
  c2216 h p302 p312

theorem c4472 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e64 x) → (¬ e75 x) → (¬ e137 x) → (¬ e231 x) → (¬ e159 x) → (¬ e240 x) → (¬ e239 x) → (¬ e235 x) → (¬ e232 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e78 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e43 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p123 n64 n75 n137 n231 n159 n240 n239 n235 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n151 n135 n46 n79 n76 n157 n42 =>
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n40 : ¬ e40 x := fun p40 => c4464 h p40 p123 n64 n137 n235 n151 n46
  let p227 : e227 x := Classical.byContradiction fun n227 => c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227
  let p39 : e39 x := Classical.byContradiction fun n39 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  c204 h p39 p227

theorem c4473 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → (¬ e95 x) → e304 x → (¬ e173 x) → (¬ e123 x) → (¬ e118 x) → (¬ e309 x) → (¬ e175 x) → (¬ e307 x) → (¬ e75 x) → (¬ e137 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e54 x) → (¬ e119 x) → (¬ e121 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p40 n95 p304 n173 n123 n118 n309 n175 n307 n75 n137 n120 n104 n103 n101 n78 n54 n119 n121 n135 n308 n117 n42 =>
  let n93 : ¬ e93 x := fun p93 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n177 : ¬ e177 x := fun p177 => c235 h p40 p177
  let n179 : ¬ e179 x := fun p179 => c2458 h p40 p179 p304
  let p102 : e102 x := Classical.byContradiction fun n102 => c4427 h p304 n173 n123 n121 n95 n93 n175 n119 n137 n118 n102 n309 n307 n94 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42
  c3723 h p304 n173 n123 n175 n177 n121 n135 p102 n179 n137 n308

theorem c4474 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → e304 x → (¬ e173 x) → (¬ e123 x) → e77 x → (¬ e309 x) → (¬ e175 x) → (¬ e307 x) → (¬ e75 x) → (¬ e137 x) → (¬ e220 x) → (¬ e212 x) → (¬ e120 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e119 x) → (¬ e43 x) → (¬ e121 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun n95 p304 n173 n123 p77 n309 n175 n307 n75 n137 n220 n212 n120 n104 n103 n101 n78 n55 n54 n52 n119 n43 n121 n135 n308 n76 n117 n42 =>
  let n93 : ¬ e93 x := fun p93 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let n208 : ¬ e208 x := fun p208 => c3604 h p304 n309 n307 p208 n123 n308
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n40 : ¬ e40 x := fun p40 => c4473 h p40 n95 p304 n173 n123 n118 n309 n175 n307 n75 n137 n120 n104 n103 n101 n78 n54 n119 n121 n135 n308 n117 n42
  let n94 : ¬ e94 x := fun p94 => c4051 h p94 p77 n40 n93 n103 n101 n55 n52 n43 n95 n220 n119 n79 n76 n117
  let p102 : e102 x := Classical.byContradiction fun n102 => c4427 h p304 n173 n123 n121 n95 n93 n175 n119 n137 n118 n102 n309 n307 n94 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42
  let n207 : ¬ e207 x := fun p207 => c954 h p102 p207
  let n211 : ¬ e211 x := fun p211 => c955 h p102 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c4476 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e75 x) → (¬ e231 x) → (¬ e159 x) → (¬ e240 x) → (¬ e239 x) → (¬ e232 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e78 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e43 x) → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p173 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42 =>
  let n39 : ¬ e39 x := fun p39 => c197 h p39 p173
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n228 : ¬ e228 x := fun p228 => c1851 h p173 p228
  c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42

theorem c4479 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e137 x) → (¬ e233 x) → (¬ e159 x) → (¬ e240 x) → (¬ e239 x) → (¬ e147 x) → (¬ e145 x) → (¬ e61 x) → (¬ e58 x) → (¬ e46 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → False :=
  fun p309 n137 n233 n159 n240 n239 n147 n145 n61 n58 n46 n79 n76 n157 =>
  let n49 : ¬ e49 x := fun p49 => c396 h p49 p309
  let n229 : ¬ e229 x := fun p229 => c2111 h p229 p309
  let n230 : ¬ e230 x := fun p230 => c2113 h p230 p309
  let n234 : ¬ e234 x := fun p234 => c2124 h p234 p309
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c4480 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e299 x) → (¬ e297 x) → (¬ e259 x) → (¬ e257 x) → (¬ e255 x) → (¬ e197 x) → (¬ e193 x) → (¬ e189 x) → (¬ e115 x) → (¬ e113 x) → (¬ e73 x) → (¬ e70 x) → (¬ e119 x) → (¬ e79 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117 =>
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n191 : ¬ e191 x := fun p191 => c1869 h p175 p191
  let n195 : ¬ e195 x := fun p195 => c1870 h p175 p195
  let n199 : ¬ e199 x := fun p199 => c1871 h p175 p199
  let n256 : ¬ e256 x := fun p256 => c1878 h p175 p256
  let n258 : ¬ e258 x := fun p258 => c1879 h p175 p258
  let n260 : ¬ e260 x := fun p260 => c1880 h p175 p260
  let n295 : ¬ e295 x := fun p295 => c1885 h p175 p295
  let n296 : ¬ e296 x := fun p296 => c1886 h p175 p296
  let n298 : ¬ e298 x := fun p298 => c1887 h p175 p298
  let n300 : ¬ e300 x := fun p300 => c1888 h p175 p300
  let p64 : e64 x := Classical.byContradiction fun n64 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let p109 : e109 x := Classical.byContradiction fun n109 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  c557 h p64 p109

theorem c4481 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e127 x) → (¬ e167 x) → (¬ e191 x) → (¬ e316 x) → (¬ e304 x) → (¬ e307 x) → (¬ e173 x) → (¬ e268 x) → (¬ e228 x) → e75 x → (¬ e175 x) → (¬ e159 x) → (¬ e315 x) → (¬ e280 x) → (¬ e272 x) → (¬ e240 x) → (¬ e232 x) → (¬ e220 x) → (¬ e212 x) → (¬ e189 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e43 x) → (¬ e303 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun n40 n127 n167 n191 n316 n304 n307 n173 n268 n228 p75 n175 n159 n315 n280 n272 n240 n232 n220 n212 n189 n143 n141 n103 n101 n55 n52 n119 n43 n303 n151 n135 n308 n76 n157 n117 =>
  let n208 : ¬ e208 x := fun p208 => c4365 h p208 n127 n191 n304 n167 n316 n173 n175 n189 n315 n307 n303 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n125 : ¬ e125 x := fun p125 => c4342 h p125 n280 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let p95 : e95 x := Classical.byContradiction fun n95 => c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let p165 : e165 x := Classical.byContradiction fun n165 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c861 h p95 p165

theorem c4482 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e167 x) → (¬ e117 x) → (¬ e191 x) → (¬ e316 x) → (¬ e304 x) → (¬ e307 x) → (¬ e173 x) → (¬ e268 x) → (¬ e228 x) → e75 x → (¬ e175 x) → (¬ e159 x) → (¬ e315 x) → (¬ e280 x) → (¬ e272 x) → (¬ e240 x) → (¬ e232 x) → (¬ e220 x) → (¬ e212 x) → (¬ e189 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e43 x) → (¬ e303 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → False :=
  fun n127 n167 n117 n191 n316 n304 n307 n173 n268 n228 p75 n175 n159 n315 n280 n272 n240 n232 n220 n212 n189 n143 n141 n103 n101 n55 n52 n119 n43 n303 n151 n135 n308 n76 n157 =>
  let p40 : e40 x := Classical.byContradiction fun n40 => c4481 h n40 n127 n167 n191 n316 n304 n307 n173 n268 n228 p75 n175 n159 n315 n280 n272 n240 n232 n220 n212 n189 n143 n141 n103 n101 n55 n52 n119 n43 n303 n151 n135 n308 n76 n157 n117
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let n165 : ¬ e165 x := fun p165 => c233 h p40 p165
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4484 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e64 x) → (¬ e268 x) → (¬ e228 x) → e75 x → (¬ e137 x) → (¬ e159 x) → (¬ e280 x) → (¬ e272 x) → (¬ e240 x) → (¬ e235 x) → (¬ e232 x) → (¬ e220 x) → (¬ e212 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e43 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p123 n64 n268 n228 p75 n137 n159 n280 n272 n240 n235 n232 n220 n212 n143 n141 n103 n101 n55 n52 n119 n43 n151 n135 n46 n79 n76 n157 n117 =>
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n208 : ¬ e208 x := fun p208 => c1226 h p123 p208
  let n40 : ¬ e40 x := fun p40 => c4464 h p40 p123 n64 n137 n235 n151 n46
  c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c4485 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e302 x) → (¬ e163 x) → (¬ e161 x) → (¬ e191 x) → e153 x → (¬ e151 x) → (¬ e135 x) → False :=
  fun p95 n302 n163 n161 n191 p153 n151 n135 =>
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  c3698 h p95 n161 n302 n163 n127 n151 n191 n135 p153

theorem c4487 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e268 x) → (¬ e159 x) → (¬ e280 x) → (¬ e279 x) → (¬ e272 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e119 x) → (¬ e135 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p307 n268 n159 n280 n279 n272 n143 n141 n103 n101 n119 n135 n157 n117 =>
  let n93 : ¬ e93 x := fun p93 => c821 h p93 p307
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  let n267 : ¬ e267 x := fun p267 => c2158 h p267 p307
  let n271 : ¬ e271 x := fun p271 => c2164 h p271 p307
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4488 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → e75 x → (¬ e159 x) → (¬ e55 x) → (¬ e52 x) → (¬ e119 x) → (¬ e43 x) → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → False :=
  fun p173 p75 n159 n55 n52 n119 n43 n135 n79 n76 n157 n117 =>
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  c4359 h p173 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c4495 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e303 x) → (¬ e142 x) → (¬ e228 x) → (¬ e191 x) → (¬ e316 x) → (¬ e304 x) → (¬ e64 x) → (¬ e173 x) → (¬ e307 x) → (¬ e43 x) → (¬ e41 x) → (¬ e175 x) → e153 x → (¬ e75 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun n127 n303 n142 n228 n191 n316 n304 n64 n173 n307 n43 n41 n175 p153 n75 n151 n135 n308 n76 n157 n42 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n167 : ¬ e167 x := fun p167 => c4455 h p167 n191 n64 p153 n79 n76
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
  let n80 : ¬ e80 x := fun p80 => c751 h p80 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let p77 : e77 x := Classical.byContradiction fun n77 => c4457 h n127 n167 n191 n228 n316 n304 n173 n77 n175 n307 n75 n41 n159 n315 n240 n239 n232 n189 n143 n141 n80 n78 n56 n55 n54 n52 n43 n303 n151 n135 n308 n76 n157 n42
  let p231 : e231 x := Classical.byContradiction fun n231 => c4469 h n191 n127 n228 n316 n304 n173 n64 n175 n307 n75 n231 p153 n43 n303 n151 n135 n308 n76 n157 n42
  let n39 : ¬ e39 x := fun p39 => c4424 h p39 n173 n304 n316 n191 n189 n127 n167 n175 n315 n307 n303 n151 n135 n308
  let n134 : ¬ e134 x := fun p134 => c2606 h p77 p134 p231
  let n136 : ¬ e136 x := fun p136 => c2607 h p77 p136 p231
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4496 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e228 x) → (¬ e40 x) → (¬ e43 x) → (¬ e41 x) → (¬ e159 x) → (¬ e240 x) → (¬ e239 x) → (¬ e232 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e75 x) → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p127 n228 n40 n43 n41 n159 n240 n239 n232 n160 n158 n144 n143 n141 n80 n78 n56 n55 n54 n52 n75 n135 n79 n76 n157 n63 n42 =>
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let n53 : ¬ e53 x := fun p53 => c4308 h p53 n232 n240 n228 n143 n141 n159 n239 n55 n52 n43 n40 n135 n79 n157 n76
  let n44 : ¬ e44 x := fun p44 => c343 h p44 p127
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n136 : ¬ e136 x := fun p136 => c1276 h p127 p136
  let n39 : ¬ e39 x := fun p39 => c4236 h p127 p39 n111 n63
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let p134 : e134 x := Classical.byContradiction fun n134 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  c2606 h p77 p134 p231

theorem c4497 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e173 x) → (¬ e307 x) → (¬ e175 x) → (¬ e159 x) → (¬ e319 x) → (¬ e197 x) → (¬ e143 x) → (¬ e141 x) → (¬ e135 x) → (¬ e308 x) → (¬ e157 x) → False :=
  fun p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157 =>
  let n181 : ¬ e181 x := fun p181 => c1951 h p181 p303
  let n183 : ¬ e183 x := fun p183 => c1988 h p183 p303
  let n199 : ¬ e199 x := fun p199 => c2081 h p199 p303
  let n311 : ¬ e311 x := fun p311 => c2222 h p303 p311
  let n312 : ¬ e312 x := fun p312 => c2223 h p303 p312
  c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199

theorem c4498 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e123 x) → (¬ e304 x) → (¬ e40 x) → (¬ e64 x) → (¬ e173 x) → (¬ e309 x) → (¬ e307 x) → (¬ e43 x) → (¬ e41 x) → (¬ e175 x) → e153 x → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n121 n123 n304 n40 n64 n173 n309 n307 n43 n41 n175 p153 n75 n137 n151 n135 n308 n76 n157 n63 n42 =>
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n303 : ¬ e303 x := fun p303 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n80 : ¬ e80 x := fun p80 => c751 h p80 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n228 : ¬ e228 x := fun p228 => c4451 h p228 n123 n304 n173 n309 n175 n307 n137 p153 n303 n121 n151 n135 n308
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let n127 : ¬ e127 x := fun p127 => c4496 h p127 n228 n40 n43 n41 n159 n240 n239 n232 n160 n158 n144 n143 n141 n80 n78 n56 n55 n54 n52 n75 n135 n79 n76 n157 n63 n42
  c4495 h n127 n303 n142 n228 n191 n316 n304 n64 n173 n307 n43 n41 n175 p153 n75 n151 n135 n308 n76 n157 n42

theorem c4499 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e40 x) → (¬ e43 x) → (¬ e119 x) → (¬ e159 x) → (¬ e280 x) → (¬ e279 x) → (¬ e272 x) → (¬ e240 x) → (¬ e239 x) → (¬ e232 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e78 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e75 x) → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42 =>
  let n39 : ¬ e39 x := fun p39 => c190 h p39 p121
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  let n228 : ¬ e228 x := fun p228 => c1203 h p121 p228
  let n268 : ¬ e268 x := fun p268 => c1207 h p121 p268
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let n267 : ¬ e267 x := fun p267 => c2115 h p231 p267
  let n271 : ¬ e271 x := fun p271 => c2116 h p231 p271
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4500 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e40 x) → (¬ e64 x) → (¬ e43 x) → (¬ e41 x) → (¬ e119 x) → (¬ e159 x) → (¬ e280 x) → (¬ e279 x) → (¬ e272 x) → (¬ e240 x) → (¬ e239 x) → (¬ e235 x) → (¬ e232 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e103 x) → (¬ e101 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p123 n40 n64 n43 n41 n119 n159 n280 n279 n272 n240 n239 n235 n232 n160 n158 n144 n143 n141 n103 n101 n80 n78 n56 n55 n54 n52 n75 n137 n151 n135 n46 n79 n76 n157 n117 n42 =>
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n268 : ¬ e268 x := fun p268 => c1238 h p123 p268
  let p77 : e77 x := Classical.byContradiction fun n77 => c4465 h p123 n77 n64 n75 n137 n41 n159 n240 n239 n235 n232 n160 n144 n143 n141 n80 n78 n56 n55 n54 n52 n43 n151 n135 n46 n79 n76 n157 n42
  let p231 : e231 x := Classical.byContradiction fun n231 => c4472 h p123 n64 n75 n137 n231 n159 n240 n239 n235 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n151 n135 n46 n79 n76 n157 n42
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let n134 : ¬ e134 x := fun p134 => c2606 h p77 p134 p231
  let n267 : ¬ e267 x := fun p267 => c2115 h p231 p267
  let n271 : ¬ e271 x := fun p271 => c2116 h p231 p271
  let p39 : e39 x := Classical.byContradiction fun n39 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let p93 : e93 x := Classical.byContradiction fun n93 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  c185 h p39 p93

theorem c4501 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e64 x) → (¬ e173 x) → (¬ e309 x) → (¬ e43 x) → (¬ e41 x) → e153 x → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n40 n64 n173 n309 n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42 =>
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n119 : ¬ e119 x := fun p119 => c3700 h p119 p153 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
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
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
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
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n121 : ¬ e121 x := fun p121 => c4499 h p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42
  let n123 : ¬ e123 x := fun p123 => c4500 h p123 n40 n64 n43 n41 n119 n159 n280 n279 n272 n240 n239 n235 n232 n160 n158 n144 n143 n141 n103 n101 n80 n78 n56 n55 n54 n52 n75 n137 n151 n135 n46 n79 n76 n157 n117 n42
  let p304 : e304 x := Classical.byContradiction fun n304 => c4498 h n121 n123 n304 n40 n64 n173 n309 n307 n43 n41 n175 p153 n75 n137 n151 n135 n308 n76 n157 n63 n42
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let p77 : e77 x := Classical.byContradiction fun n77 => c4463 h n123 p304 n173 n77 n309 n175 n75 n137 n41 n119 p153 n43 n121 n151 n135 n308 n76 n117 n42
  let n95 : ¬ e95 x := fun p95 => c4485 h p95 n302 n163 n161 n191 p153 n151 n135
  c4474 h n95 p304 n173 n123 p77 n309 n175 n307 n75 n137 n220 n212 n120 n104 n103 n101 n78 n55 n54 n52 n119 n43 n121 n135 n308 n76 n117 n42

theorem c4502 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → e40 x → (¬ e64 x) → (¬ e235 x) → (¬ e137 x) → (¬ e151 x) → (¬ e46 x) → False :=
  fun p127 p40 n64 n235 n137 n151 n46 =>
  let n129 : ¬ e129 x := fun p129 => c229 h p40 p129
  let n37 : ¬ e37 x := fun p37 => c172 h p37 p127
  let n131 : ¬ e131 x := fun p131 => c1274 h p127 p131
  let n226 : ¬ e226 x := fun p226 => c1289 h p127 p226
  let n230 : ¬ e230 x := fun p230 => c1291 h p127 p230
  let n236 : ¬ e236 x := fun p236 => c1293 h p127 p236
  c4458 h p40 n230 n226 n131 n129 n37 n236 n64 n137 n235 n151 n46

theorem c4503 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e173 x) → (¬ e309 x) → (¬ e43 x) → (¬ e41 x) → e153 x → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n64 n173 n309 n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42 =>
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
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
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n299 : ¬ e299 x := fun p299 => c1717 h p153 p299
  let n175 : ¬ e175 x := fun p175 => c4480 h p175 n299 n297 n259 n257 n255 n197 n193 n189 n115 n113 n73 n70 n119 n79 n76 n117
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
  let n303 : ¬ e303 x := fun p303 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let p40 : e40 x := Classical.byContradiction fun n40 => c4501 h n40 n64 n173 n309 n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n121 : ¬ e121 x := fun p121 => c227 h p40 p121
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let n165 : ¬ e165 x := fun p165 => c233 h p40 p165
  let n177 : ¬ e177 x := fun p177 => c235 h p40 p177
  let n123 : ¬ e123 x := fun p123 => c4464 h p40 p123 n64 n137 n235 n151 n46
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n167 : ¬ e167 x := fun p167 => c4455 h p167 n191 n64 p153 n79 n76
  let n127 : ¬ e127 x := fun p127 => c4502 h p127 p40 n64 n235 n137 n151 n46
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n179 : ¬ e179 x := fun p179 => c2458 h p40 p179 p304
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4504 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e228 x) → e64 x → (¬ e43 x) → (¬ e41 x) → (¬ e159 x) → (¬ e240 x) → (¬ e239 x) → (¬ e232 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e75 x) → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun n228 p64 n43 n41 n159 n240 n239 n232 n160 n158 n144 n143 n141 n80 n78 n56 n55 n54 n52 n75 n135 n79 n76 n157 n42 =>
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n53 : ¬ e53 x := fun p53 => c4308 h p53 n232 n240 n228 n143 n141 n159 n239 n55 n52 n43 n40 n135 n79 n157 n76
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let p77 : e77 x := Classical.byContradiction fun n77 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n136 : ¬ e136 x := fun p136 => c2607 h p77 p136 p231
  let n134 : ¬ e134 x := fun p134 => c2606 h p77 p134 p231
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4505 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e309 x) → (¬ e43 x) → (¬ e41 x) → e153 x → (¬ e75 x) → (¬ e137 x) → (¬ e151 x) → (¬ e135 x) → (¬ e46 x) → (¬ e308 x) → (¬ e76 x) → (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun n173 n309 n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42 =>
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n119 : ¬ e119 x := fun p119 => c3700 h p119 p153 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n307 : ¬ e307 x := fun p307 => c4183 h p307 n79 n119 n78 n75 n41 n43 n76 n117 n42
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
  let n159 : ¬ e159 x := fun p159 => c3699 h p159 p153 n135 n308
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n240 : ¬ e240 x := fun p240 => c1708 h p153 p240
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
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
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n303 : ¬ e303 x := fun p303 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let p64 : e64 x := Classical.byContradiction fun n64 => c4503 h n64 n173 n309 n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n121 : ¬ e121 x := fun p121 => c4499 h p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42
  let p228 : e228 x := Classical.byContradiction fun n228 => c4504 h n228 p64 n43 n41 n159 n240 n239 n232 n160 n158 n144 n143 n141 n80 n78 n56 n55 n54 n52 n75 n135 n79 n76 n157 n42
  let n123 : ¬ e123 x := fun p123 => c1231 h p123 p228
  let n134 : ¬ e134 x := fun p134 => c1371 h p134 p228
  let p304 : e304 x := Classical.byContradiction fun n304 => c4451 h p228 n123 n304 n173 n309 n175 n307 n137 p153 n303 n121 n151 n135 n308
  let p179 : e179 x := Classical.byContradiction fun n179 => c4010 h p304 n179 n240 n173 n158 n75 n175 p64 n159 n137 n79 n123 n43 n157 n135 n309 n307 n134 n40 n39 n121 n308 n76 n42
  let p77 : e77 x := Classical.byContradiction fun n77 => c4463 h n123 p304 n173 n77 n309 n175 n75 n137 n41 n119 p153 n43 n121 n151 n135 n308 n76 n117 n42
  let n95 : ¬ e95 x := fun p95 => c2627 h p95 p179 p304
  c4474 h n95 p304 n173 n123 p77 n309 n175 n307 n75 n137 n220 n212 n120 n104 n103 n101 n78 n55 n54 n52 n119 n43 n121 n135 n308 n76 n117 n42

theorem c4506 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e43 x) → (¬ e41 x) → (¬ e159 x) → (¬ e259 x) → (¬ e257 x) → (¬ e255 x) → (¬ e240 x) → (¬ e239 x) → (¬ e232 x) → (¬ e197 x) → (¬ e193 x) → (¬ e189 x) → (¬ e160 x) → (¬ e158 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e80 x) → (¬ e78 x) → (¬ e73 x) → (¬ e70 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e75 x) → (¬ e135 x) → (¬ e79 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → False :=
  fun p173 n43 n41 n159 n259 n257 n255 n240 n239 n232 n197 n193 n189 n160 n158 n144 n143 n141 n80 n78 n73 n70 n56 n55 n54 n52 n75 n135 n79 n76 n157 n42 =>
  let n191 : ¬ e191 x := fun p191 => c1845 h p173 p191
  let n195 : ¬ e195 x := fun p195 => c1846 h p173 p195
  let n199 : ¬ e199 x := fun p199 => c1847 h p173 p199
  let n228 : ¬ e228 x := fun p228 => c1851 h p173 p228
  let n256 : ¬ e256 x := fun p256 => c1856 h p173 p256
  let n258 : ¬ e258 x := fun p258 => c1857 h p173 p258
  let n260 : ¬ e260 x := fun p260 => c1858 h p173 p260
  let n64 : ¬ e64 x := fun p64 => c4504 h n228 p64 n43 n41 n159 n240 n239 n232 n160 n158 n144 n143 n141 n80 n78 n56 n55 n54 n52 n75 n135 n79 n76 n157 n42
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73


end Erdos789.Ten
