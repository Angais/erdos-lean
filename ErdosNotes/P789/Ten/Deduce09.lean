import ErdosNotes.P789.Ten.Deduce08

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c4730 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e64 x) → (¬ e235 x) → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e135 x) → e117 x → (¬ e42 x) → (¬ e79 x) → False :=
  fun p121 n64 n235 n240 n43 n159 n151 n39 n135 p117 n42 n79 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n40 : ¬ e40 x := fun p40 => c227 h p40 p121
  let n136 : ¬ e136 x := fun p136 => c1193 h p121 p136
  let n141 : ¬ e141 x := fun p141 => c1195 h p121 p141
  let n143 : ¬ e143 x := fun p143 => c1196 h p121 p143
  let n144 : ¬ e144 x := fun p144 => c1197 h p121 p144
  let n155 : ¬ e155 x := fun p155 => c1199 h p121 p155
  let n160 : ¬ e160 x := fun p160 => c1201 h p121 p160
  let n228 : ¬ e228 x := fun p228 => c1203 h p121 p228
  let n236 : ¬ e236 x := fun p236 => c1204 h p121 p236
  let n238 : ¬ e238 x := fun p238 => c1205 h p121 p238
  let n237 : ¬ e237 x := fun p237 => c4729 h p237 p121 n240 n43 n159 n39 n135 n239 n158 n157 n78 n76 n75 n55 n54 n52 n42 n79
  let p153 : e153 x := Classical.byContradiction fun n153 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let n134 : ¬ e134 x := fun p134 => c2653 h p117 p134 p231
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4731 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e64 x) → (¬ e235 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e135 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e79 x) → False :=
  fun p307 n64 n235 n240 n159 n151 n39 n135 p117 n63 n42 n79 =>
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
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n134 : ¬ e134 x := fun p134 => c1372 h p134 p307
  let n136 : ¬ e136 x := fun p136 => c1441 h p136 p307
  let n141 : ¬ e141 x := fun p141 => c1550 h p141 p307
  let n142 : ¬ e142 x := fun p142 => c1560 h p142 p307
  let n143 : ¬ e143 x := fun p143 => c1579 h p143 p307
  let n152 : ¬ e152 x := fun p152 => c1694 h p152 p307
  let n155 : ¬ e155 x := fun p155 => c1738 h p155 p307
  let n156 : ¬ e156 x := fun p156 => c1750 h p156 p307
  let n160 : ¬ e160 x := fun p160 => c1783 h p160 p307
  let n236 : ¬ e236 x := fun p236 => c2126 h p236 p307
  let n238 : ¬ e238 x := fun p238 => c2135 h p238 p307
  let p144 : e144 x := Classical.byContradiction fun n144 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let n153 : ¬ e153 x := fun p153 => c1585 h p144 p153
  let n154 : ¬ e154 x := fun p154 => c1586 h p144 p154
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n66 : ¬ e66 x := fun p66 => c2533 h p66 p117 p237
  let n150 : ¬ e150 x := fun p150 => c2657 h p117 p150 p237
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4732 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → e123 x → (¬ e64 x) → (¬ e235 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → e117 x → (¬ e63 x) → (¬ e79 x) → False :=
  fun n153 p123 n64 n235 n240 n159 n151 p117 n63 n79 =>
  let n238 : ¬ e238 x := fun p238 => c1235 h p123 p238
  let n236 : ¬ e236 x := fun p236 => c1234 h p123 p236
  let n160 : ¬ e160 x := fun p160 => c1224 h p123 p160
  let n156 : ¬ e156 x := fun p156 => c1222 h p123 p156
  let n155 : ¬ e155 x := fun p155 => c1221 h p123 p155
  let n152 : ¬ e152 x := fun p152 => c1220 h p123 p152
  let n66 : ¬ e66 x := fun p66 => c567 h p66 p123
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

theorem c4733 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e144 x) → (¬ e141 x) → (¬ e232 x) → (¬ e228 x) → (¬ e160 x) → (¬ e143 x) → (¬ e136 x) → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → e117 x → (¬ e42 x) → (¬ e79 x) → False :=
  fun n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let n134 : ¬ e134 x := fun p134 => c2653 h p117 p134 p231
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4734 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e64 x) → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e79 x) → False :=
  fun p123 n64 n240 n43 n159 n151 n39 n137 n135 p117 n63 n42 n79 =>
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n143 : ¬ e143 x := fun p143 => c1217 h p123 p143
  let n160 : ¬ e160 x := fun p160 => c1224 h p123 p160
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n232 : ¬ e232 x := fun p232 => c1233 h p123 p232
  let p153 : e153 x := Classical.byContradiction fun n153 => c4732 h n153 p123 n64 n235 n240 n159 n151 p117 n63 n79
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let p40 : e40 x := Classical.byContradiction fun n40 => c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  c4464 h p40 p123 n64 n137 n235 n151 n46

theorem c4735 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e177 x) → (¬ e123 x) → (¬ e307 x) → (¬ e121 x) → (¬ e64 x) → (¬ e43 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n177 n123 n307 n121 n64 n43 n151 n137 n135 n309 p117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n175 : ¬ e175 x := fun p175 => c4728 h p175 n64 n235 n240 n159 n151 p117 n63 n79
  let n319 : ¬ e319 x := fun p319 => c1142 h p117 p319
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let p303 : e303 x := Classical.byContradiction fun n303 => c4726 h n175 n121 n307 n123 n303 n177 n64 n43 n151 n137 n135 n309 p117 n63 n42 n308
  let n40 : ¬ e40 x := fun p40 => c243 h p40 p303
  let n141 : ¬ e141 x := fun p141 => c1549 h p141 p303
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  let p173 : e173 x := Classical.byContradiction fun n173 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let n153 : ¬ e153 x := fun p153 => c4724 h p153 n175 n40 n121 n123 n307 n177 n64 n43 n137 n135 n309 n157 n76 n75 n63 n42 n308
  c4716 h p173 n153 n235 n64 n240 n43 n159 n151 n135 n239 n158 n157 n78 n76 n75 n73 n70 n55 n54 n52 n42 n79

theorem c4736 {x : ℕ → ℤ} (h : OddEvenBad x) : e177 x → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → e117 x → (¬ e42 x) → (¬ e79 x) → False :=
  fun p177 n240 n43 n159 n39 n135 p117 n42 n79 =>
  let n40 : ¬ e40 x := fun p40 => c235 h p40 p177
  let n136 : ¬ e136 x := fun p136 => c1438 h p136 p177
  let n141 : ¬ e141 x := fun p141 => c1524 h p141 p177
  let n143 : ¬ e143 x := fun p143 => c1573 h p143 p177
  let n144 : ¬ e144 x := fun p144 => c1592 h p144 p177
  let n160 : ¬ e160 x := fun p160 => c1778 h p160 p177
  let n228 : ¬ e228 x := fun p228 => c1901 h p177 p228
  let n232 : ¬ e232 x := fun p232 => c1902 h p177 p232
  c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79

theorem c4737 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e43 x) → (¬ e151 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n64 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n177 : ¬ e177 x := fun p177 => c4736 h p177 n240 n43 n159 n39 n135 p117 n42 n79
  let n235 : ¬ e235 x := fun p235 => c4725 h p235 n240 n159 n137 p117 n79
  let n121 : ¬ e121 x := fun p121 => c4730 h p121 n64 n235 n240 n43 n159 n151 n39 n135 p117 n42 n79
  let n307 : ¬ e307 x := fun p307 => c4731 h p307 n64 n235 n240 n159 n151 n39 n135 p117 n63 n42 n79
  let n123 : ¬ e123 x := fun p123 => c4734 h p123 n64 n240 n43 n159 n151 n39 n137 n135 p117 n63 n42 n79
  c4735 h n177 n123 n307 n121 n64 n43 n151 n137 n135 n309 p117 n63 n42 n308

theorem c4739 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → (¬ e59 x) → (¬ e53 x) → (¬ e62 x) → (¬ e50 x) → (¬ e49 x) → (¬ e48 x) → (¬ e46 x) → (¬ e45 x) → (¬ e44 x) → (¬ e40 x) → (¬ e43 x) → (¬ e39 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e61 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e42 x) → (¬ e79 x) → False :=
  fun n77 n59 n53 n62 n50 n49 n48 n46 n45 n44 n40 n43 n39 n80 n78 n76 n75 n61 n60 n58 n57 n56 n55 n54 n52 n42 n79 =>
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p47 : e47 x := Classical.byContradiction fun n47 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  c247 h p41 p47

theorem c4740 {x : ℕ → ℤ} (h : OddEvenBad x) : e228 x → e154 x → (¬ e141 x) → (¬ e160 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → (¬ e158 x) → (¬ e157 x) → (¬ e78 x) → (¬ e75 x) → (¬ e54 x) → (¬ e42 x) → False :=
  fun p228 p154 n141 n160 n159 n39 n135 n158 n157 n78 n75 n54 n42 =>
  let n144 : ¬ e144 x := fun p144 => c1586 h p144 p154
  let n143 : ¬ e143 x := fun p143 => c1565 h p143 p154
  let n142 : ¬ e142 x := fun p142 => c1555 h p142 p154
  let n134 : ¬ e134 x := fun p134 => c1371 h p134 p228
  let n136 : ¬ e136 x := fun p136 => c1440 h p136 p228
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4741 {x : ℕ → ℤ} (h : OddEvenBad x) : e154 x → (¬ e141 x) → (¬ e160 x) → e77 x → (¬ e40 x) → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → e117 x → (¬ e42 x) → (¬ e79 x) → False :=
  fun p154 n141 n160 p77 n40 n240 n43 n159 n39 n135 p117 n42 n79 =>
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n143 : ¬ e143 x := fun p143 => c1565 h p143 p154
  let n144 : ¬ e144 x := fun p144 => c1586 h p144 p154
  let n232 : ¬ e232 x := fun p232 => c1720 h p154 p232
  let n228 : ¬ e228 x := fun p228 => c4740 h p228 p154 n141 n160 n159 n39 n135 n158 n157 n78 n75 n54 n42
  let p136 : e136 x := Classical.byContradiction fun n136 => c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  c2607 h p77 p136 p231

theorem c4742 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e304 x) → (¬ e160 x) → (¬ e316 x) → (¬ e173 x) → (¬ e155 x) → (¬ e175 x) → (¬ e153 x) → (¬ e307 x) → e64 x → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e151 x) → (¬ e39 x) → (¬ e135 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n141 n304 n160 n316 n173 n155 n175 n153 n307 p64 n240 n43 n159 n151 n39 n135 p117 n63 n42 n308 =>
  let n53 : ¬ e53 x := fun p53 => c2498 h p53 p64 p117
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n56 : ¬ e56 x := fun p56 => c483 h p56 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n80 : ¬ e80 x := fun p80 => c746 h p80 p117
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n59 : ¬ e59 x := fun p59 => c2501 h p59 p64 p117
  let p77 : e77 x := Classical.byContradiction fun n77 => c4739 h n77 n59 n53 n62 n50 n49 n48 n46 n45 n44 n40 n43 n39 n80 n78 n76 n75 n61 n60 n58 n57 n56 n55 n54 n52 n42 n79
  let n71 : ¬ e71 x := fun p71 => c636 h p71 p77
  let n303 : ¬ e303 x := fun p303 => c3004 h p303 n71 n53 p117
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n154 : ¬ e154 x := fun p154 => c4741 h p154 n141 n160 p77 n40 n240 n43 n159 n39 n135 p117 n42 n79
  let p127 : e127 x := Classical.byContradiction fun n127 => c4127 h n154 n304 n316 n127 n307 n173 n175 n158 n75 n155 n159 p64 n151 n157 n135 n303 n308 n153 n63
  let n136 : ¬ e136 x := fun p136 => c1276 h p127 p136
  let n143 : ¬ e143 x := fun p143 => c1279 h p127 p143
  let n144 : ¬ e144 x := fun p144 => c1280 h p127 p144
  let n228 : ¬ e228 x := fun p228 => c1290 h p127 p228
  let n232 : ¬ e232 x := fun p232 => c1292 h p127 p232
  c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79

theorem c4743 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → (¬ e160 x) → e64 x → (¬ e240 x) → (¬ e159 x) → (¬ e137 x) → e117 x → (¬ e79 x) → False :=
  fun p141 n160 p64 n240 n159 n137 p117 n79 =>
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n138 : ¬ e138 x := fun p138 => c1466 h p138 p141
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n146 : ¬ e146 x := fun p146 => c1510 h p141 p146
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n148 : ¬ e148 x := fun p148 => c1512 h p141 p148
  let n229 : ¬ e229 x := fun p229 => c1532 h p141 p229
  let n233 : ¬ e233 x := fun p233 => c1533 h p141 p233
  let n234 : ¬ e234 x := fun p234 => c1534 h p141 p234
  let p140 : e140 x := Classical.byContradiction fun n140 => c3625 h n146 n138 n147 n158 n140 n60 n137 n48 n57 n145 n148 n75 n157 n45 n78 n159 n160
  let p230 : e230 x := Classical.byContradiction fun n230 => c3860 h p64 n157 n239 n240 n234 n233 n230 n229 n159 n147 n145 n79 n137 n49 n76 n46
  c1508 h p140 p230

theorem c4744 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e160 x) → (¬ e173 x) → (¬ e155 x) → (¬ e175 x) → (¬ e153 x) → (¬ e121 x) → (¬ e307 x) → (¬ e123 x) → (¬ e43 x) → (¬ e151 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n160 n173 n155 n175 n153 n121 n307 n123 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n177 : ¬ e177 x := fun p177 => c4736 h p177 n240 n43 n159 n39 n135 p117 n42 n79
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n56 : ¬ e56 x := fun p56 => c483 h p56 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n80 : ¬ e80 x := fun p80 => c746 h p80 p117
  let p64 : e64 x := Classical.byContradiction fun n64 => c4737 h n64 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n53 : ¬ e53 x := fun p53 => c2498 h p53 p64 p117
  let n59 : ¬ e59 x := fun p59 => c2501 h p59 p64 p117
  let p77 : e77 x := Classical.byContradiction fun n77 => c4739 h n77 n59 n53 n62 n50 n49 n48 n46 n45 n44 n40 n43 n39 n80 n78 n76 n75 n61 n60 n58 n57 n56 n55 n54 n52 n42 n79
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n141 : ¬ e141 x := fun p141 => c4743 h p141 n160 p64 n240 n159 n137 p117 n79
  let n154 : ¬ e154 x := fun p154 => c4741 h p154 n141 n160 p77 n40 n240 n43 n159 n39 n135 p117 n42 n79
  let p304 : e304 x := Classical.byContradiction fun n304 => c4742 h n141 n304 n160 n316 n173 n155 n175 n153 n307 p64 n240 n43 n159 n151 n39 n135 p117 n63 n42 n308
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n152 : ¬ e152 x := fun p152 => c1691 h p152 p179
  let n156 : ¬ e156 x := fun p156 => c1746 h p156 p179
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c4745 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e155 x) → (¬ e175 x) → (¬ e153 x) → (¬ e121 x) → (¬ e307 x) → (¬ e123 x) → (¬ e43 x) → (¬ e151 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n173 n155 n175 n153 n121 n307 n123 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308 =>
  let p64 : e64 x := Classical.byContradiction fun n64 => c4737 h n64 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n53 : ¬ e53 x := fun p53 => c2498 h p53 p64 p117
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n56 : ¬ e56 x := fun p56 => c483 h p56 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n80 : ¬ e80 x := fun p80 => c746 h p80 p117
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n59 : ¬ e59 x := fun p59 => c2501 h p59 p64 p117
  let p77 : e77 x := Classical.byContradiction fun n77 => c4739 h n77 n59 n53 n62 n50 n49 n48 n46 n45 n44 n40 n43 n39 n80 n78 n76 n75 n61 n60 n58 n57 n56 n55 n54 n52 n42 n79
  let n71 : ¬ e71 x := fun p71 => c636 h p71 p77
  let n303 : ¬ e303 x := fun p303 => c3004 h p303 n71 n53 p117
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n177 : ¬ e177 x := fun p177 => c4736 h p177 n240 n43 n159 n39 n135 p117 n42 n79
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let p160 : e160 x := Classical.byContradiction fun n160 => c4744 h n160 n173 n155 n175 n153 n121 n307 n123 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n125 : ¬ e125 x := fun p125 => c1256 h p125 p160
  let n127 : ¬ e127 x := fun p127 => c1286 h p127 p160
  let n165 : ¬ e165 x := fun p165 => c1774 h p160 p165
  let n167 : ¬ e167 x := fun p167 => c1775 h p160 p167
  let n179 : ¬ e179 x := fun p179 => c1779 h p160 p179
  let n191 : ¬ e191 x := fun p191 => c1781 h p160 p191
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4746 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e40 x) → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → e117 x → (¬ e42 x) → (¬ e79 x) → False :=
  fun p173 n40 n240 n43 n159 n39 n135 p117 n42 n79 =>
  let n136 : ¬ e136 x := fun p136 => c1436 h p136 p173
  let n141 : ¬ e141 x := fun p141 => c1522 h p141 p173
  let n143 : ¬ e143 x := fun p143 => c1571 h p143 p173
  let n144 : ¬ e144 x := fun p144 => c1590 h p144 p173
  let n160 : ¬ e160 x := fun p160 => c1776 h p160 p173
  let n228 : ¬ e228 x := fun p228 => c1851 h p173 p228
  let n232 : ¬ e232 x := fun p232 => c1852 h p173 p232
  c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79

theorem c4747 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e153 x) → (¬ e121 x) → (¬ e307 x) → (¬ e123 x) → (¬ e43 x) → (¬ e151 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n175 n153 n121 n307 n123 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p64 : e64 x := Classical.byContradiction fun n64 => c4737 h n64 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n173 : ¬ e173 x := fun p173 => c4746 h p173 n40 n240 n43 n159 n39 n135 p117 n42 n79
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n177 : ¬ e177 x := fun p177 => c4736 h p177 n240 n43 n159 n39 n135 p117 n42 n79
  let n155 : ¬ e155 x := fun p155 => c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308
  c4745 h n173 n155 n175 n153 n121 n307 n123 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308

theorem c4748 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → e64 x → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → e117 x → (¬ e42 x) → (¬ e79 x) → False :=
  fun p175 p64 n240 n43 n159 n39 n137 n135 p117 n42 n79 =>
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n136 : ¬ e136 x := fun p136 => c1437 h p136 p175
  let n143 : ¬ e143 x := fun p143 => c1572 h p143 p175
  let n144 : ¬ e144 x := fun p144 => c1591 h p144 p175
  let n160 : ¬ e160 x := fun p160 => c1777 h p160 p175
  let n228 : ¬ e228 x := fun p228 => c1873 h p175 p228
  let n232 : ¬ e232 x := fun p232 => c1874 h p175 p232
  let n141 : ¬ e141 x := fun p141 => c4743 h p141 n160 p64 n240 n159 n137 p117 n79
  c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79

theorem c4749 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e228 x) → e153 x → e77 x → (¬ e40 x) → (¬ e240 x) → (¬ e43 x) → (¬ e159 x) → (¬ e39 x) → (¬ e135 x) → e117 x → (¬ e42 x) → (¬ e79 x) → False :=
  fun n228 p153 p77 n40 n240 n43 n159 n39 n135 p117 n42 n79 =>
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let p136 : e136 x := Classical.byContradiction fun n136 => c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  c2607 h p77 p136 p231

theorem c4750 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e307 x) → (¬ e123 x) → (¬ e43 x) → (¬ e151 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n121 n307 n123 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p64 : e64 x := Classical.byContradiction fun n64 => c4737 h n64 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n175 : ¬ e175 x := fun p175 => c4748 h p175 p64 n240 n43 n159 n39 n137 n135 p117 n42 n79
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n173 : ¬ e173 x := fun p173 => c4746 h p173 n40 n240 n43 n159 n39 n135 p117 n42 n79
  let n53 : ¬ e53 x := fun p53 => c2498 h p53 p64 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n56 : ¬ e56 x := fun p56 => c483 h p56 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n80 : ¬ e80 x := fun p80 => c746 h p80 p117
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n59 : ¬ e59 x := fun p59 => c2501 h p59 p64 p117
  let p77 : e77 x := Classical.byContradiction fun n77 => c4739 h n77 n59 n53 n62 n50 n49 n48 n46 n45 n44 n40 n43 n39 n80 n78 n76 n75 n61 n60 n58 n57 n56 n55 n54 n52 n42 n79
  let n71 : ¬ e71 x := fun p71 => c636 h p71 p77
  let n303 : ¬ e303 x := fun p303 => c3004 h p303 n71 n53 p117
  let n190 : ¬ e190 x := fun p190 => c562 h p64 p190
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n177 : ¬ e177 x := fun p177 => c4736 h p177 n240 n43 n159 n39 n135 p117 n42 n79
  let n197 : ¬ e197 x := fun p197 => c1140 h p117 p197
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let p153 : e153 x := Classical.byContradiction fun n153 => c4747 h n175 n153 n121 n307 n123 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n194 : ¬ e194 x := fun p194 => c1700 h p153 p194
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let p228 : e228 x := Classical.byContradiction fun n228 => c4749 h n228 p153 p77 n40 n240 n43 n159 n39 n135 p117 n42 n79
  let p304 : e304 x := Classical.byContradiction fun n304 => c4451 h p228 n123 n304 n173 n309 n175 n307 n137 p153 n303 n121 n151 n135 n308
  let n199 : ¬ e199 x := fun p199 => c2706 h p153 p199 p304
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n192 : ¬ e192 x := fun p192 => c1916 h p179 p192
  let n195 : ¬ e195 x := fun p195 => c1917 h p179 p195
  let n196 : ¬ e196 x := fun p196 => c1918 h p179 p196
  let n200 : ¬ e200 x := fun p200 => c1920 h p179 p200
  c35 h n63 n189 n190 n66 n191 n192 n69 n193 n194 n72 n195 n196 n75 n197 n198 n78 n199 n200

theorem c4751 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e71 x) → (¬ e30 x) → (¬ e53 x) → e64 x → (¬ e39 x) → (¬ e109 x) → (¬ e74 x) → (¬ e73 x) → (¬ e72 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e63 x) → (¬ e42 x) → False :=
  fun p121 n71 n30 n53 p64 n39 n109 n74 n73 n72 n70 n69 n56 n55 n54 n52 n63 n42 =>
  let n110 : ¬ e110 x := fun p110 => c558 h p64 p110
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n27 : ¬ e27 x := fun p27 => c113 h p27 p121
  let n28 : ¬ e28 x := fun p28 => c124 h p28 p121
  let n31 : ¬ e31 x := fun p31 => c150 h p31 p121
  let n32 : ¬ e32 x := fun p32 => c155 h p32 p121
  let n85 : ¬ e85 x := fun p85 => c771 h p85 p121
  let n87 : ¬ e87 x := fun p87 => c777 h p87 p121
  let n88 : ¬ e88 x := fun p88 => c779 h p88 p121
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  let n96 : ¬ e96 x := fun p96 => c882 h p96 p121
  let n111 : ¬ e111 x := fun p111 => c1046 h p111 p121
  let n112 : ¬ e112 x := fun p112 => c1076 h p112 p121
  let n94 : ¬ e94 x := fun p94 => c2523 h p64 p94 p121
  let p29 : e29 x := Classical.byContradiction fun n29 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let p86 : e86 x := Classical.byContradiction fun n86 => c15 h n27 n85 n86 n30 n87 n88 n39 n93 n94 n42 n95 n96 n63 n109 n110 n66 n111 n112
  c130 h p29 p86

theorem c4752 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e121 x) → (¬ e43 x) → (¬ e151 x) → (¬ e39 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → e117 x → (¬ e63 x) → (¬ e42 x) → (¬ e308 x) → False :=
  fun n123 n121 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p64 : e64 x := Classical.byContradiction fun n64 => c4737 h n64 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n175 : ¬ e175 x := fun p175 => c4748 h p175 p64 n240 n43 n159 n39 n137 n135 p117 n42 n79
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n173 : ¬ e173 x := fun p173 => c4746 h p173 n40 n240 n43 n159 n39 n135 p117 n42 n79
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n56 : ¬ e56 x := fun p56 => c483 h p56 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n58 : ¬ e58 x := fun p58 => c505 h p58 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n61 : ¬ e61 x := fun p61 => c529 h p61 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n78 : ¬ e78 x := fun p78 => c708 h p78 p117
  let n80 : ¬ e80 x := fun p80 => c746 h p80 p117
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n53 : ¬ e53 x := fun p53 => c2498 h p53 p64 p117
  let n59 : ¬ e59 x := fun p59 => c2501 h p59 p64 p117
  let p77 : e77 x := Classical.byContradiction fun n77 => c4739 h n77 n59 n53 n62 n50 n49 n48 n46 n45 n44 n40 n43 n39 n80 n78 n76 n75 n61 n60 n58 n57 n56 n55 n54 n52 n42 n79
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n177 : ¬ e177 x := fun p177 => c4736 h p177 n240 n43 n159 n39 n135 p117 n42 n79
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n155 : ¬ e155 x := fun p155 => c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308
  let p307 : e307 x := Classical.byContradiction fun n307 => c4750 h n121 n307 n123 n43 n151 n39 n137 n135 n309 p117 n63 n42 n308
  let n134 : ¬ e134 x := fun p134 => c1372 h p134 p307
  let n136 : ¬ e136 x := fun p136 => c1441 h p136 p307
  let n141 : ¬ e141 x := fun p141 => c1550 h p141 p307
  let n142 : ¬ e142 x := fun p142 => c1560 h p142 p307
  let n143 : ¬ e143 x := fun p143 => c1579 h p143 p307
  let n152 : ¬ e152 x := fun p152 => c1694 h p152 p307
  let n156 : ¬ e156 x := fun p156 => c1750 h p156 p307
  let n160 : ¬ e160 x := fun p160 => c1783 h p160 p307
  let n154 : ¬ e154 x := fun p154 => c4741 h p154 n141 n160 p77 n40 n240 n43 n159 n39 n135 p117 n42 n79
  let p144 : e144 x := Classical.byContradiction fun n144 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let p153 : e153 x := Classical.byContradiction fun n153 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  c1585 h p144 p153

theorem c4754 {x : ℕ → ℤ} (h : OddEvenBad x) : e137 x → (¬ e135 x) → e117 x → (¬ e42 x) → (¬ e79 x) → False :=
  fun p137 n135 p117 n42 n79 =>
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n40 : ¬ e40 x := fun p40 => c231 h p40 p137
  let n43 : ¬ e43 x := fun p43 => c314 h p43 p137
  let n136 : ¬ e136 x := fun p136 => c1433 h p136 p137
  let n141 : ¬ e141 x := fun p141 => c1442 h p137 p141
  let n143 : ¬ e143 x := fun p143 => c1443 h p137 p143
  let n144 : ¬ e144 x := fun p144 => c1444 h p137 p144
  let n159 : ¬ e159 x := fun p159 => c1450 h p137 p159
  let n160 : ¬ e160 x := fun p160 => c1451 h p137 p160
  let n228 : ¬ e228 x := fun p228 => c1455 h p137 p228
  let n232 : ¬ e232 x := fun p232 => c1456 h p137 p232
  let n240 : ¬ e240 x := fun p240 => c1460 h p137 p240
  c4733 h n40 n144 n141 n232 n228 n160 n143 n136 n240 n43 n159 n39 n135 p117 n42 n79

theorem c4765 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e123 x) → (¬ e76 x) → (¬ e175 x) → e39 x → (¬ e157 x) → (¬ e64 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n153 n123 n76 n175 p39 n157 n64 n151 n63 n137 n135 n309 n117 n308 =>
  let n303 : ¬ e303 x := fun p303 => c207 h p39 p303
  let n307 : ¬ e307 x := fun p307 => c208 h p39 p307
  let n189 : ¬ e189 x := fun p189 => c199 h p39 p189
  let n127 : ¬ e127 x := fun p127 => c4699 h p127 p39 n63
  let n121 : ¬ e121 x := fun p121 => c190 h p39 p121
  let n177 : ¬ e177 x := fun p177 => c198 h p39 p177
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n125 : ¬ e125 x := fun p125 => c191 h p39 p125
  let n315 : ¬ e315 x := fun p315 => c210 h p39 p315
  let n165 : ¬ e165 x := fun p165 => c196 h p39 p165
  let n304 : ¬ e304 x := fun p304 => c4235 h p304 n123 p39 n307 n175 n309 n137 n135 n308
  let n72 : ¬ e72 x := fun p72 => c4059 h p72 n127 n304 n316 n315 n307 n189 n173 n165 n125 n175 n151 n135 n303 n308
  let n155 : ¬ e155 x := fun p155 => c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308
  let n235 : ¬ e235 x := fun p235 => c205 h p39 p235
  let n150 : ¬ e150 x := fun p150 => c195 h p39 p150
  let n109 : ¬ e109 x := fun p109 => c188 h p39 p109
  let n66 : ¬ e66 x := fun p66 => c181 h p39 p66
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p239 : e239 x := Classical.byContradiction fun n239 => c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n69 : ¬ e69 x := fun p69 => c619 h p69 p239
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n114 : ¬ e114 x := fun p114 => c1109 h p114 p239
  let n118 : ¬ e118 x := fun p118 => c1145 h p118 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  let n191 : ¬ e191 x := fun p191 => c4371 h p191 n155 p239 n159 n75 n150 n66 n151 n157 n153 n63
  let p119 : e119 x := Classical.byContradiction fun n119 => c4614 h n175 n119 n151 n114 p39 n177 n309 n153 n135 n109 n123 n158 n118 n78 n75 n72 n69 n157 n117 n63 n308
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c1157 h p119 p167

theorem c4784 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → e157 x → (¬ e42 x) → (¬ e117 x) → False :=
  fun p303 p157 n42 n117 =>
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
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
  let n27 : ¬ e27 x := fun p27 => c114 h p27 p303
  let n32 : ¬ e32 x := fun p32 => c156 h p32 p303
  let n119 : ¬ e119 x := fun p119 => c1164 h p119 p303
  c4420 h p303 n119 n53 n120 n104 n103 n101 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n32 n27 n117 n42

theorem c4786 {x : ℕ → ℤ} (h : OddEvenBad x) : e119 x → (¬ e177 x) → (¬ e303 x) → (¬ e315 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun p119 n177 n303 n315 n151 n137 n135 n309 n308 =>
  let n121 : ¬ e121 x := fun p121 => c1146 h p119 p121
  let n123 : ¬ e123 x := fun p123 => c1147 h p119 p123
  let n125 : ¬ e125 x := fun p125 => c1148 h p119 p125
  let n127 : ¬ e127 x := fun p127 => c1149 h p119 p127
  let n165 : ¬ e165 x := fun p165 => c1156 h p119 p165
  let n167 : ¬ e167 x := fun p167 => c1157 h p119 p167
  let n173 : ¬ e173 x := fun p173 => c1158 h p119 p173
  let n175 : ¬ e175 x := fun p175 => c1159 h p119 p175
  let n179 : ¬ e179 x := fun p179 => c1161 h p119 p179
  let n189 : ¬ e189 x := fun p189 => c1162 h p119 p189
  let n191 : ¬ e191 x := fun p191 => c1163 h p119 p191
  let n307 : ¬ e307 x := fun p307 => c1165 h p119 p307
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4790 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e153 x) → (¬ e175 x) → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → (¬ e30 x) → e64 x → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e42 x) → (¬ e135 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun p303 n153 n175 n75 n76 n157 n30 p64 n159 n151 n63 n42 n135 n117 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n27 : ¬ e27 x := fun p27 => c114 h p27 p303
  let n32 : ¬ e32 x := fun p32 => c156 h p32 p303
  let n41 : ¬ e41 x := fun p41 => c267 h p41 p303
  let n119 : ¬ e119 x := fun p119 => c1164 h p119 p303
  c4309 h p303 n175 n159 n119 n30 p64 n75 n41 n151 n135 n79 n157 n32 n27 n308 n76 n117 n153 n63 n42

theorem c4792 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → (¬ e240 x) → (¬ e78 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e46 x) → (¬ e40 x) → (¬ e39 x) → (¬ e43 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun p153 n75 n76 n157 n240 n78 n55 n54 n52 n46 n40 n39 n43 n159 n151 n63 n42 n137 n135 n117 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let p173 : e173 x := Classical.byContradiction fun n173 => c4517 h n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let p41 : e41 x := Classical.byContradiction fun n41 => c4508 h n43 n41 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n136 : ¬ e136 x := fun p136 => c1436 h p136 p173
  let n228 : ¬ e228 x := fun p228 => c1851 h p173 p228
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4793 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e153 x) → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → e64 x → (¬ e43 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e42 x) → (¬ e117 x) → (¬ e79 x) → False :=
  fun p175 n153 n75 n76 n157 p64 n43 n159 n151 n63 n42 n117 n79 =>
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n115 : ¬ e115 x := fun p115 => c1126 h p115 p175
  let n119 : ¬ e119 x := fun p119 => c1159 h p119 p175
  let n152 : ¬ e152 x := fun p152 => c1690 h p152 p175
  let n155 : ¬ e155 x := fun p155 => c1729 h p155 p175
  let n156 : ¬ e156 x := fun p156 => c1745 h p156 p175
  let n160 : ¬ e160 x := fun p160 => c1777 h p160 p175
  let n276 : ¬ e276 x := fun p276 => c1881 h p175 p276
  let n278 : ¬ e278 x := fun p278 => c1882 h p175 p278
  let n280 : ¬ e280 x := fun p280 => c1883 h p175 p280
  let n41 : ¬ e41 x := fun p41 => c4045 h p64 n75 n157 n280 n278 n276 n160 n159 n156 n155 n152 n151 n119 n115 n111 n79 p41 n76 n117 n153 n46 n63
  let n154 : ¬ e154 x := fun p154 => c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153
  c4163 h n75 n154 n160 n159 n156 n155 n152 n150 n80 n78 n72 n69 n66 n56 n55 n54 n52 n44 n40 n39 n79 n151 n157 n41 n43 n76 n153 n63 n42

theorem c4795 {x : ℕ → ℤ} (h : OddEvenBad x) : e119 x → (¬ e315 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun p119 n315 n151 n137 n135 n309 n308 =>
  let n177 : ¬ e177 x := fun p177 => c1160 h p119 p177
  let n303 : ¬ e303 x := fun p303 => c1164 h p119 p303
  c4786 h p119 n177 n303 n315 n151 n137 n135 n309 n308

theorem c4801 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → (¬ e102 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e75 x) → (¬ e69 x) → (¬ e30 x) → (¬ e95 x) → e151 x → (¬ e54 x) → (¬ e39 x) → (¬ e42 x) → (¬ e117 x) → False :=
  fun p44 n102 n113 n104 n103 n101 n75 n69 n30 n95 p151 n54 n39 n42 n117 =>
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n85 : ¬ e85 x := fun p85 => c331 h p44 p85
  let n86 : ¬ e86 x := fun p86 => c332 h p44 p86
  let n87 : ¬ e87 x := fun p87 => c333 h p44 p87
  let n88 : ¬ e88 x := fun p88 => c334 h p44 p88
  let n93 : ¬ e93 x := fun p93 => c335 h p44 p93
  let n94 : ¬ e94 x := fun p94 => c336 h p44 p94
  let n96 : ¬ e96 x := fun p96 => c338 h p44 p96
  let n27 : ¬ e27 x := fun p27 => c2409 h p27 p44 p151
  let p114 : e114 x := Classical.byContradiction fun n114 => c3025 h n88 n114 n27 n30 n86 n116 n85 n87 n54 n101 n102 n69 n103 n104 n72 n113 n115
  let p118 : e118 x := Classical.byContradiction fun n118 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c1104 h p114 p118

theorem c4802 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e46 x) → (¬ e59 x) → (¬ e77 x) → (¬ e76 x) → (¬ e75 x) → (¬ e62 x) → (¬ e61 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e80 x) → (¬ e78 x) → e63 x → (¬ e79 x) → False :=
  fun p41 n46 n59 n77 n76 n75 n62 n61 n60 n58 n57 n80 n78 p63 n79 =>
  let n48 : ¬ e48 x := fun p48 => c380 h p48 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n49 : ¬ e49 x := fun p49 => c249 h p41 p49
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c4803 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e46 x) → (¬ e44 x) → (¬ e59 x) → (¬ e77 x) → (¬ e53 x) → (¬ e76 x) → (¬ e75 x) → (¬ e62 x) → (¬ e61 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e56 x) → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e80 x) → (¬ e78 x) → e63 x → (¬ e42 x) → (¬ e79 x) → False :=
  fun n46 n44 n59 n77 n53 n76 n75 n62 n61 n60 n58 n57 n56 n55 n52 n43 n80 n78 p63 n42 n79 =>
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n48 : ¬ e48 x := fun p48 => c380 h p48 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n39 : ¬ e39 x := fun p39 => c178 h p39 p63
  let n41 : ¬ e41 x := fun p41 => c4802 h p41 n46 n59 n77 n76 n75 n62 n61 n60 n58 n57 n80 n78 p63 n79
  let p40 : e40 x := Classical.byContradiction fun n40 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n47 : ¬ e47 x := fun p47 => c213 h p40 p47
  let n49 : ¬ e49 x := fun p49 => c214 h p40 p49
  let n50 : ¬ e50 x := fun p50 => c215 h p40 p50
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c4805 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e41 x) → (¬ e127 x) → (¬ e80 x) → (¬ e77 x) → (¬ e56 x) → (¬ e53 x) → (¬ e303 x) → (¬ e52 x) → (¬ e55 x) → (¬ e40 x) → (¬ e307 x) → (¬ e78 x) → (¬ e175 x) → (¬ e123 x) → (¬ e75 x) → (¬ e76 x) → (¬ e43 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e64 x) → (¬ e54 x) → (¬ e39 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun n41 n127 n80 n77 n56 n53 n303 n52 n55 n40 n307 n78 n175 n123 n75 n76 n43 n151 n315 n189 n64 n54 n39 n42 n137 n135 n309 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n304 : ¬ e304 x := fun p304 => c4415 h n123 p304 n307 n43 n309 n175 n137 n41 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n42
  let n121 : ¬ e121 x := fun p121 => c4412 h p121 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n173 : ¬ e173 x := fun p173 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let p316 : e316 x := Classical.byContradiction fun n316 => c4706 h n53 n41 n127 n189 n304 n316 n173 n77 n175 n40 n307 n303 n64 n315 n43 n151 n39 n135 n80 n78 n76 n75 n56 n55 n54 n52 n42 n308
  c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308

theorem c4806 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e120 x) → (¬ e125 x) → (¬ e95 x) → (¬ e94 x) → (¬ e73 x) → (¬ e127 x) → (¬ e115 x) → e239 x → (¬ e78 x) → (¬ e153 x) → (¬ e76 x) → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e215 x) → (¬ e109 x) → (¬ e64 x) → (¬ e39 x) → (¬ e42 x) → (¬ e135 x) → (¬ e117 x) → (¬ e79 x) → False :=
  fun p191 n120 n125 n95 n94 n73 n127 n115 p239 n78 n153 n76 n157 n119 n159 n151 n215 n109 n64 n39 n42 n135 n117 n79 =>
  let n220 : ¬ e220 x := fun p220 => c2103 h p220 p239
  let n219 : ¬ e219 x := fun p219 => c2101 h p219 p239
  let n217 : ¬ e217 x := fun p217 => c2100 h p217 p239
  let n113 : ¬ e113 x := fun p113 => c1101 h p113 p239
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n111 : ¬ e111 x := fun p111 => c1067 h p111 p191
  let n216 : ¬ e216 x := fun p216 => c2034 h p191 p216
  let n70 : ¬ e70 x := fun p70 => c4266 h p191 p70 n159 n115 n111 n119 n151 n157 n117 n153
  let p218 : e218 x := Classical.byContradiction fun n218 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let n93 : ¬ e93 x := fun p93 => c813 h p93 p218
  let p96 : e96 x := Classical.byContradiction fun n96 => c3055 h p239 n117 n120 n119 n103 n101 n96 n95 n78 n42 n39 n93 n102 n104 n94
  c4632 h p96 n93 n95 p191 n125 n127 n151 n135 n109

theorem c4807 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e134 x) → (¬ e158 x) → (¬ e142 x) → (¬ e141 x) → (¬ e78 x) → (¬ e75 x) → (¬ e157 x) → (¬ e159 x) → (¬ e54 x) → (¬ e39 x) → (¬ e42 x) → (¬ e135 x) → False :=
  fun p167 n134 n158 n142 n141 n78 n75 n157 n159 n54 n39 n42 n135 =>
  let n136 : ¬ e136 x := fun p136 => c1435 h p136 p167
  let n143 : ¬ e143 x := fun p143 => c1570 h p143 p167
  let n144 : ¬ e144 x := fun p144 => c1589 h p144 p167
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4810 {x : ℕ → ℤ} (h : OddEvenBad x) : e173 x → (¬ e94 x) → e239 x → (¬ e78 x) → (¬ e119 x) → (¬ e39 x) → (¬ e42 x) → (¬ e117 x) → False :=
  fun p173 n94 p239 n78 n119 n39 n42 n117 =>
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n93 : ¬ e93 x := fun p93 => c807 h p93 p173
  let n95 : ¬ e95 x := fun p95 => c863 h p95 p173
  let n96 : ¬ e96 x := fun p96 => c892 h p96 p173
  let n120 : ¬ e120 x := fun p120 => c1181 h p120 p173
  c3055 h p239 n117 n120 n119 n103 n101 n96 n95 n78 n42 n39 n93 n102 n104 n94

theorem c4813 {x : ℕ → ℤ} (h : OddEvenBad x) : e177 x → (¬ e78 x) → (¬ e153 x) → (¬ e46 x) → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → (¬ e119 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → (¬ e64 x) → (¬ e54 x) → (¬ e39 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e117 x) → (¬ e79 x) → False :=
  fun p177 n78 n153 n46 n75 n76 n157 n119 n240 n159 n151 n64 n54 n39 n42 n137 n135 n117 n79 =>
  let n73 : ¬ e73 x := fun p73 => c671 h p73 p177
  let n95 : ¬ e95 x := fun p95 => c866 h p95 p177
  let n111 : ¬ e111 x := fun p111 => c1065 h p111 p177
  let n115 : ¬ e115 x := fun p115 => c1127 h p115 p177
  let n136 : ¬ e136 x := fun p136 => c1438 h p136 p177
  let n141 : ¬ e141 x := fun p141 => c1524 h p141 p177
  let n143 : ¬ e143 x := fun p143 => c1573 h p143 p177
  let n144 : ¬ e144 x := fun p144 => c1592 h p144 p177
  let n155 : ¬ e155 x := fun p155 => c1730 h p155 p177
  let n160 : ¬ e160 x := fun p160 => c1778 h p160 p177
  let n236 : ¬ e236 x := fun p236 => c1903 h p177 p236
  let n238 : ¬ e238 x := fun p238 => c1904 h p177 p238
  let n276 : ¬ e276 x := fun p276 => c1908 h p177 p276
  let n70 : ¬ e70 x := fun p70 => c3883 h p177 n111 n276 p70 n115 n119 n155 n159 n151 n157 n117 n153
  let p239 : e239 x := Classical.byContradiction fun n239 => c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46
  let n142 : ¬ e142 x := fun p142 => c1558 h p142 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  let p94 : e94 x := Classical.byContradiction fun n94 => c4019 h p177 p239 n119 n95 n94 n39 n117 n42
  let p134 : e134 x := Classical.byContradiction fun n134 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  c828 h p94 p134

theorem c4815 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e177 x) → (¬ e153 x) → (¬ e175 x) → (¬ e123 x) → (¬ e46 x) → (¬ e76 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e109 x) → (¬ e64 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n239 n177 n153 n175 n123 n46 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308 =>
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n173 : ¬ e173 x := fun p173 => c4330 h p173 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46
  let p235 : e235 x := Classical.byContradiction fun n235 => c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n49 : ¬ e49 x := fun p49 => c395 h p49 p235
  c3833 h p235 n157 n239 n240 n159 n79 n137 n49 n76 n46

theorem c4816 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e316 x) → (¬ e304 x) → (¬ e127 x) → (¬ e173 x) → (¬ e165 x) → (¬ e125 x) → (¬ e94 x) → (¬ e93 x) → e239 x → (¬ e307 x) → (¬ e175 x) → (¬ e119 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e39 x) → (¬ e42 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun n95 n316 n304 n127 n173 n165 n125 n94 n93 p239 n307 n175 n119 n151 n315 n189 n109 n39 n42 n135 n308 =>
  let n303 : ¬ e303 x := fun p303 => c4270 h p239 p303
  let n120 : ¬ e120 x := fun p120 => c4241 h p120 n189 n165 n125 n316 n173 n304 n127 n307 n315 n303 n175 n151 n135 n308
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let p96 : e96 x := Classical.byContradiction fun n96 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  let n167 : ¬ e167 x := fun p167 => c891 h p96 p167
  let n191 : ¬ e191 x := fun p191 => c4632 h p96 n93 n95 p191 n125 n127 n151 n135 n109
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4819 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e127 x) → (¬ e41 x) → (¬ e121 x) → (¬ e40 x) → (¬ e307 x) → e153 x → (¬ e175 x) → (¬ e123 x) → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → (¬ e240 x) → (¬ e43 x) → (¬ e151 x) → (¬ e64 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun n304 n127 n41 n121 n40 n307 p153 n175 n123 n75 n76 n157 n240 n43 n151 n64 n42 n137 n135 n309 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n173 : ¬ e173 x := fun p173 => c4603 h p173 p153 n64 n79 n76
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n303 : ¬ e303 x := fun p303 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n228 : ¬ e228 x := fun p228 => c4451 h p228 n123 n304 n173 n309 n175 n307 n137 p153 n303 n121 n151 n135 n308
  let p142 : e142 x := Classical.byContradiction fun n142 => c4495 h n127 n303 n142 n228 n191 n316 n304 n64 n173 n307 n43 n41 n175 p153 n75 n151 n135 n308 n76 n157 n42
  c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76

theorem c4820 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e95 x) → (¬ e41 x) → (¬ e121 x) → (¬ e307 x) → (¬ e173 x) → e153 x → (¬ e175 x) → (¬ e123 x) → (¬ e75 x) → (¬ e76 x) → (¬ e119 x) → (¬ e43 x) → (¬ e151 x) → (¬ e54 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun p304 n95 n41 n121 n307 n173 p153 n175 n123 n75 n76 n119 n43 n151 n54 n42 n137 n135 n309 n117 n308 =>
  let n220 : ¬ e220 x := fun p220 => c1704 h p153 p220
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n120 : ¬ e120 x := fun p120 => c1177 h p120 p153
  let n104 : ¬ e104 x := fun p104 => c1007 h p104 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n77 : ¬ e77 x := fun p77 => c4474 h n95 p304 n173 n123 p77 n309 n175 n307 n75 n137 n220 n212 n120 n104 n103 n101 n78 n55 n54 n52 n119 n43 n121 n135 n308 n76 n117 n42
  c4463 h n123 p304 n173 n77 n309 n175 n75 n137 n41 n119 p153 n43 n121 n151 n135 n308 n76 n117 n42

theorem c4821 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e41 x) → (¬ e40 x) → e153 x → (¬ e175 x) → (¬ e123 x) → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → (¬ e119 x) → (¬ e240 x) → (¬ e43 x) → (¬ e151 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e39 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n95 n41 n40 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n121 : ¬ e121 x := fun p121 => c4499 h p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let n173 : ¬ e173 x := fun p173 => c4603 h p173 p153 n64 n79 n76
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n303 : ¬ e303 x := fun p303 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let n304 : ¬ e304 x := fun p304 => c4820 h p304 n95 n41 n121 n307 n173 p153 n175 n123 n75 n76 n119 n43 n151 n54 n42 n137 n135 n309 n117 n308
  let n228 : ¬ e228 x := fun p228 => c4451 h p228 n123 n304 n173 n309 n175 n307 n137 p153 n303 n121 n151 n135 n308
  let p127 : e127 x := Classical.byContradiction fun n127 => c4819 h n304 n127 n41 n121 n40 n307 p153 n175 n123 n75 n76 n157 n240 n43 n151 n64 n42 n137 n135 n309 n308
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let n268 : ¬ e268 x := fun p268 => c1297 h p127 p268
  let n93 : ¬ e93 x := fun p93 => c4647 h p93 p127 n151 n137 n109
  let n267 : ¬ e267 x := fun p267 => c2115 h p231 p267
  let n271 : ¬ e271 x := fun p271 => c2116 h p231 p271
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4822 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e41 x) → (¬ e40 x) → (¬ e177 x) → e153 x → (¬ e175 x) → (¬ e123 x) → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → (¬ e119 x) → (¬ e240 x) → (¬ e43 x) → (¬ e151 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e39 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n41 n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n121 : ¬ e121 x := fun p121 => c4499 h p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let n173 : ¬ e173 x := fun p173 => c4603 h p173 p153 n64 n79 n76
  let p95 : e95 x := Classical.byContradiction fun n95 => c4821 h n95 n41 n40 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  let n179 : ¬ e179 x := fun p179 => c3683 h p179 p95 n135 n127 n151 p153
  let p304 : e304 x := Classical.byContradiction fun n304 => c4819 h n304 n127 n41 n121 n40 n307 p153 n175 n123 n75 n76 n157 n240 n43 n151 n64 n42 n137 n135 n309 n308
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4823 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e177 x) → e153 x → (¬ e175 x) → (¬ e123 x) → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → (¬ e119 x) → (¬ e240 x) → (¬ e43 x) → (¬ e151 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e39 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308 =>
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let n173 : ¬ e173 x := fun p173 => c4603 h p173 p153 n64 n79 n76
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n303 : ¬ e303 x := fun p303 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n73 : ¬ e73 x := fun p73 => c665 h p73 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n121 : ¬ e121 x := fun p121 => c4499 h p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let p41 : e41 x := Classical.byContradiction fun n41 => c4822 h n41 n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n227 : ¬ e227 x := fun p227 => c264 h p41 p227
  let p304 : e304 x := Classical.byContradiction fun n304 => c4515 h n123 n304 n121 n40 n39 n173 n307 n303 n227 n134 n43 n309 n175 p153 n75 n137 n151 n135 n308 n76 n157 n42
  let n199 : ¬ e199 x := fun p199 => c2706 h p153 p199 p304
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n195 : ¬ e195 x := fun p195 => c1917 h p179 p195
  let n256 : ¬ e256 x := fun p256 => c1924 h p179 p256
  let n258 : ¬ e258 x := fun p258 => c1925 h p179 p258
  let n260 : ¬ e260 x := fun p260 => c1926 h p179 p260
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c4824 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e177 x) → e153 x → (¬ e175 x) → (¬ e123 x) → (¬ e46 x) → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → (¬ e43 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e54 x) → (¬ e39 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n177 p153 n175 n123 n46 n75 n76 n157 n43 n151 n315 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308 =>
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n307 : ¬ e307 x := fun p307 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let n173 : ¬ e173 x := fun p173 => c4603 h p173 p153 n64 n79 n76
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n303 : ¬ e303 x := fun p303 => c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p40 : e40 x := Classical.byContradiction fun n40 => c4823 h n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let n121 : ¬ e121 x := fun p121 => c227 h p40 p121
  let n125 : ¬ e125 x := fun p125 => c228 h p40 p125
  let n165 : ¬ e165 x := fun p165 => c233 h p40 p165
  let n127 : ¬ e127 x := fun p127 => c4502 h p127 p40 n64 n235 n137 n151 n46
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n167 : ¬ e167 x := fun p167 => c4455 h p167 n191 n64 p153 n79 n76
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n179 : ¬ e179 x := fun p179 => c2458 h p40 p179 p304
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4826 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → e175 x → (¬ e75 x) → (¬ e76 x) → (¬ e157 x) → (¬ e119 x) → (¬ e43 x) → (¬ e159 x) → (¬ e54 x) → (¬ e39 x) → (¬ e42 x) → (¬ e135 x) → (¬ e79 x) → False :=
  fun p239 p175 n75 n76 n157 n119 n43 n159 n54 n39 n42 n135 n79 =>
  let n160 : ¬ e160 x := fun p160 => c1777 h p160 p175
  let n144 : ¬ e144 x := fun p144 => c1591 h p144 p175
  let n143 : ¬ e143 x := fun p143 => c1572 h p143 p175
  let n136 : ¬ e136 x := fun p136 => c1437 h p136 p175
  let n120 : ¬ e120 x := fun p120 => c1182 h p120 p175
  let n104 : ¬ e104 x := fun p104 => c1011 h p104 p175
  let n103 : ¬ e103 x := fun p103 => c983 h p103 p175
  let n96 : ¬ e96 x := fun p96 => c893 h p96 p175
  let n95 : ¬ e95 x := fun p95 => c865 h p95 p175
  let n80 : ¬ e80 x := fun p80 => c753 h p80 p175
  let n55 : ¬ e55 x := fun p55 => c475 h p55 p175
  let n44 : ¬ e44 x := fun p44 => c351 h p44 p175
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n141 : ¬ e141 x := fun p141 => c1536 h p141 p239
  let n142 : ¬ e142 x := fun p142 => c1558 h p142 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  let p41 : e41 x := Classical.byContradiction fun n41 => c4101 h n39 p239 n120 n104 n103 n96 n80 n55 n54 n44 n95 n75 n43 n119 n79 n41 n76 n42
  let p134 : e134 x := Classical.byContradiction fun n134 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  c260 h p41 p134

theorem c4827 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e239 x) → (¬ e280 x) → (¬ e278 x) → (¬ e276 x) → (¬ e238 x) → (¬ e236 x) → (¬ e155 x) → (¬ e115 x) → (¬ e111 x) → (¬ e73 x) → (¬ e46 x) → (¬ e76 x) → (¬ e157 x) → (¬ e119 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → (¬ e64 x) → (¬ e137 x) → (¬ e117 x) → (¬ e79 x) → False :=
  fun n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n46 n76 n157 n119 n240 n159 n151 n64 n137 n117 n79 =>
  let n70 : ¬ e70 x := fun p70 => c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4832 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e125 x) → (¬ e95 x) → (¬ e304 x) → (¬ e167 x) → (¬ e316 x) → (¬ e165 x) → (¬ e94 x) → (¬ e73 x) → (¬ e115 x) → (¬ e307 x) → (¬ e127 x) → e239 x → (¬ e173 x) → (¬ e153 x) → (¬ e175 x) → (¬ e76 x) → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e39 x) → (¬ e42 x) → (¬ e135 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n125 n95 n304 n167 n316 n165 n94 n73 n115 n307 n127 p239 n173 n153 n175 n76 n157 n119 n159 n151 n315 n215 n189 n109 n64 n39 n42 n135 n117 n308 =>
  let n303 : ¬ e303 x := fun p303 => c4270 h p239 p303
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n120 : ¬ e120 x := fun p120 => c4241 h p120 n189 n165 n125 n316 n173 n304 n127 n307 n315 n303 n175 n151 n135 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c4806 h p191 n120 n125 n95 n94 n73 n127 n115 p239 n78 n153 n76 n157 n119 n159 n151 n215 n109 n64 n39 n42 n135 n117 n79

theorem c4833 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e304 x) → (¬ e167 x) → (¬ e316 x) → (¬ e165 x) → (¬ e94 x) → (¬ e73 x) → (¬ e115 x) → (¬ e307 x) → (¬ e127 x) → e239 x → (¬ e173 x) → (¬ e153 x) → (¬ e175 x) → (¬ e76 x) → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e315 x) → (¬ e215 x) → (¬ e189 x) → (¬ e109 x) → (¬ e64 x) → (¬ e39 x) → (¬ e42 x) → (¬ e135 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n95 n304 n167 n316 n165 n94 n73 n115 n307 n127 p239 n173 n153 n175 n76 n157 n119 n159 n151 n315 n215 n189 n109 n64 n39 n42 n135 n117 n308 =>
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let p125 : e125 x := Classical.byContradiction fun n125 => c4832 h n125 n95 n304 n167 n316 n165 n94 n73 n115 n307 n127 p239 n173 n153 n175 n76 n157 n119 n159 n151 n315 n215 n189 n109 n64 n39 n42 n135 n117 n308
  let n93 : ¬ e93 x := fun p93 => c800 h p93 p125
  let n96 : ¬ e96 x := fun p96 => c884 h p96 p125
  let n120 : ¬ e120 x := fun p120 => c1170 h p120 p125
  c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94

theorem c4836 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e239 x) → (¬ e280 x) → (¬ e278 x) → (¬ e276 x) → (¬ e238 x) → (¬ e236 x) → (¬ e155 x) → (¬ e115 x) → (¬ e111 x) → (¬ e73 x) → (¬ e235 x) → (¬ e76 x) → (¬ e157 x) → (¬ e119 x) → (¬ e240 x) → (¬ e159 x) → (¬ e151 x) → (¬ e64 x) → (¬ e117 x) → (¬ e79 x) → False :=
  fun n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n235 n76 n157 n119 n240 n159 n151 n64 n117 n79 =>
  let n70 : ¬ e70 x := fun p70 => c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153
  c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153

theorem c4841 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e235 x) → (¬ e177 x) → (¬ e239 x) → (¬ e76 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e109 x) → (¬ e64 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308 =>
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n123 : ¬ e123 x := fun p123 => c4556 h p123 n240 n159 n239 n119 n151 n153 n235 n64 n79 n76 n157 n117
  let n173 : ¬ e173 x := fun p173 => c4595 h p173 n239 n240 n159 n151 n153 n235 n64 n79 n76 n157 n117
  let p175 : e175 x := Classical.byContradiction fun n175 => c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let n73 : ¬ e73 x := fun p73 => c670 h p73 p175
  let n111 : ¬ e111 x := fun p111 => c1064 h p111 p175
  let n115 : ¬ e115 x := fun p115 => c1126 h p115 p175
  let n155 : ¬ e155 x := fun p155 => c1729 h p155 p175
  let n236 : ¬ e236 x := fun p236 => c1875 h p175 p236
  let n238 : ¬ e238 x := fun p238 => c1876 h p175 p238
  let n276 : ¬ e276 x := fun p276 => c1881 h p175 p276
  let n278 : ¬ e278 x := fun p278 => c1882 h p175 p278
  let n280 : ¬ e280 x := fun p280 => c1883 h p175 p280
  let p70 : e70 x := Classical.byContradiction fun n70 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153

theorem c4844 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e120 x) → (¬ e104 x) → (¬ e94 x) → (¬ e101 x) → (¬ e103 x) → (¬ e95 x) → e76 x → (¬ e119 x) → (¬ e39 x) → (¬ e42 x) → (¬ e117 x) → False :=
  fun p125 n120 n104 n94 n101 n103 n95 p76 n119 n39 n42 n117 =>
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n93 : ¬ e93 x := fun p93 => c800 h p93 p125
  let n96 : ¬ e96 x := fun p96 => c884 h p96 p125
  let n102 : ¬ e102 x := fun p102 => c2569 h p76 p102 p125
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c4846 {x : ℕ → ℤ} (h : OddEvenBad x) : e120 x → (¬ e304 x) → (¬ e127 x) → (¬ e316 x) → (¬ e303 x) → (¬ e173 x) → (¬ e175 x) → (¬ e307 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308 =>
  let n125 : ¬ e125 x := fun p125 => c1170 h p120 p125
  let n165 : ¬ e165 x := fun p165 => c1179 h p120 p165
  c4241 h p120 n189 n165 n125 n316 n173 n304 n127 n307 n315 n303 n175 n151 n135 n308

theorem c4848 {x : ℕ → ℤ} (h : OddEvenBad x) : e113 x → (¬ e318 x) → (¬ e199 x) → (¬ e195 x) → (¬ e191 x) → (¬ e316 x) → (¬ e155 x) → (¬ e153 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e159 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → False :=
  fun p113 n318 n199 n195 n191 n316 n155 n153 n319 n197 n157 n159 n151 n315 n189 =>
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c4852 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e142 x) → (¬ e134 x) → (¬ e143 x) → (¬ e141 x) → (¬ e158 x) → (¬ e78 x) → (¬ e75 x) → (¬ e157 x) → (¬ e159 x) → (¬ e54 x) → (¬ e39 x) → (¬ e42 x) → (¬ e135 x) → False :=
  fun p165 n142 n134 n143 n141 n158 n78 n75 n157 n159 n54 n39 n42 n135 =>
  let n136 : ¬ e136 x := fun p136 => c1434 h p136 p165
  let n144 : ¬ e144 x := fun p144 => c1588 h p144 p165
  let n160 : ¬ e160 x := fun p160 => c1774 h p160 p165
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c4857 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e111 x) → (¬ e280 x) → (¬ e173 x) → (¬ e115 x) → (¬ e175 x) → (¬ e153 x) → (¬ e277 x) → (¬ e307 x) → (¬ e121 x) → (¬ e177 x) → (¬ e123 x) → (¬ e319 x) → (¬ e279 x) → (¬ e197 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun p304 n111 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308 =>
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n155 : ¬ e155 x := fun p155 => c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  let n276 : ¬ e276 x := fun p276 => c3575 h p304 n307 n308 p276 n135
  let n278 : ¬ e278 x := fun p278 => c4155 h p278 p304 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n191 : ¬ e191 x := fun p191 => c4154 h p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n195 : ¬ e195 x := fun p195 => c1917 h p179 p195
  let n199 : ¬ e199 x := fun p199 => c1919 h p179 p199
  c4848 h p113 n318 n199 n195 n191 n316 n155 n153 n319 n197 n157 n159 n151 n315 n189

theorem c4862 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e101 x) → (¬ e141 x) → e76 x → (¬ e157 x) → (¬ e119 x) → (¬ e159 x) → (¬ e151 x) → (¬ e109 x) → (¬ e39 x) → (¬ e42 x) → (¬ e137 x) → (¬ e135 x) → (¬ e117 x) → False :=
  fun p127 n101 n141 p76 n157 n119 n159 n151 n109 n39 n42 n137 n135 n117 =>
  let n93 : ¬ e93 x := fun p93 => c4647 h p93 p127 n151 n137 n109
  c4645 h n141 n93 n101 p127 n119 n159 n39 n135 p76 n157 n117 n42

theorem c4864 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e304 x) → (¬ e127 x) → e101 x → (¬ e316 x) → (¬ e155 x) → (¬ e173 x) → (¬ e175 x) → (¬ e153 x) → (¬ e307 x) → (¬ e177 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun n191 n304 n127 p101 n316 n155 n173 n175 n153 n307 n177 n319 n197 n157 n151 n315 n189 n137 n135 n309 n308 =>
  let n165 : ¬ e165 x := fun p165 => c933 h p101 p165
  let n125 : ¬ e125 x := fun p125 => c925 h p101 p125
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c4625 h p101 p167 n315 n191 n155 n189 n316 n159 n151 n137 n177 n309 n153 n319 n197 n157

theorem c4865 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e127 x) → e101 x → (¬ e280 x) → (¬ e173 x) → (¬ e115 x) → (¬ e175 x) → (¬ e153 x) → (¬ e277 x) → (¬ e307 x) → (¬ e121 x) → (¬ e177 x) → (¬ e123 x) → (¬ e319 x) → (¬ e279 x) → (¬ e197 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n111 n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308 =>
  let n113 : ¬ e113 x := fun p113 => c922 h p101 p113
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n155 : ¬ e155 x := fun p155 => c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n304 : ¬ e304 x := fun p304 => c4857 h p304 n111 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c4864 h n191 n304 n127 p101 n316 n155 n173 n175 n153 n307 n177 n319 n197 n157 n151 n315 n189 n137 n135 n309 n308
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  c4659 h p101 n113 n280 n278 n276 n155 n115 n111 n119 n159 n151 n153 n109 n279 n157 n117

theorem c4866 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → e101 x → (¬ e280 x) → (¬ e173 x) → (¬ e115 x) → (¬ e175 x) → (¬ e153 x) → (¬ e277 x) → (¬ e307 x) → (¬ e121 x) → (¬ e177 x) → (¬ e123 x) → (¬ e319 x) → (¬ e279 x) → (¬ e197 x) → (¬ e157 x) → (¬ e151 x) → (¬ e315 x) → (¬ e275 x) → (¬ e189 x) → (¬ e109 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e117 x) → (¬ e308 x) → False :=
  fun n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308 =>
  let n165 : ¬ e165 x := fun p165 => c933 h p101 p165
  let n125 : ¬ e125 x := fun p125 => c925 h p101 p125
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let p111 : e111 x := Classical.byContradiction fun n111 => c4865 h n111 n127 p101 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4868 {x : ℕ → ℤ} (h : OddEvenBad x) : e280 x → (¬ e303 x) → (¬ e173 x) → (¬ e175 x) → (¬ e307 x) → (¬ e121 x) → (¬ e123 x) → (¬ e151 x) → (¬ e315 x) → (¬ e189 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308 =>
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n125 : ¬ e125 x := fun p125 => c1269 h p125 p280
  let n127 : ¬ e127 x := fun p127 => c1302 h p127 p280
  let n165 : ¬ e165 x := fun p165 => c1807 h p165 p280
  let n167 : ¬ e167 x := fun p167 => c1828 h p167 p280
  let n191 : ¬ e191 x := fun p191 => c2043 h p191 p280
  let n304 : ¬ e304 x := fun p304 => c4153 h p280 p304 n173 n175 n307 n123 n309 n137 n135 n121 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4872 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e52 x) → (¬ e104 x) → (¬ e42 x) → (¬ e94 x) → (¬ e101 x) → (¬ e78 x) → (¬ e96 x) → (¬ e159 x) → (¬ e95 x) → (¬ e120 x) → e109 x → (¬ e93 x) → (¬ e75 x) → (¬ e54 x) → (¬ e119 x) → (¬ e56 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun n52 n104 n42 n94 n101 n78 n96 n159 n95 n120 p109 n93 n75 n54 n119 n56 n76 n117 =>
  let p103 : e103 x := Classical.byContradiction fun n103 => c4196 h p109 n96 n104 n103 n101 n56 n54 n52 n75 n95 n93 n159 n120 n119 n78 n94 n76 n117 n42
  c967 h p103 p109

theorem c4876 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e252 x) → (¬ e195 x) → (¬ e70 x) → (¬ e199 x) → (¬ e260 x) → (¬ e258 x) → (¬ e183 x) → (¬ e259 x) → (¬ e257 x) → (¬ e251 x) → (¬ e197 x) → (¬ e193 x) → (¬ e181 x) → (¬ e55 x) → (¬ e52 x) → (¬ e40 x) → (¬ e28 x) → (¬ e76 x) → (¬ e31 x) → (¬ e43 x) → e151 x → (¬ e79 x) → False :=
  fun n252 n195 n70 n199 n260 n258 n183 n259 n257 n251 n197 n193 n181 n55 n52 n40 n28 n76 n31 n43 p151 n79 =>
  let n247 : ¬ e247 x := fun p247 => c1669 h p151 p247
  let n243 : ¬ e243 x := fun p243 => c1667 h p151 p243
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let p248 : e248 x := Classical.byContradiction fun n248 => c53 h n40 n173 n247 n43 n175 n248 n52 n181 n251 n55 n183 n252 n76 n197 n259 n79 n199 n260
  let n244 : ¬ e244 x := fun p244 => c2144 h p244 p248
  c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258

theorem c4878 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → (¬ e87 x) → (¬ e85 x) → (¬ e96 x) → (¬ e93 x) → (¬ e113 x) → (¬ e104 x) → (¬ e75 x) → (¬ e69 x) → (¬ e54 x) → (¬ e103 x) → (¬ e101 x) → (¬ e109 x) → (¬ e39 x) → (¬ e30 x) → (¬ e95 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e117 x) → False :=
  fun p44 n87 n85 n96 n93 n113 n104 n75 n69 n54 n103 n101 n109 n39 n30 n95 n42 p151 n63 n117 =>
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n86 : ¬ e86 x := fun p86 => c332 h p44 p86
  let n88 : ¬ e88 x := fun p88 => c334 h p44 p88
  let n94 : ¬ e94 x := fun p94 => c336 h p44 p94
  let n27 : ¬ e27 x := fun p27 => c2409 h p27 p44 p151
  let p102 : e102 x := Classical.byContradiction fun n102 => c4801 h p44 n102 n113 n104 n103 n101 n75 n69 n30 n95 p151 n54 n39 n42 n117
  let p110 : e110 x := Classical.byContradiction fun n110 => c15 h n27 n85 n86 n30 n87 n88 n39 n93 n94 n42 n95 n96 n63 n109 n110 n66 n111 n112
  c950 h p102 p110

theorem c4879 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → (¬ e103 x) → (¬ e101 x) → (¬ e109 x) → (¬ e141 x) → (¬ e39 x) → (¬ e153 x) → (¬ e30 x) → (¬ e83 x) → (¬ e76 x) → (¬ e43 x) → (¬ e95 x) → (¬ e143 x) → (¬ e42 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e282 x) → (¬ e304 x) → e151 x → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p197 n103 n101 n109 n141 n39 n153 n30 n83 n76 n43 n95 n143 n42 n318 n314 n312 n306 n282 n304 p151 n63 n79 n117 =>
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n220 : ¬ e220 x := fun p220 => c1666 h p151 p220
  let n218 : ¬ e218 x := fun p218 => c1665 h p151 p218
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n52 : ¬ e52 x := fun p52 => c428 h p52 p197
  let n54 : ¬ e54 x := fun p54 => c456 h p54 p197
  let n55 : ¬ e55 x := fun p55 => c477 h p55 p197
  let n56 : ¬ e56 x := fun p56 => c489 h p56 p197
  let n57 : ¬ e57 x := fun p57 => c499 h p57 p197
  let n58 : ¬ e58 x := fun p58 => c510 h p58 p197
  let n60 : ¬ e60 x := fun p60 => c525 h p60 p197
  let n61 : ¬ e61 x := fun p61 => c536 h p61 p197
  let n62 : ¬ e62 x := fun p62 => c543 h p62 p197
  let n69 : ¬ e69 x := fun p69 => c617 h p69 p197
  let n70 : ¬ e70 x := fun p70 => c629 h p70 p197
  let n75 : ¬ e75 x := fun p75 => c687 h p75 p197
  let n104 : ¬ e104 x := fun p104 => c1013 h p104 p197
  let n107 : ¬ e107 x := fun p107 => c1037 h p107 p197
  let n145 : ¬ e145 x := fun p145 => c1601 h p145 p197
  let n181 : ¬ e181 x := fun p181 => c1941 h p181 p197
  let n183 : ¬ e183 x := fun p183 => c1973 h p183 p197
  let n193 : ¬ e193 x := fun p193 => c2055 h p193 p197
  let n195 : ¬ e195 x := fun p195 => c2065 h p195 p197
  let n292 : ¬ e292 x := fun p292 => c2077 h p197 p292
  let n294 : ¬ e294 x := fun p294 => c2078 h p197 p294
  let p317 : e317 x := Classical.byContradiction fun n317 => c4047 h n317 n195 n193 n181 n145 n183 n318 n314 n312 n306 n304 n143 n141 p151 n303 n153
  let n113 : ¬ e113 x := fun p113 => c1103 h p113 p317
  let n93 : ¬ e93 x := fun p93 => c2620 h p93 p197 p317
  let n96 : ¬ e96 x := fun p96 => c2636 h p96 p197 p317
  let p81 : e81 x := Classical.byContradiction fun n81 => c3917 h p317 n294 n292 n181 n107 n103 n101 n183 p151 n83 n282 n81
  let n53 : ¬ e53 x := fun p53 => c4048 h p53 n96 n104 n103 n101 n93 n75 n54 n39 n95 n120 n119 n78 n117 n42
  let n40 : ¬ e40 x := fun p40 => c221 h p40 p81
  let n85 : ¬ e85 x := fun p85 => c757 h p81 p85
  let n87 : ¬ e87 x := fun p87 => c758 h p81 p87
  let n44 : ¬ e44 x := fun p44 => c4878 h p44 n87 n85 n96 n93 n113 n104 n75 n69 n54 n103 n101 n109 n39 n30 n95 n42 p151 n63 n117
  let p41 : e41 x := Classical.byContradiction fun n41 => c4052 h n39 n40 n96 n93 n113 n104 n103 n101 n69 n56 n55 n54 n52 n75 n43 n95 n44 n220 n159 n120 n119 n116 n115 n112 n111 n80 n78 n72 n66 n79 n41 n76 n117 n63 n42
  let n48 : ¬ e48 x := fun p48 => c248 h p41 p48
  let n49 : ¬ e49 x := fun p49 => c249 h p41 p49
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  let p64 : e64 x := Classical.byContradiction fun n64 => c4195 h n109 n64 n113 n70 n69 n75 n220 n218 n216 n120 n119 n116 n115 n112 n111 n80 n78 n72 n79 p41 n76 n117 n63
  let p118 : e118 x := Classical.byContradiction fun n118 => c4197 h n118 n39 n109 n96 n113 n104 n103 n101 n69 n54 n75 n95 n93 n120 n119 n116 n115 n112 n111 n78 n72 p41 n117 n63 n42
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n59 : ¬ e59 x := fun p59 => c513 h p59 p118
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  c4739 h n77 n59 n53 n62 n50 n49 n48 n46 n45 n44 n40 n43 n39 n80 n78 n76 n75 n61 n60 n58 n57 n56 n55 n54 n52 n42 n79

theorem c4880 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e109 x) → (¬ e199 x) → (¬ e296 x) → (¬ e76 x) → (¬ e256 x) → (¬ e250 x) → (¬ e157 x) → e302 x → (¬ e295 x) → (¬ e255 x) → (¬ e249 x) → (¬ e191 x) → (¬ e189 x) → (¬ e179 x) → (¬ e177 x) → (¬ e159 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e73 x) → (¬ e137 x) → (¬ e309 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p183 n109 n199 n296 n76 n256 n250 n157 p302 n295 n255 n249 n191 n189 n179 n177 n159 n119 n115 n111 n73 n137 n309 n79 n117 =>
  let p64 : e64 x := Classical.byContradiction fun n64 => c3925 h p183 n199 n256 n296 n295 n255 n191 n189 n179 n177 n159 n119 n115 n111 n79 n73 n309 n109 n64 n137 p302 n157 n76 n117
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  c3922 h p183 n199 n250 n249 n179 n177 n159 n79 n309 n49 n137 p302 n157 n76 n46

theorem c4881 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e103 x) → e197 x → (¬ e117 x) → (¬ e109 x) → (¬ e141 x) → (¬ e39 x) → (¬ e153 x) → (¬ e30 x) → (¬ e83 x) → (¬ e76 x) → (¬ e43 x) → (¬ e95 x) → (¬ e143 x) → (¬ e42 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e282 x) → (¬ e304 x) → e151 x → (¬ e63 x) → (¬ e79 x) → False :=
  fun n103 p197 n117 n109 n141 n39 n153 n30 n83 n76 n43 n95 n143 n42 n318 n314 n312 n306 n282 n304 p151 n63 n79 =>
  let p101 : e101 x := Classical.byContradiction fun n101 => c4879 h p197 n103 n101 n109 n141 n39 n153 n30 n83 n76 n43 n95 n143 n42 n318 n314 n312 n306 n282 n304 p151 n63 n79 n117
  c938 h p101 p197

theorem c4884 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e109 x) → (¬ e195 x) → (¬ e199 x) → (¬ e300 x) → (¬ e298 x) → (¬ e297 x) → (¬ e197 x) → (¬ e193 x) → (¬ e296 x) → e151 x → (¬ e117 x) → False :=
  fun p70 n109 n195 n199 n300 n298 n297 n197 n193 n296 p151 n117 =>
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n299 : ¬ e299 x := fun p299 => c633 h p70 p299
  c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300

theorem c4885 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e141 x → (¬ e76 x) → (¬ e157 x) → e151 x → (¬ e137 x) → (¬ e79 x) → False :=
  fun p64 p141 n76 n157 p151 n137 n79 =>
  let n240 : ¬ e240 x := fun p240 => c1537 h p141 p240
  let n239 : ¬ e239 x := fun p239 => c1536 h p141 p239
  let n234 : ¬ e234 x := fun p234 => c1534 h p141 p234
  let n233 : ¬ e233 x := fun p233 => c1533 h p141 p233
  let n229 : ¬ e229 x := fun p229 => c1532 h p141 p229
  let n158 : ¬ e158 x := fun p158 => c1518 h p141 p158
  let n148 : ¬ e148 x := fun p148 => c1512 h p141 p148
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n146 : ¬ e146 x := fun p146 => c1510 h p141 p146
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n138 : ¬ e138 x := fun p138 => c1466 h p138 p141
  let n160 : ¬ e160 x := fun p160 => c1647 h p151 p160
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n57 : ¬ e57 x := fun p57 => c493 h p57 p64
  let n60 : ¬ e60 x := fun p60 => c518 h p60 p64
  let p230 : e230 x := Classical.byContradiction fun n230 => c3860 h p64 n157 n239 n240 n234 n233 n230 n229 n159 n147 n145 n79 n137 n49 n76 n46
  let n140 : ¬ e140 x := fun p140 => c1508 h p140 p230
  let n75 : ¬ e75 x := fun p75 => c2555 h p75 p141 p230
  c3625 h n146 n138 n147 n158 n140 n60 n137 n48 n57 n145 n148 n75 n157 n45 n78 n159 n160

theorem c4887 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e157 x) → e151 x → (¬ e135 x) → (¬ e308 x) → False :=
  fun p153 n157 p151 n135 n308 =>
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  c4449 h p153 n141 p151 n135 n308 n157

theorem c4888 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e113 x) → (¬ e75 x) → (¬ e70 x) → (¬ e69 x) → (¬ e109 x) → (¬ e76 x) → e151 x → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p39 n113 n75 n70 n69 n109 n76 p151 n63 n79 n117 =>
  let n220 : ¬ e220 x := fun p220 => c1666 h p151 p220
  let n218 : ¬ e218 x := fun p218 => c1665 h p151 p218
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n74 : ¬ e74 x := fun p74 => c681 h p74 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n68 : ¬ e68 x := fun p68 => c605 h p68 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n64 : ¬ e64 x := fun p64 => c179 h p39 p64
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n215 : ¬ e215 x := fun p215 => c202 h p39 p215
  let p77 : e77 x := Classical.byContradiction fun n77 => c4167 h p39 n64 n109 n119 n112 n111 n79 n68 n66 n77 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n76 n117 n63
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let p114 : e114 x := Classical.byContradiction fun n114 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let p217 : e217 x := Classical.byContradiction fun n217 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  c1107 h p114 p217

theorem c4889 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → (¬ e87 x) → (¬ e30 x) → (¬ e39 x) → (¬ e96 x) → (¬ e93 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e75 x) → (¬ e69 x) → (¬ e54 x) → (¬ e109 x) → (¬ e95 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e117 x) → False :=
  fun p44 n87 n30 n39 n96 n93 n113 n104 n103 n101 n75 n69 n54 n109 n95 n42 p151 n63 n117 =>
  let n85 : ¬ e85 x := fun p85 => c331 h p44 p85
  c4878 h p44 n87 n85 n96 n93 n113 n104 n75 n69 n54 n103 n101 n109 n39 n30 n95 n42 p151 n63 n117

theorem c4890 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e44 x) → (¬ e41 x) → (¬ e96 x) → (¬ e93 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e75 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e109 x) → (¬ e76 x) → (¬ e43 x) → (¬ e95 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n44 n41 n96 n93 n113 n104 n103 n101 n75 n70 n69 n56 n55 n54 n52 n109 n76 n43 n95 n42 p151 n63 n79 n117 =>
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n39 : ¬ e39 x := fun p39 => c4888 h p39 n113 n75 n70 n69 n109 n76 p151 n63 n79 n117
  let n53 : ¬ e53 x := fun p53 => c4048 h p53 n96 n104 n103 n101 n93 n75 n54 n39 n95 n120 n119 n78 n117 n42
  let n220 : ¬ e220 x := fun p220 => c1666 h p151 p220
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n74 : ¬ e74 x := fun p74 => c681 h p74 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n68 : ¬ e68 x := fun p68 => c605 h p68 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let p40 : e40 x := Classical.byContradiction fun n40 => c4052 h n39 n40 n96 n93 n113 n104 n103 n101 n69 n56 n55 n54 n52 n75 n43 n95 n44 n220 n159 n120 n119 n116 n115 n112 n111 n80 n78 n72 n66 n79 n41 n76 n117 n63 n42
  let p77 : e77 x := Classical.byContradiction fun n77 => c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63
  let n94 : ¬ e94 x := fun p94 => c224 h p40 p94
  let n110 : ¬ e110 x := fun p110 => c226 h p40 p110
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let p114 : e114 x := Classical.byContradiction fun n114 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  c951 h p102 p114

theorem c4891 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → (¬ e293 x) → (¬ e291 x) → (¬ e187 x) → (¬ e185 x) → (¬ e105 x) → (¬ e294 x) → (¬ e292 x) → (¬ e183 x) → (¬ e181 x) → (¬ e107 x) → (¬ e103 x) → (¬ e101 x) → (¬ e282 x) → (¬ e281 x) → (¬ e163 x) → (¬ e161 x) → False :=
  fun p30 n293 n291 n187 n185 n105 n294 n292 n183 n181 n107 n103 n101 n282 n281 n163 n161 =>
  let n81 : ¬ e81 x := fun p81 => c136 h p30 p81
  let n83 : ¬ e83 x := fun p83 => c137 h p30 p83
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c4892 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → (¬ e109 x) → (¬ e141 x) → (¬ e76 x) → (¬ e43 x) → (¬ e95 x) → (¬ e153 x) → (¬ e143 x) → (¬ e42 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e282 x) → (¬ e304 x) → e151 x → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p197 n109 n141 n76 n43 n95 n153 n143 n42 n318 n314 n312 n306 n282 n304 p151 n63 n79 n117 =>
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n281 : ¬ e281 x := fun p281 => c1678 h p151 p281
  let n220 : ¬ e220 x := fun p220 => c1666 h p151 p220
  let n218 : ¬ e218 x := fun p218 => c1665 h p151 p218
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n163 : ¬ e163 x := fun p163 => c1650 h p151 p163
  let n161 : ¬ e161 x := fun p161 => c1648 h p151 p161
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n52 : ¬ e52 x := fun p52 => c428 h p52 p197
  let n54 : ¬ e54 x := fun p54 => c456 h p54 p197
  let n55 : ¬ e55 x := fun p55 => c477 h p55 p197
  let n56 : ¬ e56 x := fun p56 => c489 h p56 p197
  let n57 : ¬ e57 x := fun p57 => c499 h p57 p197
  let n58 : ¬ e58 x := fun p58 => c510 h p58 p197
  let n60 : ¬ e60 x := fun p60 => c525 h p60 p197
  let n61 : ¬ e61 x := fun p61 => c536 h p61 p197
  let n62 : ¬ e62 x := fun p62 => c543 h p62 p197
  let n69 : ¬ e69 x := fun p69 => c617 h p69 p197
  let n70 : ¬ e70 x := fun p70 => c629 h p70 p197
  let n75 : ¬ e75 x := fun p75 => c687 h p75 p197
  let n101 : ¬ e101 x := fun p101 => c938 h p101 p197
  let n103 : ¬ e103 x := fun p103 => c986 h p103 p197
  let n104 : ¬ e104 x := fun p104 => c1013 h p104 p197
  let n107 : ¬ e107 x := fun p107 => c1037 h p107 p197
  let n145 : ¬ e145 x := fun p145 => c1601 h p145 p197
  let n181 : ¬ e181 x := fun p181 => c1941 h p181 p197
  let n183 : ¬ e183 x := fun p183 => c1973 h p183 p197
  let n193 : ¬ e193 x := fun p193 => c2055 h p193 p197
  let n195 : ¬ e195 x := fun p195 => c2065 h p195 p197
  let n292 : ¬ e292 x := fun p292 => c2077 h p197 p292
  let n294 : ¬ e294 x := fun p294 => c2078 h p197 p294
  let p317 : e317 x := Classical.byContradiction fun n317 => c4047 h n317 n195 n193 n181 n145 n183 n318 n314 n312 n306 n304 n143 n141 p151 n303 n153
  let n105 : ¬ e105 x := fun p105 => c1024 h p105 p317
  let n113 : ¬ e113 x := fun p113 => c1103 h p113 p317
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  let n291 : ¬ e291 x := fun p291 => c2197 h p291 p317
  let n293 : ¬ e293 x := fun p293 => c2202 h p293 p317
  let n93 : ¬ e93 x := fun p93 => c2620 h p93 p197 p317
  let n96 : ¬ e96 x := fun p96 => c2636 h p96 p197 p317
  let n39 : ¬ e39 x := fun p39 => c4888 h p39 n113 n75 n70 n69 n109 n76 p151 n63 n79 n117
  let n30 : ¬ e30 x := fun p30 => c4891 h p30 n293 n291 n187 n185 n105 n294 n292 n183 n181 n107 n103 n101 n282 n281 n163 n161
  let p83 : e83 x := Classical.byContradiction fun n83 => c4881 h n103 p197 n117 n109 n141 n39 n153 n30 n83 n76 n43 n95 n143 n42 n318 n314 n312 n306 n282 n304 p151 n63 n79
  let n87 : ¬ e87 x := fun p87 => c762 h p83 p87
  let n44 : ¬ e44 x := fun p44 => c4889 h p44 n87 n30 n39 n96 n93 n113 n104 n103 n101 n75 n69 n54 n109 n95 n42 p151 n63 n117
  let p41 : e41 x := Classical.byContradiction fun n41 => c4890 h n44 n41 n96 n93 n113 n104 n103 n101 n75 n70 n69 n56 n55 n54 n52 n109 n76 n43 n95 n42 p151 n63 n79 n117
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n48 : ¬ e48 x := fun p48 => c248 h p41 p48
  let n49 : ¬ e49 x := fun p49 => c249 h p41 p49
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  let p64 : e64 x := Classical.byContradiction fun n64 => c4195 h n109 n64 n113 n70 n69 n75 n220 n218 n216 n120 n119 n116 n115 n112 n111 n80 n78 n72 n79 p41 n76 n117 n63
  let p118 : e118 x := Classical.byContradiction fun n118 => c4197 h n118 n39 n109 n96 n113 n104 n103 n101 n69 n54 n75 n95 n93 n120 n119 n116 n115 n112 n111 n78 n72 p41 n117 n63 n42
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n59 : ¬ e59 x := fun p59 => c513 h p59 p118
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c4893 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → (¬ e141 x) → (¬ e76 x) → e13 x → (¬ e157 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n109 n141 n76 p13 n157 n42 p151 n63 n137 n135 n309 n308 n117 =>
  let n153 : ¬ e153 x := fun p153 => c4887 h p153 n157 p151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n143 : ¬ e143 x := fun p143 => c3787 h p151 p143 n135 n157 n159 n308
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n307 : ¬ e307 x := fun p307 => c1685 h p151 p307
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  let n43 : ¬ e43 x := fun p43 => c2317 h p13 p43 p302
  let n95 : ¬ e95 x := fun p95 => c2323 h p13 p95 p302
  let n256 : ¬ e256 x := fun p256 => c2342 h p13 p151 p256
  let n250 : ¬ e250 x := fun p250 => c2341 h p13 p151 p250
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n197 : ¬ e197 x := fun p197 => c4892 h p197 n109 n141 n76 n43 n95 n153 n143 n42 n318 n314 n312 n306 n282 n304 p151 n63 n79 n117
  let p183 : e183 x := Classical.byContradiction fun n183 => c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let p296 : e296 x := Classical.byContradiction fun n296 => c4880 h p183 n109 n199 n296 n76 n256 n250 n157 p302 n295 n255 n249 n191 n189 n179 n177 n159 n119 n115 n111 n73 n137 n309 n79 n117
  let p145 : e145 x := Classical.byContradiction fun n145 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n70 : ¬ e70 x := fun p70 => c2534 h p70 p183 p296
  let n259 : ¬ e259 x := fun p259 => c1608 h p145 p259
  let p64 : e64 x := Classical.byContradiction fun n64 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  c3922 h p183 n199 n250 n249 n179 n177 n159 n79 n309 n49 n137 p302 n157 n76 n46

theorem c4894 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e76 x) → e13 x → (¬ e157 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n141 n76 p13 n157 n42 p151 n63 n137 n135 n309 n308 n117 =>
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
  let n95 : ¬ e95 x := fun p95 => c2323 h p13 p95 p302
  let n250 : ¬ e250 x := fun p250 => c2341 h p13 p151 p250
  let n153 : ¬ e153 x := fun p153 => c4887 h p153 n157 p151 n135 n308
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n143 : ¬ e143 x := fun p143 => c3787 h p151 p143 n135 n157 n159 n308
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  let p109 : e109 x := Classical.byContradiction fun n109 => c4893 h n109 n141 n76 p13 n157 n42 p151 n63 n137 n135 n309 n308 n117
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let n48 : ¬ e48 x := fun p48 => c382 h p48 p109
  let n49 : ¬ e49 x := fun p49 => c389 h p49 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n107 : ¬ e107 x := fun p107 => c1028 h p107 p109
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n75 : ¬ e75 x := fun p75 => c3921 h p75 n141 n250 p151 n175 n309 n127 n49 n137 p302 n157 n135 n303 n308 n76 n153 n46
  let n183 : ¬ e183 x := fun p183 => c3922 h p183 n199 n250 n249 n179 n177 n159 n79 n309 n49 n137 p302 n157 n76 n46
  let p197 : e197 x := Classical.byContradiction fun n197 => c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let n52 : ¬ e52 x := fun p52 => c428 h p52 p197
  let n54 : ¬ e54 x := fun p54 => c456 h p54 p197
  let n56 : ¬ e56 x := fun p56 => c489 h p56 p197
  let n57 : ¬ e57 x := fun p57 => c499 h p57 p197
  let n60 : ¬ e60 x := fun p60 => c525 h p60 p197
  let n145 : ¬ e145 x := fun p145 => c1601 h p145 p197
  let n181 : ¬ e181 x := fun p181 => c1941 h p181 p197
  let n193 : ¬ e193 x := fun p193 => c2055 h p193 p197
  let n195 : ¬ e195 x := fun p195 => c2065 h p195 p197
  let p94 : e94 x := Classical.byContradiction fun n94 => c4872 h n52 n104 n42 n94 n101 n78 n96 n159 n95 n120 p109 n93 n75 n54 n119 n56 n76 n117
  let n118 : ¬ e118 x := fun p118 => c3782 h p118 n56 n54 n52 n75 n78 n76 p109
  let p317 : e317 x := Classical.byContradiction fun n317 => c4047 h n317 n195 n193 n181 n145 n183 n318 n314 n312 n306 n304 n143 n141 p151 n303 n153
  let n98 : ¬ e98 x := fun p98 => c824 h p94 p98
  let p106 : e106 x := Classical.byContradiction fun n106 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  c1027 h p106 p317

theorem c4895 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → e13 x → (¬ e157 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n76 p13 n157 n42 p151 n63 n137 n135 n309 n308 n117 =>
  let n256 : ¬ e256 x := fun p256 => c2342 h p13 p151 p256
  let n153 : ¬ e153 x := fun p153 => c4887 h p153 n157 p151 n135 n308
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
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p141 : e141 x := Classical.byContradiction fun n141 => c4894 h n141 n76 p13 n157 n42 p151 n63 n137 n135 n309 n308 n117
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n197 : ¬ e197 x := fun p197 => c1531 h p141 p197
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n259 : ¬ e259 x := fun p259 => c1540 h p141 p259
  let n297 : ¬ e297 x := fun p297 => c1548 h p141 p297
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  let n319 : ¬ e319 x := fun p319 => c1554 h p141 p319
  let n298 : ¬ e298 x := fun p298 => c2338 h p13 p141 p298
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n260 : ¬ e260 x := fun p260 => c2677 h p141 p260 p302
  let n300 : ¬ e300 x := fun p300 => c2678 h p141 p300 p302
  let n64 : ¬ e64 x := fun p64 => c4885 h p64 p141 n76 n157 p151 n137 n79
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let p70 : e70 x := Classical.byContradiction fun n70 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n109 : ¬ e109 x := fun p109 => c621 h p70 p109
  let p296 : e296 x := Classical.byContradiction fun n296 => c4884 h p70 n109 n195 n199 n300 n298 n297 n197 n193 n296 p151 n117
  c2535 h p70 p187 p296

theorem c4896 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → e76 x → (¬ e95 x) → (¬ e157 x) → e151 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n141 p76 n95 n157 p151 n137 n135 n309 n308 n117 =>
  let n271 : ¬ e271 x := fun p271 => c2587 h p76 p151 p271
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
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
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n289 : ¬ e289 x := fun p289 => c1680 h p151 p289
  let n280 : ¬ e280 x := fun p280 => c1677 h p151 p280
  let n267 : ¬ e267 x := fun p267 => c1674 h p151 p267
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  let p183 : e183 x := Classical.byContradiction fun n183 => c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let n313 : ¬ e313 x := fun p313 => c3731 h p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n293 : ¬ e293 x := fun p293 => c1982 h p183 p293
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n290 : ¬ e290 x := fun p290 => c2596 h p76 p183 p290
  let n272 : ¬ e272 x := fun p272 => c3784 h p183 n314 n310 n309 n179 p272 n157 n137 n159
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let n101 : ¬ e101 x := fun p101 => c929 h p101 p145
  let n103 : ¬ e103 x := fun p103 => c977 h p103 p145
  let n105 : ¬ e105 x := fun p105 => c1019 h p105 p145
  let n268 : ¬ e268 x := fun p268 => c2586 h p76 p145 p268
  let n93 : ¬ e93 x := fun p93 => c4636 h p93 n105 n290 n294 n187 n293 n185 n300 n289 n199 n179 n119 n177 p76 n117
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4897 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → (¬ e157 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p13 n157 n42 p151 n63 n137 n135 n309 n308 n117 =>
  let n153 : ¬ e153 x := fun p153 => c4887 h p153 n157 p151 n135 n308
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
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n287 : ¬ e287 x := fun p287 => c1679 h p151 p287
  let n280 : ¬ e280 x := fun p280 => c1677 h p151 p280
  let n269 : ¬ e269 x := fun p269 => c1675 h p151 p269
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n288 : ¬ e288 x := fun p288 => c2343 h p13 p151 p288
  let n95 : ¬ e95 x := fun p95 => c2323 h p13 p95 p302
  let p76 : e76 x := Classical.byContradiction fun n76 => c4895 h n76 p13 n157 n42 p151 n63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n109 : ¬ e109 x := fun p109 => c3798 h p76 n119 p109
  let p141 : e141 x := Classical.byContradiction fun n141 => c4896 h n141 p76 n95 n157 p151 n137 n135 n309 n308 n117
  let n101 : ¬ e101 x := fun p101 => c928 h p101 p141
  let n103 : ¬ e103 x := fun p103 => c976 h p103 p141
  let n107 : ¬ e107 x := fun p107 => c1033 h p107 p141
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n273 : ¬ e273 x := fun p273 => c1541 h p141 p273
  let n274 : ¬ e274 x := fun p274 => c1542 h p141 p274
  let n291 : ¬ e291 x := fun p291 => c1546 h p141 p291
  let n297 : ¬ e297 x := fun p297 => c1548 h p141 p297
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  let n292 : ¬ e292 x := fun p292 => c2336 h p13 p141 p292
  let n298 : ¬ e298 x := fun p298 => c2338 h p13 p141 p298
  let n183 : ¬ e183 x := fun p183 => c2672 h p141 p183 p302
  let n300 : ¬ e300 x := fun p300 => c2678 h p141 p300 p302
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  let p93 : e93 x := Classical.byContradiction fun n93 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n99 : ¬ e99 x := fun p99 => c790 h p93 p99
  let n270 : ¬ e270 x := fun p270 => c2612 h p93 p151 p270
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let p105 : e105 x := Classical.byContradiction fun n105 => c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280
  let n113 : ¬ e113 x := fun p113 => c1018 h p105 p113
  let n296 : ¬ e296 x := fun p296 => c2642 h p105 p187 p296
  c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300

theorem c4898 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e293 x) → (¬ e291 x) → (¬ e187 x) → (¬ e185 x) → (¬ e105 x) → (¬ e294 x) → (¬ e292 x) → (¬ e183 x) → (¬ e181 x) → (¬ e107 x) → (¬ e103 x) → (¬ e101 x) → (¬ e282 x) → (¬ e281 x) → (¬ e163 x) → (¬ e161 x) → False :=
  fun p95 n293 n291 n187 n185 n105 n294 n292 n183 n181 n107 n103 n101 n282 n281 n163 n161 =>
  let n81 : ¬ e81 x := fun p81 => c760 h p81 p95
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c4899 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → (¬ e141 x) → (¬ e76 x) → (¬ e153 x) → (¬ e143 x) → (¬ e42 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e282 x) → (¬ e304 x) → e151 x → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p197 n141 n76 n153 n143 n42 n318 n314 n312 n306 n282 n304 p151 n63 n79 n117 =>
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n281 : ¬ e281 x := fun p281 => c1678 h p151 p281
  let n220 : ¬ e220 x := fun p220 => c1666 h p151 p220
  let n163 : ¬ e163 x := fun p163 => c1650 h p151 p163
  let n161 : ¬ e161 x := fun p161 => c1648 h p151 p161
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n52 : ¬ e52 x := fun p52 => c428 h p52 p197
  let n54 : ¬ e54 x := fun p54 => c456 h p54 p197
  let n55 : ¬ e55 x := fun p55 => c477 h p55 p197
  let n56 : ¬ e56 x := fun p56 => c489 h p56 p197
  let n69 : ¬ e69 x := fun p69 => c617 h p69 p197
  let n75 : ¬ e75 x := fun p75 => c687 h p75 p197
  let n101 : ¬ e101 x := fun p101 => c938 h p101 p197
  let n103 : ¬ e103 x := fun p103 => c986 h p103 p197
  let n104 : ¬ e104 x := fun p104 => c1013 h p104 p197
  let n107 : ¬ e107 x := fun p107 => c1037 h p107 p197
  let n145 : ¬ e145 x := fun p145 => c1601 h p145 p197
  let n181 : ¬ e181 x := fun p181 => c1941 h p181 p197
  let n183 : ¬ e183 x := fun p183 => c1973 h p183 p197
  let n193 : ¬ e193 x := fun p193 => c2055 h p193 p197
  let n195 : ¬ e195 x := fun p195 => c2065 h p195 p197
  let n292 : ¬ e292 x := fun p292 => c2077 h p197 p292
  let n294 : ¬ e294 x := fun p294 => c2078 h p197 p294
  let p317 : e317 x := Classical.byContradiction fun n317 => c4047 h n317 n195 n193 n181 n145 n183 n318 n314 n312 n306 n304 n143 n141 p151 n303 n153
  let n105 : ¬ e105 x := fun p105 => c1024 h p105 p317
  let n113 : ¬ e113 x := fun p113 => c1103 h p113 p317
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  let n291 : ¬ e291 x := fun p291 => c2197 h p291 p317
  let n293 : ¬ e293 x := fun p293 => c2202 h p293 p317
  let n93 : ¬ e93 x := fun p93 => c2620 h p93 p197 p317
  let n43 : ¬ e43 x := fun p43 => c2480 h p43 p197 p317
  let n96 : ¬ e96 x := fun p96 => c2636 h p96 p197 p317
  let n95 : ¬ e95 x := fun p95 => c4898 h p95 n293 n291 n187 n185 n105 n294 n292 n183 n181 n107 n103 n101 n282 n281 n163 n161
  let p109 : e109 x := Classical.byContradiction fun n109 => c4892 h p197 n109 n141 n76 n43 n95 n153 n143 n42 n318 n314 n312 n306 n282 n304 p151 n63 n79 n117
  let p94 : e94 x := Classical.byContradiction fun n94 => c4872 h n52 n104 n42 n94 n101 n78 n96 n159 n95 n120 p109 n93 n75 n54 n119 n56 n76 n117
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n44 : ¬ e44 x := fun p44 => c339 h p44 p109
  let n41 : ¬ e41 x := fun p41 => c258 h p41 p94
  c4052 h n39 n40 n96 n93 n113 n104 n103 n101 n69 n56 n55 n54 n52 n75 n43 n95 n44 n220 n159 n120 n119 n116 n115 n112 n111 n80 n78 n72 n66 n79 n41 n76 n117 n63 n42

theorem c4900 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → (¬ e64 x) → (¬ e109 x) → e183 x → (¬ e199 x) → (¬ e76 x) → (¬ e157 x) → e302 x → e151 x → (¬ e137 x) → (¬ e309 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p10 n64 n109 p183 n199 n76 n157 p302 p151 n137 n309 n79 n117 =>
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n296 : ¬ e296 x := fun p296 => c2287 h p10 p151 p296
  let n256 : ¬ e256 x := fun p256 => c2286 h p10 p151 p256
  c3925 h p183 n199 n256 n296 n295 n255 n191 n189 n179 n177 n159 n119 n115 n111 n79 n73 n309 n109 n64 n137 p302 n157 n76 n117

theorem c4901 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e296 x) → (¬ e37 x) → (¬ e64 x) → (¬ e34 x) → (¬ e109 x) → e183 x → (¬ e197 x) → (¬ e199 x) → (¬ e76 x) → (¬ e157 x) → e302 x → e151 x → (¬ e137 x) → (¬ e309 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n296 n37 n64 n34 n109 p183 n197 n199 n76 n157 p302 p151 n137 n309 n79 n117 =>
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let p145 : e145 x := Classical.byContradiction fun n145 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n58 : ¬ e58 x := fun p58 => c506 h p58 p145
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n61 : ¬ e61 x := fun p61 => c535 h p61 p183
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n245 : ¬ e245 x := fun p245 => c1668 h p151 p245
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let p256 : e256 x := Classical.byContradiction fun n256 => c3925 h p183 n199 n256 n296 n295 n255 n191 n189 n179 n177 n159 n119 n115 n111 n79 n73 n309 n109 n64 n137 p302 n157 n76 n117
  let n70 : ¬ e70 x := fun p70 => c4884 h p70 n109 n195 n199 n300 n298 n297 n197 n193 n296 p151 n117
  let n246 : ¬ e246 x := fun p246 => c2147 h p246 p256
  c54 h n34 n169 n245 n37 n171 n246 n58 n185 n253 n61 n187 n254 n70 n193 n257 n73 n195 n258

theorem c4903 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e296 x) → (¬ e37 x) → (¬ e64 x) → (¬ e109 x) → e183 x → (¬ e197 x) → (¬ e199 x) → (¬ e76 x) → (¬ e157 x) → e302 x → e151 x → (¬ e137 x) → (¬ e309 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n296 n37 n64 n109 p183 n197 n199 n76 n157 p302 p151 n137 n309 n79 n117 =>
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let p145 : e145 x := Classical.byContradiction fun n145 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n259 : ¬ e259 x := fun p259 => c1608 h p145 p259
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n58 : ¬ e58 x := fun p58 => c506 h p58 p145
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n61 : ¬ e61 x := fun p61 => c535 h p61 p183
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let p256 : e256 x := Classical.byContradiction fun n256 => c3925 h p183 n199 n256 n296 n295 n255 n191 n189 n179 n177 n159 n119 n115 n111 n79 n73 n309 n109 n64 n137 p302 n157 n76 n117
  let p34 : e34 x := Classical.byContradiction fun n34 => c4901 h n296 n37 n64 n34 n109 p183 n197 n199 n76 n157 p302 p151 n137 n309 n79 n117
  let n250 : ¬ e250 x := fun p250 => c2151 h p250 p256
  let n46 : ¬ e46 x := fun p46 => c162 h p34 p46
  let n49 : ¬ e49 x := fun p49 => c163 h p34 p49
  c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260

theorem c4904 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e109 x) → e183 x → (¬ e197 x) → (¬ e199 x) → (¬ e76 x) → (¬ e13 x) → (¬ e157 x) → e302 x → e151 x → (¬ e137 x) → (¬ e309 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n64 n109 p183 n197 n199 n76 n13 n157 p302 p151 n137 n309 n79 n117 =>
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let p145 : e145 x := Classical.byContradiction fun n145 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n259 : ¬ e259 x := fun p259 => c1608 h p145 p259
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n58 : ¬ e58 x := fun p58 => c506 h p58 p145
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n61 : ¬ e61 x := fun p61 => c535 h p61 p183
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n245 : ¬ e245 x := fun p245 => c1668 h p151 p245
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n10 : ¬ e10 x := fun p10 => c4900 h p10 n64 n109 p183 n199 n76 n157 p302 p151 n137 n309 n79 n117
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n37 : ¬ e37 x := fun p37 => c2300 h p11 p37 p302
  let p296 : e296 x := Classical.byContradiction fun n296 => c4903 h n296 n37 n64 n109 p183 n197 n199 n76 n157 p302 p151 n137 n309 n79 n117
  let n246 : ¬ e246 x := fun p246 => c2148 h p246 p296
  let n70 : ¬ e70 x := fun p70 => c2534 h p70 p183 p296
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let p34 : e34 x := Classical.byContradiction fun n34 => c54 h n34 n169 n245 n37 n171 n246 n58 n185 n253 n61 n187 n254 n70 n193 n257 n73 n195 n258
  let n250 : ¬ e250 x := fun p250 => c2151 h p250 p256
  let n46 : ¬ e46 x := fun p46 => c162 h p34 p46
  let n49 : ¬ e49 x := fun p49 => c163 h p34 p49
  c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260

theorem c4905 {x : ℕ → ℤ} (h : OddEvenBad x) : e180 x → (¬ e13 x) → e151 x → False :=
  fun p180 n13 p151 =>
  let n10 : ¬ e10 x := fun p10 => c2285 h p10 p151 p180
  let n11 : ¬ e11 x := fun p11 => c2311 h p11 p151 p180
  c2773 h n11 n10 n13

theorem c4906 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n141 n76 n157 n42 p151 n63 n137 n135 n309 n308 n117 =>
  let n13 : ¬ e13 x := fun p13 => c4897 h p13 n157 n42 p151 n63 n137 n135 n309 n308 n117
  let n180 : ¬ e180 x := fun p180 => c4905 h p180 n13 p151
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
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n178 : ¬ e178 x := fun p178 => c1659 h p151 p178
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  let n197 : ¬ e197 x := fun p197 => c4899 h p197 n141 n76 n153 n143 n42 n318 n314 n312 n306 n282 n304 p151 n63 n79 n117
  let p183 : e183 x := Classical.byContradiction fun n183 => c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n186 : ¬ e186 x := fun p186 => c1968 h p183 p186
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n188 : ¬ e188 x := fun p188 => c1970 h p183 p188
  let n200 : ¬ e200 x := fun p200 => c1975 h p183 p200
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let p145 : e145 x := Classical.byContradiction fun n145 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n198 : ¬ e198 x := fun p198 => c1602 h p145 p198
  let n109 : ¬ e109 x := fun p109 => c3751 h p145 n197 p302 n304 n255 n249 n179 n167 n155 n127 n73 n191 n153 n125 n177 n165 n303 n76 p109
  let p64 : e64 x := Classical.byContradiction fun n64 => c4904 h n64 n109 p183 n197 n199 n76 n13 n157 p302 p151 n137 n309 n79 n117
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n48 : ¬ e48 x := fun p48 => c381 h p48 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n57 : ¬ e57 x := fun p57 => c493 h p57 p64
  let n60 : ¬ e60 x := fun p60 => c518 h p60 p64
  let n75 : ¬ e75 x := fun p75 => c4147 h p183 p302 n249 n199 n179 n177 p75 n159 n309 n137 n49 n79 n157 n76 n46
  c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200

theorem c4907 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → (¬ e109 x) → (¬ e298 x) → (¬ e195 x) → (¬ e199 x) → (¬ e64 x) → (¬ e300 x) → (¬ e260 x) → (¬ e258 x) → (¬ e297 x) → (¬ e259 x) → (¬ e257 x) → (¬ e197 x) → (¬ e193 x) → (¬ e76 x) → e151 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun p10 n109 n298 n195 n199 n64 n300 n260 n258 n297 n259 n257 n197 n193 n76 p151 n79 n117 =>
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n296 : ¬ e296 x := fun p296 => c2287 h p10 p151 p296
  let n256 : ¬ e256 x := fun p256 => c2286 h p10 p151 p256
  let n70 : ¬ e70 x := fun p70 => c4884 h p70 n109 n195 n199 n300 n298 n297 n197 n193 n296 p151 n117
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c4908 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e109 x) → e187 x → (¬ e199 x) → (¬ e300 x) → (¬ e297 x) → (¬ e197 x) → (¬ e193 x) → e151 x → (¬ e117 x) → False :=
  fun p70 n109 p187 n199 n300 n297 n197 n193 p151 n117 =>
  let n298 : ¬ e298 x := fun p298 => c2016 h p187 p298
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let p296 : e296 x := Classical.byContradiction fun n296 => c4884 h p70 n109 n195 n199 n300 n298 n297 n197 n193 n296 p151 n117
  c2535 h p70 p187 p296

theorem c4910 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e70 x) → (¬ e252 x) → (¬ e43 x) → (¬ e31 x) → (¬ e195 x) → (¬ e199 x) → (¬ e260 x) → (¬ e258 x) → (¬ e183 x) → (¬ e259 x) → (¬ e257 x) → (¬ e251 x) → (¬ e197 x) → (¬ e193 x) → (¬ e181 x) → (¬ e55 x) → (¬ e52 x) → (¬ e76 x) → e151 x → (¬ e79 x) → False :=
  fun n40 n70 n252 n43 n31 n195 n199 n260 n258 n183 n259 n257 n251 n197 n193 n181 n55 n52 n76 p151 n79 =>
  let n247 : ¬ e247 x := fun p247 => c1669 h p151 p247
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let p28 : e28 x := Classical.byContradiction fun n28 => c4876 h n252 n195 n70 n199 n260 n258 n183 n259 n257 n251 n197 n193 n181 n55 n52 n40 n28 n76 n31 n43 p151 n79
  let p248 : e248 x := Classical.byContradiction fun n248 => c53 h n40 n173 n247 n43 n175 n248 n52 n181 n251 n55 n183 n252 n76 n197 n259 n79 n199 n260
  c2420 h p28 p151 p248

theorem c4911 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → e187 x → (¬ e199 x) → (¬ e64 x) → e141 x → (¬ e76 x) → (¬ e13 x) → e302 x → e151 x → (¬ e79 x) → (¬ e117 x) → False :=
  fun n109 p187 n199 n64 p141 n76 n13 p302 p151 n79 n117 =>
  let n298 : ¬ e298 x := fun p298 => c2016 h p187 p298
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n300 : ¬ e300 x := fun p300 => c2678 h p141 p300 p302
  let n260 : ¬ e260 x := fun p260 => c2677 h p141 p260 p302
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n183 : ¬ e183 x := fun p183 => c2672 h p141 p183 p302
  let n297 : ¬ e297 x := fun p297 => c1548 h p141 p297
  let n259 : ¬ e259 x := fun p259 => c1540 h p141 p259
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n197 : ¬ e197 x := fun p197 => c1531 h p141 p197
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n55 : ¬ e55 x := fun p55 => c470 h p55 p141
  let n52 : ¬ e52 x := fun p52 => c424 h p52 p141
  let n243 : ¬ e243 x := fun p243 => c1667 h p151 p243
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n10 : ¬ e10 x := fun p10 => c4907 h p10 n109 n298 n195 n199 n64 n300 n260 n258 n297 n259 n257 n197 n193 n76 p151 n79 n117
  let n31 : ¬ e31 x := fun p31 => c3331 h p31 n10 p302
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n43 : ¬ e43 x := fun p43 => c2301 h p11 p43 p302
  let n252 : ¬ e252 x := fun p252 => c2310 h p11 p141 p252
  let n70 : ¬ e70 x := fun p70 => c4908 h p70 n109 p187 n199 n300 n297 n197 n193 p151 n117
  let p40 : e40 x := Classical.byContradiction fun n40 => c4910 h n40 n70 n252 n43 n31 n195 n199 n260 n258 n183 n259 n257 n251 n197 n193 n181 n55 n52 n76 p151 n79
  let n28 : ¬ e28 x := fun p28 => c119 h p28 p40
  let n244 : ¬ e244 x := fun p244 => c2456 h p40 p151 p244
  c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258

theorem c4912 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n76 n157 n42 p151 n63 n137 n135 n309 n308 n117 =>
  let n13 : ¬ e13 x := fun p13 => c4897 h p13 n157 n42 p151 n63 n137 n135 n309 n308 n117
  let n153 : ¬ e153 x := fun p153 => c4887 h p153 n157 p151 n135 n308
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
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p141 : e141 x := Classical.byContradiction fun n141 => c4906 h n141 n76 n157 n42 p151 n63 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c424 h p52 p141
  let n55 : ¬ e55 x := fun p55 => c470 h p55 p141
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n197 : ¬ e197 x := fun p197 => c1531 h p141 p197
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n259 : ¬ e259 x := fun p259 => c1540 h p141 p259
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  let n319 : ¬ e319 x := fun p319 => c1554 h p141 p319
  let n183 : ¬ e183 x := fun p183 => c2672 h p141 p183 p302
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n260 : ¬ e260 x := fun p260 => c2677 h p141 p260 p302
  let n64 : ¬ e64 x := fun p64 => c4885 h p64 p141 n76 n157 p151 n137 n79
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let p109 : e109 x := Classical.byContradiction fun n109 => c4911 h n109 p187 n199 n64 p141 n76 n13 p302 p151 n79 n117
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n10 : ¬ e10 x := fun p10 => c2286 h p10 p151 p256
  let n31 : ¬ e31 x := fun p31 => c3331 h p31 n10 p302
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let p252 : e252 x := Classical.byContradiction fun n252 => c4910 h n40 n70 n252 n43 n31 n195 n199 n260 n258 n183 n259 n257 n251 n197 n193 n181 n55 n52 n76 p151 n79
  c2310 h p11 p141 p252

theorem c4913 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → e76 x → (¬ e157 x) → e151 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n141 p76 n157 p151 n137 n135 n309 n308 n117 =>
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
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
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n289 : ¬ e289 x := fun p289 => c1680 h p151 p289
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  let p95 : e95 x := Classical.byContradiction fun n95 => c4896 h n141 p76 n95 n157 p151 n137 n135 n309 n308 n117
  let p183 : e183 x := Classical.byContradiction fun n183 => c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let n313 : ¬ e313 x := fun p313 => c3731 h p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n99 : ¬ e99 x := fun p99 => c846 h p95 p99
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n290 : ¬ e290 x := fun p290 => c2596 h p76 p183 p290
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let p105 : e105 x := Classical.byContradiction fun n105 => c3899 h p183 n294 n290 n99 n97 n107 n105 n299 n197 n185 n300 n289 n199 n179 n177 n119 n117
  c1019 h p105 p145

theorem c4914 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e39 x → e151 x → (¬ e63 x) → False :=
  fun p31 p39 p151 n63 =>
  let n65 : ¬ e65 x := fun p65 => c180 h p39 p65
  let n64 : ¬ e64 x := fun p64 => c179 h p39 p64
  let n48 : ¬ e48 x := fun p48 => c177 h p39 p48
  let n47 : ¬ e47 x := fun p47 => c176 h p39 p47
  let n46 : ¬ e46 x := fun p46 => c175 h p39 p46
  let n45 : ¬ e45 x := fun p45 => c174 h p39 p45
  let n35 : ¬ e35 x := fun p35 => c164 h p35 p39
  let n34 : ¬ e34 x := fun p34 => c159 h p34 p39
  let n33 : ¬ e33 x := fun p33 => c158 h p33 p39
  let n68 : ¬ e68 x := fun p68 => c605 h p68 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n36 : ¬ e36 x := fun p36 => c142 h p31 p36
  let n37 : ¬ e37 x := fun p37 => c143 h p31 p37
  let n38 : ¬ e38 x := fun p38 => c144 h p31 p38
  let n49 : ¬ e49 x := fun p49 => c147 h p31 p49
  let n50 : ¬ e50 x := fun p50 => c148 h p31 p50
  c3022 h n38 n33 n66 n68 n36 n34 n35 n37 n45 n46 n47 n48 n49 n50 n64 n63 n65

theorem c4915 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n157 n42 p151 n63 n137 n135 n309 n308 n117 =>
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
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n280 : ¬ e280 x := fun p280 => c1677 h p151 p280
  let n269 : ¬ e269 x := fun p269 => c1675 h p151 p269
  let n243 : ¬ e243 x := fun p243 => c1667 h p151 p243
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n190 : ¬ e190 x := fun p190 => c1662 h p151 p190
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n174 : ¬ e174 x := fun p174 => c1656 h p151 p174
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n153 : ¬ e153 x := fun p153 => c4887 h p153 n157 p151 n135 n308
  let n13 : ¬ e13 x := fun p13 => c4897 h p13 n157 n42 p151 n63 n137 n135 n309 n308 n117
  let p76 : e76 x := Classical.byContradiction fun n76 => c4912 h n76 n157 n42 p151 n63 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c419 h p52 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n198 : ¬ e198 x := fun p198 => c700 h p76 p198
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n109 : ¬ e109 x := fun p109 => c3798 h p76 n119 p109
  let p141 : e141 x := Classical.byContradiction fun n141 => c4913 h n141 p76 n157 p151 n137 n135 n309 n308 n117
  let n55 : ¬ e55 x := fun p55 => c470 h p55 p141
  let n107 : ¬ e107 x := fun p107 => c1033 h p107 p141
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n182 : ¬ e182 x := fun p182 => c1526 h p141 p182
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n194 : ¬ e194 x := fun p194 => c1530 h p141 p194
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n273 : ¬ e273 x := fun p273 => c1541 h p141 p273
  let n274 : ¬ e274 x := fun p274 => c1542 h p141 p274
  let n297 : ¬ e297 x := fun p297 => c1548 h p141 p297
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  let n183 : ¬ e183 x := fun p183 => c2672 h p141 p183 p302
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n200 : ¬ e200 x := fun p200 => c2675 h p141 p200 p302
  let n300 : ¬ e300 x := fun p300 => c2678 h p141 p300 p302
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n196 : ¬ e196 x := fun p196 => c2014 h p187 p196
  let n298 : ¬ e298 x := fun p298 => c2016 h p187 p298
  let n176 : ¬ e176 x := fun p176 => c2591 h p76 p176 p187
  let p192 : e192 x := Classical.byContradiction fun n192 => c35 h n63 n189 n190 n66 n191 n192 n69 n193 n194 n72 n195 n196 n75 n197 n198 n78 n199 n200
  let n296 : ¬ e296 x := fun p296 => c2053 h p192 p296
  let n11 : ¬ e11 x := fun p11 => c2312 h p11 p151 p192
  let p113 : e113 x := Classical.byContradiction fun n113 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let n105 : ¬ e105 x := fun p105 => c1018 h p105 p113
  let n208 : ¬ e208 x := fun p208 => c2574 h p76 p113 p208
  let n270 : ¬ e270 x := fun p270 => c2644 h p113 p141 p270
  let n184 : ¬ e184 x := fun p184 => c2284 h p10 p141 p184
  let p39 : e39 x := Classical.byContradiction fun n39 => c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200
  let n28 : ¬ e28 x := fun p28 => c118 h p28 p39
  let n40 : ¬ e40 x := fun p40 => c173 h p39 p40
  let n64 : ¬ e64 x := fun p64 => c179 h p39 p64
  let n85 : ¬ e85 x := fun p85 => c182 h p39 p85
  let n93 : ¬ e93 x := fun p93 => c185 h p39 p93
  let n97 : ¬ e97 x := fun p97 => c186 h p39 p97
  let n203 : ¬ e203 x := fun p203 => c200 h p39 p203
  let n207 : ¬ e207 x := fun p207 => c201 h p39 p207
  let n215 : ¬ e215 x := fun p215 => c202 h p39 p215
  let n204 : ¬ e204 x := fun p204 => c2447 h p39 p151 p204
  let p99 : e99 x := Classical.byContradiction fun n99 => c3634 h n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280
  let n87 : ¬ e87 x := fun p87 => c775 h p87 p99
  let n95 : ¬ e95 x := fun p95 => c846 h p95 p99
  let n31 : ¬ e31 x := fun p31 => c4914 h p31 p39 p151 n63
  let p43 : e43 x := Classical.byContradiction fun n43 => c3035 h n204 n215 n28 n216 n85 n31 n40 n93 n208 n43 n95 n87 n64 n109 n203 n111 n207
  let n4 : ¬ e4 x := fun p4 => c2263 h p4 p43 p151
  let n15 : ¬ e15 x := fun p15 => c2351 h p15 p43 p302
  let p8 : e8 x := Classical.byContradiction fun n8 => c5 h n4 n8 n11 n13 n15
  let n252 : ¬ e252 x := fun p252 => c2270 h p8 p113 p252
  let n244 : ¬ e244 x := fun p244 => c2268 h p8 p43 p244
  c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258

theorem c4916 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → (¬ e30 x) → (¬ e39 x) → (¬ e109 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e75 x) → (¬ e69 x) → (¬ e54 x) → (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e117 x) → False :=
  fun p44 n30 n39 n109 n113 n104 n103 n101 n75 n69 n54 n42 p151 n63 n117 =>
  let n87 : ¬ e87 x := fun p87 => c333 h p44 p87
  let n93 : ¬ e93 x := fun p93 => c335 h p44 p93
  let n95 : ¬ e95 x := fun p95 => c337 h p44 p95
  let n96 : ¬ e96 x := fun p96 => c338 h p44 p96
  c4889 h p44 n87 n30 n39 n96 n93 n113 n104 n103 n101 n75 n69 n54 n109 n95 n42 p151 n63 n117

theorem c4917 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e81 x) → (¬ e291 x) → (¬ e95 x) → (¬ e93 x) → (¬ e185 x) → (¬ e83 x) → (¬ e39 x) → (¬ e199 x) → (¬ e300 x) → (¬ e294 x) → (¬ e292 x) → (¬ e187 x) → (¬ e183 x) → (¬ e299 x) → (¬ e198 x) → (¬ e197 x) → (¬ e107 x) → (¬ e105 x) → (¬ e103 x) → (¬ e101 x) → (¬ e75 x) → (¬ e54 x) → (¬ e42 x) → (¬ e282 x) → (¬ e287 x) → (¬ e281 x) → (¬ e175 x) → (¬ e174 x) → (¬ e173 x) → (¬ e163 x) → (¬ e161 x) → (¬ e119 x) → (¬ e78 x) → (¬ e117 x) → False :=
  fun p193 n81 n291 n95 n93 n185 n83 n39 n199 n300 n294 n292 n187 n183 n299 n198 n197 n107 n105 n103 n101 n75 n54 n42 n282 n287 n281 n175 n174 n173 n163 n161 n119 n78 n117 =>
  let n181 : ¬ e181 x := fun p181 => c1939 h p181 p193
  let n184 : ¬ e184 x := fun p184 => c1996 h p184 p193
  let n200 : ¬ e200 x := fun p200 => c2057 h p193 p200
  let p288 : e288 x := Classical.byContradiction fun n288 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let p293 : e293 x := Classical.byContradiction fun n293 => c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294
  let n176 : ¬ e176 x := fun p176 => c1895 h p176 p288
  let n182 : ¬ e182 x := fun p182 => c1962 h p182 p293
  c3034 h n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200

theorem c4918 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e193 x) → (¬ e185 x) → (¬ e195 x) → (¬ e187 x) → (¬ e183 x) → (¬ e317 x) → (¬ e153 x) → (¬ e147 x) → (¬ e145 x) → (¬ e143 x) → (¬ e141 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e304 x) → e151 x → False :=
  fun n193 n185 n195 n187 n183 n317 n153 n147 n145 n143 n141 n318 n314 n312 n306 n304 p151 =>
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let p181 : e181 x := Classical.byContradiction fun n181 => c4047 h n317 n195 n193 n181 n145 n183 n318 n314 n312 n306 n304 n143 n141 p151 n303 n153
  let p313 : e313 x := Classical.byContradiction fun n313 => c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318
  c1953 h p181 p313

theorem c4919 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e77 x) → e157 x → e151 x → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p41 n77 p157 p151 n63 n79 n117 =>
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n220 : ¬ e220 x := fun p220 => c1666 h p151 p220
  let n218 : ¬ e218 x := fun p218 => c1665 h p151 p218
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let p46 : e46 x := Classical.byContradiction fun n46 => c4035 h p151 n77 p157 p41 n76 n117 n46 n63
  let p64 : e64 x := Classical.byContradiction fun n64 => c4195 h n109 n64 n113 n70 n69 n75 n220 n218 n216 n120 n119 n116 n115 n112 n111 n80 n78 n72 n79 p41 n76 n117 n63
  c371 h p46 p64

theorem c4920 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e185 x) → (¬ e81 x) → (¬ e291 x) → (¬ e95 x) → (¬ e93 x) → (¬ e83 x) → (¬ e39 x) → (¬ e199 x) → (¬ e195 x) → (¬ e300 x) → (¬ e294 x) → (¬ e292 x) → (¬ e187 x) → (¬ e183 x) → (¬ e317 x) → (¬ e299 x) → (¬ e198 x) → (¬ e197 x) → (¬ e153 x) → (¬ e147 x) → (¬ e145 x) → (¬ e143 x) → (¬ e141 x) → (¬ e107 x) → (¬ e105 x) → (¬ e103 x) → (¬ e101 x) → (¬ e75 x) → (¬ e54 x) → (¬ e42 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e282 x) → (¬ e304 x) → e151 x → (¬ e117 x) → False :=
  fun n185 n81 n291 n95 n93 n83 n39 n199 n195 n300 n294 n292 n187 n183 n317 n299 n198 n197 n153 n147 n145 n143 n141 n107 n105 n103 n101 n75 n54 n42 n318 n314 n312 n306 n282 n304 p151 n117 =>
  let n287 : ¬ e287 x := fun p287 => c1679 h p151 p287
  let n281 : ¬ e281 x := fun p281 => c1678 h p151 p281
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n174 : ¬ e174 x := fun p174 => c1656 h p151 p174
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n163 : ¬ e163 x := fun p163 => c1650 h p151 p163
  let n161 : ¬ e161 x := fun p161 => c1648 h p151 p161
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let p193 : e193 x := Classical.byContradiction fun n193 => c4918 h n193 n185 n195 n187 n183 n317 n153 n147 n145 n143 n141 n318 n314 n312 n306 n304 p151
  c4917 h p193 n81 n291 n95 n93 n185 n83 n39 n199 n300 n294 n292 n187 n183 n299 n198 n197 n107 n105 n103 n101 n75 n54 n42 n282 n287 n281 n175 n174 n173 n163 n161 n119 n78 n117

theorem c4921 {x : ℕ → ℤ} (h : OddEvenBad x) : e185 x → (¬ e195 x) → (¬ e183 x) → (¬ e317 x) → (¬ e153 x) → (¬ e145 x) → (¬ e143 x) → (¬ e141 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e304 x) → e151 x → False :=
  fun p185 n195 n183 n317 n153 n145 n143 n141 n318 n314 n312 n306 n304 p151 =>
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n181 : ¬ e181 x := fun p181 => c1935 h p181 p185
  let n193 : ¬ e193 x := fun p193 => c2003 h p185 p193
  c4047 h n317 n195 n193 n181 n145 n183 n318 n314 n312 n306 n304 n143 n141 p151 n303 n153

theorem c4922 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → (¬ e13 x) → (¬ e77 x) → e157 x → (¬ e42 x) → e302 x → (¬ e304 x) → e151 x → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p10 n13 n77 p157 n42 p302 n304 p151 n63 n79 n117 =>
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n145 : ¬ e145 x := fun p145 => c1597 h p145 p157
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n317 : ¬ e317 x := fun p317 => c2694 h p151 p157 p317
  let n183 : ¬ e183 x := fun p183 => c2712 h p157 p183 p302
  let n195 : ¬ e195 x := fun p195 => c2714 h p157 p195 p302
  let n185 : ¬ e185 x := fun p185 => c4921 h p185 n195 n183 n317 n153 n145 n143 n141 n318 n314 n312 n306 n304 p151
  let n41 : ¬ e41 x := fun p41 => c4919 h p41 n77 p157 p151 n63 n79 n117
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n39 : ¬ e39 x := fun p39 => c4888 h p39 n113 n75 n70 n69 n109 n76 p151 n63 n79 n117
  let n199 : ¬ e199 x := fun p199 => c2715 h p157 p199 p302
  let n300 : ¬ e300 x := fun p300 => c2720 h p157 p300 p302
  let n294 : ¬ e294 x := fun p294 => c2719 h p157 p294 p302
  let n292 : ¬ e292 x := fun p292 => c2718 h p157 p292 p302
  let n187 : ¬ e187 x := fun p187 => c2713 h p157 p187 p302
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n198 : ¬ e198 x := fun p198 => c1752 h p157 p198
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n147 : ¬ e147 x := fun p147 => c1621 h p147 p157
  let n107 : ¬ e107 x := fun p107 => c1036 h p107 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n74 : ¬ e74 x := fun p74 => c681 h p74 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n68 : ¬ e68 x := fun p68 => c605 h p68 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n83 : ¬ e83 x := fun p83 => c2272 h p10 p83 p302
  let n30 : ¬ e30 x := fun p30 => c2271 h p10 p30 p302
  let n44 : ¬ e44 x := fun p44 => c4916 h p44 n30 n39 n109 n113 n104 n103 n101 n75 n69 n54 n42 p151 n63 n117
  let p43 : e43 x := Classical.byContradiction fun n43 => c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63
  let n93 : ¬ e93 x := fun p93 => c305 h p43 p93
  let n95 : ¬ e95 x := fun p95 => c306 h p43 p95
  let n4 : ¬ e4 x := fun p4 => c2263 h p4 p43 p151
  let n11 : ¬ e11 x := fun p11 => c2301 h p11 p43 p302
  let n15 : ¬ e15 x := fun p15 => c2351 h p15 p43 p302
  let n291 : ¬ e291 x := fun p291 => c2476 h p43 p157 p291
  let p8 : e8 x := Classical.byContradiction fun n8 => c5 h n4 n8 n11 n13 n15
  let p81 : e81 x := Classical.byContradiction fun n81 => c4920 h n185 n81 n291 n95 n93 n83 n39 n199 n195 n300 n294 n292 n187 n183 n317 n299 n198 n197 n153 n147 n145 n143 n141 n107 n105 n103 n101 n75 n54 n42 n318 n314 n312 n306 n282 n304 p151 n117
  c2269 h p8 p81 p151

theorem c4923 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → (¬ e41 x) → (¬ e109 x) → (¬ e77 x) → (¬ e53 x) → (¬ e113 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e76 x) → (¬ e75 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e42 x) → e302 x → e151 x → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p11 n41 n109 n77 n53 n113 n104 n103 n101 n76 n75 n70 n69 n56 n55 n54 n52 n42 p302 p151 n63 n79 n117 =>
  let n39 : ¬ e39 x := fun p39 => c4888 h p39 n113 n75 n70 n69 n109 n76 p151 n63 n79 n117
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n74 : ¬ e74 x := fun p74 => c681 h p74 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n68 : ¬ e68 x := fun p68 => c605 h p68 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n43 : ¬ e43 x := fun p43 => c2301 h p11 p43 p302
  let n30 : ¬ e30 x := fun p30 => c2296 h p11 p30 p302
  let p44 : e44 x := Classical.byContradiction fun n44 => c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63
  c4916 h p44 n30 n39 n109 n113 n104 n103 n101 n75 n69 n54 n42 p151 n63 n117

theorem c4924 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → (¬ e77 x) → e157 x → (¬ e42 x) → e302 x → (¬ e304 x) → e151 x → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p10 n77 p157 n42 p302 n304 p151 n63 n79 n117 =>
  let n41 : ¬ e41 x := fun p41 => c4919 h p41 n77 p157 p151 n63 n79 n117
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n39 : ¬ e39 x := fun p39 => c4888 h p39 n113 n75 n70 n69 n109 n76 p151 n63 n79 n117
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n74 : ¬ e74 x := fun p74 => c681 h p74 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n68 : ¬ e68 x := fun p68 => c605 h p68 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n30 : ¬ e30 x := fun p30 => c2271 h p10 p30 p302
  let p13 : e13 x := Classical.byContradiction fun n13 => c4922 h p10 n13 n77 p157 n42 p302 n304 p151 n63 n79 n117
  let n44 : ¬ e44 x := fun p44 => c4916 h p44 n30 n39 n109 n113 n104 n103 n101 n75 n69 n54 n42 p151 n63 n117
  let n43 : ¬ e43 x := fun p43 => c2317 h p13 p43 p302
  c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63

theorem c4925 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e42 x) → e151 x → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun n42 p151 n63 n137 n135 n309 n308 n117 p1 =>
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
  let n220 : ¬ e220 x := fun p220 => c1666 h p151 p220
  let n218 : ¬ e218 x := fun p218 => c1665 h p151 p218
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n120 : ¬ e120 x := fun p120 => c1176 h p120 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n116 : ¬ e116 x := fun p116 => c1133 h p116 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n112 : ¬ e112 x := fun p112 => c1082 h p112 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n80 : ¬ e80 x := fun p80 => c750 h p80 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n74 : ¬ e74 x := fun p74 => c681 h p74 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n68 : ¬ e68 x := fun p68 => c605 h p68 p151
  let n66 : ¬ e66 x := fun p66 => c574 h p66 p151
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p157 : e157 x := Classical.byContradiction fun n157 => c4915 h n157 n42 p151 n63 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n145 : ¬ e145 x := fun p145 => c1597 h p145 p157
  let n147 : ¬ e147 x := fun p147 => c1621 h p147 p157
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n77 : ¬ e77 x := fun p77 => c2257 h p1 p77 p157
  let n317 : ¬ e317 x := fun p317 => c2694 h p151 p157 p317
  let n183 : ¬ e183 x := fun p183 => c2712 h p157 p183 p302
  let n187 : ¬ e187 x := fun p187 => c2713 h p157 p187 p302
  let n195 : ¬ e195 x := fun p195 => c2714 h p157 p195 p302
  let n109 : ¬ e109 x := fun p109 => c3705 h p157 n119 p109 n117
  let n39 : ¬ e39 x := fun p39 => c4888 h p39 n113 n75 n70 n69 n109 n76 p151 n63 n79 n117
  let n41 : ¬ e41 x := fun p41 => c4919 h p41 n77 p157 p151 n63 n79 n117
  let n185 : ¬ e185 x := fun p185 => c4921 h p185 n195 n183 n317 n153 n145 n143 n141 n318 n314 n312 n306 n304 p151
  let p193 : e193 x := Classical.byContradiction fun n193 => c4918 h n193 n185 n195 n187 n183 n317 n153 n147 n145 n143 n141 n318 n314 n312 n306 n304 p151
  let n11 : ¬ e11 x := fun p11 => c4923 h p11 n41 n109 n77 n53 n113 n104 n103 n101 n76 n75 n70 n69 n56 n55 n54 n52 n42 p302 p151 n63 n79 n117
  let n10 : ¬ e10 x := fun p10 => c4924 h p10 n77 p157 n42 p302 n304 p151 n63 n79 n117
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n95 : ¬ e95 x := fun p95 => c2323 h p13 p95 p302
  let n43 : ¬ e43 x := fun p43 => c2317 h p13 p43 p302
  let n217 : ¬ e217 x := fun p217 => c2348 h p13 p193 p217
  let p44 : e44 x := Classical.byContradiction fun n44 => c4169 h n109 n44 n42 n119 n112 n111 n79 n68 n66 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n41 n43 n76 n117 n63
  let n64 : ¬ e64 x := fun p64 => c330 h p44 p64
  let n93 : ¬ e93 x := fun p93 => c335 h p44 p93
  let n94 : ¬ e94 x := fun p94 => c336 h p44 p94
  let n96 : ¬ e96 x := fun p96 => c338 h p44 p96
  let n215 : ¬ e215 x := fun p215 => c354 h p44 p215
  let p219 : e219 x := Classical.byContradiction fun n219 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let n114 : ¬ e114 x := fun p114 => c1108 h p114 p219
  let n118 : ¬ e118 x := fun p118 => c1144 h p118 p219
  let p110 : e110 x := Classical.byContradiction fun n110 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c950 h p102 p110

theorem c4926 {x : ℕ → ℤ} (h : OddEvenBad x) : e76 x → e42 x → e151 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p76 p42 p151 n137 n135 n309 n308 n117 =>
  let n31 : ¬ e31 x := fun p31 => c145 h p31 p42
  let n30 : ¬ e30 x := fun p30 => c135 h p30 p42
  let n29 : ¬ e29 x := fun p29 => c129 h p29 p42
  let n28 : ¬ e28 x := fun p28 => c120 h p28 p42
  let n27 : ¬ e27 x := fun p27 => c112 h p27 p42
  let n25 : ¬ e25 x := fun p25 => c108 h p25 p42
  let n24 : ¬ e24 x := fun p24 => c107 h p24 p42
  let n23 : ¬ e23 x := fun p23 => c106 h p23 p42
  let n22 : ¬ e22 x := fun p22 => c103 h p22 p42
  let n21 : ¬ e21 x := fun p21 => c99 h p21 p42
  let n74 : ¬ e74 x := fun p74 => c681 h p74 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n52 : ¬ e52 x := fun p52 => c419 h p52 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n56 : ¬ e56 x := fun p56 => c482 h p56 p76
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n58 : ¬ e58 x := fun p58 => c503 h p58 p76
  let n60 : ¬ e60 x := fun p60 => c520 h p60 p76
  let n61 : ¬ e61 x := fun p61 => c528 h p61 p76
  let n62 : ¬ e62 x := fun p62 => c540 h p62 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n70 : ¬ e70 x := fun p70 => c620 h p70 p76
  let n157 : ¬ e157 x := fun p157 => c697 h p76 p157
  let p141 : e141 x := Classical.byContradiction fun n141 => c4913 h n141 p76 n157 p151 n137 n135 n309 n308 n117
  let n53 : ¬ e53 x := fun p53 => c2462 h p42 p53 p76
  let n59 : ¬ e59 x := fun p59 => c2463 h p42 p59 p76
  let n71 : ¬ e71 x := fun p71 => c2464 h p42 p71 p76
  let n55 : ¬ e55 x := fun p55 => c470 h p55 p141
  let p26 : e26 x := Classical.byContradiction fun n26 => c3018 h n21 n23 n60 n22 n62 n24 n25 n26 n52 n53 n54 n55 n56 n57 n58 n59 n61
  let p32 : e32 x := Classical.byContradiction fun n32 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  c109 h p26 p32

theorem c4927 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → (¬ e153 x) → (¬ e157 x) → (¬ e76 x) → (¬ e109 x) → (¬ e64 x) → e302 x → e151 x → (¬ e137 x) → (¬ e309 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p141 n153 n157 n76 n109 n64 p302 p151 n137 n309 n79 n117 =>
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n197 : ¬ e197 x := fun p197 => c1531 h p141 p197
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n259 : ¬ e259 x := fun p259 => c1540 h p141 p259
  let n297 : ¬ e297 x := fun p297 => c1548 h p141 p297
  let n313 : ¬ e313 x := fun p313 => c1551 h p141 p313
  let n319 : ¬ e319 x := fun p319 => c1554 h p141 p319
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n260 : ¬ e260 x := fun p260 => c2677 h p141 p260 p302
  let n300 : ¬ e300 x := fun p300 => c2678 h p141 p300 p302
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let p13 : e13 x := Classical.byContradiction fun n13 => c4911 h n109 p187 n199 n64 p141 n76 n13 p302 p151 n79 n117
  let n70 : ¬ e70 x := fun p70 => c4908 h p70 n109 p187 n199 n300 n297 n197 n193 p151 n117
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  c2342 h p13 p151 p256

theorem c4928 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e197 x) → (¬ e70 x) → (¬ e157 x) → (¬ e76 x) → (¬ e109 x) → (¬ e64 x) → e151 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n197 n70 n157 n76 n109 n64 p151 n137 n135 n309 n308 n117 =>
  let n153 : ¬ e153 x := fun p153 => c4887 h p153 n157 p151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n143 : ¬ e143 x := fun p143 => c3787 h p151 p143 n135 n157 n159 n308
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n307 : ¬ e307 x := fun p307 => c1685 h p151 p307
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n141 : ¬ e141 x := fun p141 => c4927 h p141 n153 n157 n76 n109 n64 p302 p151 n137 n309 n79 n117
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let p183 : e183 x := Classical.byContradiction fun n183 => c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let p13 : e13 x := Classical.byContradiction fun n13 => c4904 h n64 n109 p183 n197 n199 n76 n13 n157 p302 p151 n137 n309 n79 n117
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let n256 : ¬ e256 x := fun p256 => c2342 h p13 p151 p256
  let n259 : ¬ e259 x := fun p259 => c1608 h p145 p259
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c4929 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → (¬ e141 x) → (¬ e153 x) → (¬ e143 x) → e42 x → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e164 x) → (¬ e304 x) → e151 x → False :=
  fun p197 n141 n153 n143 p42 n318 n314 n312 n306 n164 n304 p151 =>
  let n24 : ¬ e24 x := fun p24 => c107 h p24 p42
  let n21 : ¬ e21 x := fun p21 => c99 h p21 p42
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n163 : ¬ e163 x := fun p163 => c1650 h p151 p163
  let n162 : ¬ e162 x := fun p162 => c1649 h p151 p162
  let n161 : ¬ e161 x := fun p161 => c1648 h p151 p161
  let n54 : ¬ e54 x := fun p54 => c456 h p54 p197
  let n57 : ¬ e57 x := fun p57 => c499 h p57 p197
  let n60 : ¬ e60 x := fun p60 => c525 h p60 p197
  let n145 : ¬ e145 x := fun p145 => c1601 h p145 p197
  let n181 : ¬ e181 x := fun p181 => c1941 h p181 p197
  let n183 : ¬ e183 x := fun p183 => c1973 h p183 p197
  let n184 : ¬ e184 x := fun p184 => c1997 h p184 p197
  let n188 : ¬ e188 x := fun p188 => c2020 h p188 p197
  let n193 : ¬ e193 x := fun p193 => c2055 h p193 p197
  let n195 : ¬ e195 x := fun p195 => c2065 h p195 p197
  let n182 : ¬ e182 x := fun p182 => c2470 h p42 p182 p197
  let n186 : ¬ e186 x := fun p186 => c2471 h p42 p186 p197
  let p317 : e317 x := Classical.byContradiction fun n317 => c4047 h n317 n195 n193 n181 n145 n183 n318 n314 n312 n306 n304 n143 n141 p151 n303 n153
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  c3032 h n24 n182 n187 n186 n161 n21 n163 n162 n54 n164 n181 n57 n183 n184 n60 n185 n188

theorem c4930 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → e42 x → e151 x → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n157 p42 p151 n137 n135 n309 n308 n117 =>
  let n76 : ¬ e76 x := fun p76 => c4926 h p76 p42 p151 n137 n135 n309 n308 n117
  let n109 : ¬ e109 x := fun p109 => c278 h p42 p109
  let n64 : ¬ e64 x := fun p64 => c272 h p42 p64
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
  let n164 : ¬ e164 x := fun p164 => c1795 h p164 p302
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n143 : ¬ e143 x := fun p143 => c3787 h p151 p143 n135 n157 n159 n308
  let n153 : ¬ e153 x := fun p153 => c4887 h p153 n157 p151 n135 n308
  let n141 : ¬ e141 x := fun p141 => c4927 h p141 n153 n157 n76 n109 n64 p302 p151 n137 n309 n79 n117
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  let n197 : ¬ e197 x := fun p197 => c4929 h p197 n141 n153 n143 p42 n318 n314 n312 n306 n164 n304 p151
  let p183 : e183 x := Classical.byContradiction fun n183 => c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let p70 : e70 x := Classical.byContradiction fun n70 => c4928 h n197 n70 n157 n76 n109 n64 p151 n137 n135 n309 n308 n117
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let p296 : e296 x := Classical.byContradiction fun n296 => c4884 h p70 n109 n195 n199 n300 n298 n297 n197 n193 n296 p151 n117
  c2534 h p70 p183 p296

theorem c4931 {x : ℕ → ℤ} (h : OddEvenBad x) : e114 x → (¬ e113 x) → (¬ e70 x) → (¬ e76 x) → (¬ e215 x) → (¬ e109 x) → (¬ e64 x) → (¬ e220 x) → (¬ e218 x) → (¬ e216 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e73 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p114 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117 =>
  let n217 : ¬ e217 x := fun p217 => c1107 h p114 p217
  let n219 : ¬ e219 x := fun p219 => c1108 h p114 p219
  c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220

theorem c4932 {x : ℕ → ℤ} (h : OddEvenBad x) : e264 x → (¬ e81 x) → (¬ e83 x) → (¬ e97 x) → (¬ e95 x) → (¬ e93 x) → e151 x → (¬ e137 x) → (¬ e135 x) → False :=
  fun p264 n81 n83 n97 n95 n93 p151 n137 n135 =>
  let n269 : ¬ e269 x := fun p269 => c1675 h p151 p269
  let n267 : ¬ e267 x := fun p267 => c1674 h p151 p267
  let n261 : ¬ e261 x := fun p261 => c1672 h p151 p261
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n262 : ¬ e262 x := fun p262 => c2153 h p262 p264
  let n268 : ¬ e268 x := fun p268 => c2155 h p264 p268
  let n270 : ¬ e270 x := fun p270 => c2156 h p264 p270
  let n99 : ¬ e99 x := fun p99 => c2638 h p99 p151 p264
  c3630 h n270 n262 n268 n97 n123 n269 n93 n121 n95 n135 n99 n81 n137 n261 n83 n267

theorem c4933 {x : ℕ → ℤ} (h : OddEvenBad x) : e71 x → (¬ e113 x) → (¬ e70 x) → (¬ e76 x) → (¬ e215 x) → (¬ e109 x) → (¬ e64 x) → (¬ e220 x) → (¬ e218 x) → (¬ e216 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e73 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p71 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117 =>
  let n217 : ¬ e217 x := fun p217 => c639 h p71 p217
  let n219 : ¬ e219 x := fun p219 => c640 h p71 p219
  c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220

theorem c4934 {x : ℕ → ℤ} (h : OddEvenBad x) : e151 x → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun p151 n63 n137 n135 n309 n308 n117 p1 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n72 : ¬ e72 x := fun p72 => c650 h p72 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n74 : ¬ e74 x := fun p74 => c681 h p74 p151
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n126 : ¬ e126 x := fun p126 => c1272 h p126 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n156 : ¬ e156 x := fun p156 => c1645 h p151 p156
  let n216 : ¬ e216 x := fun p216 => c1664 h p151 p216
  let n218 : ¬ e218 x := fun p218 => c1665 h p151 p218
  let n220 : ¬ e220 x := fun p220 => c1666 h p151 p220
  let n263 : ¬ e263 x := fun p263 => c1673 h p151 p263
  let n278 : ¬ e278 x := fun p278 => c1676 h p151 p278
  let p42 : e42 x := Classical.byContradiction fun n42 => c4925 h n42 p151 n63 n137 n135 n309 n308 n117 p1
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
  let n64 : ¬ e64 x := fun p64 => c272 h p42 p64
  let n85 : ¬ e85 x := fun p85 => c273 h p42 p85
  let n87 : ¬ e87 x := fun p87 => c274 h p42 p87
  let n93 : ¬ e93 x := fun p93 => c275 h p42 p93
  let n95 : ¬ e95 x := fun p95 => c276 h p42 p95
  let n97 : ¬ e97 x := fun p97 => c277 h p42 p97
  let n109 : ¬ e109 x := fun p109 => c278 h p42 p109
  let n122 : ¬ e122 x := fun p122 => c280 h p42 p122
  let n215 : ¬ e215 x := fun p215 => c294 h p42 p215
  let n223 : ¬ e223 x := fun p223 => c295 h p42 p223
  let n76 : ¬ e76 x := fun p76 => c4926 h p76 p42 p151 n137 n135 n309 n308 n117
  let p157 : e157 x := Classical.byContradiction fun n157 => c4930 h n157 p42 p151 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n144 : ¬ e144 x := fun p144 => c1587 h p144 p157
  let n145 : ¬ e145 x := fun p145 => c1597 h p145 p157
  let n147 : ¬ e147 x := fun p147 => c1621 h p147 p157
  let n148 : ¬ e148 x := fun p148 => c1631 h p148 p157
  let n153 : ¬ e153 x := fun p153 => c1695 h p153 p157
  let n232 : ¬ e232 x := fun p232 => c1756 h p157 p232
  let n272 : ¬ e272 x := fun p272 => c1758 h p157 p272
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n142 : ¬ e142 x := fun p142 => c2467 h p42 p142 p157
  let n146 : ¬ e146 x := fun p146 => c2468 h p42 p146 p157
  let p124 : e124 x := Classical.byContradiction fun n124 => c3027 h n21 n24 n148 n146 n123 n121 n122 n124 n54 n141 n142 n57 n143 n144 n60 n145 n147
  let n238 : ¬ e238 x := fun p238 => c1244 h p124 p238
  let n71 : ¬ e71 x := fun p71 => c4933 h p71 n113 n70 n76 n215 n109 n64 n220 n218 n216 n119 n115 n111 n73 n79 n117
  let p32 : e32 x := Classical.byContradiction fun n32 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n26 : ¬ e26 x := fun p26 => c109 h p26 p32
  let n81 : ¬ e81 x := fun p81 => c153 h p32 p81
  let p59 : e59 x := Classical.byContradiction fun n59 => c3018 h n21 n23 n60 n22 n62 n24 n25 n26 n52 n53 n54 n55 n56 n57 n58 n59 n61
  let n154 : ¬ e154 x := fun p154 => c514 h p59 p154
  let n237 : ¬ e237 x := fun p237 => c516 h p59 p237
  let n277 : ¬ e277 x := fun p277 => c517 h p59 p277
  let p128 : e128 x := Classical.byContradiction fun n128 => c3029 h n128 n27 n155 n156 n30 n127 n154 n125 n126 n54 n141 n69 n153 n143 n72 n144 n142
  let n224 : ¬ e224 x := fun p224 => c1303 h p128 p224
  let p231 : e231 x := Classical.byContradiction fun n231 => c44 h n28 n125 n223 n31 n127 n224 n52 n141 n231 n55 n143 n232 n70 n153 n237 n73 n155 n238
  let n83 : ¬ e83 x := fun p83 => c154 h p32 p83
  let n264 : ¬ e264 x := fun p264 => c4932 h p264 n81 n83 n97 n95 n93 p151 n137 n135
  let p271 : e271 x := Classical.byContradiction fun n271 => c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278
  c2116 h p231 p271

theorem c4935 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e42 x → (¬ e151 x) → (¬ e135 x) → False :=
  fun p191 p42 n151 n135 =>
  let n235 : ¬ e235 x := fun p235 => c297 h p42 p235
  let n227 : ¬ e227 x := fun p227 => c296 h p42 p227
  let n223 : ¬ e223 x := fun p223 => c295 h p42 p223
  let n127 : ¬ e127 x := fun p127 => c283 h p42 p127
  let n125 : ¬ e125 x := fun p125 => c282 h p42 p125
  let n109 : ¬ e109 x := fun p109 => c278 h p42 p109
  let n95 : ¬ e95 x := fun p95 => c276 h p42 p95
  let n93 : ¬ e93 x := fun p93 => c275 h p42 p93
  let n87 : ¬ e87 x := fun p87 => c274 h p42 p87
  let n85 : ¬ e85 x := fun p85 => c273 h p42 p85
  let n64 : ¬ e64 x := fun p64 => c272 h p42 p64
  let n40 : ¬ e40 x := fun p40 => c211 h p40 p42
  let n31 : ¬ e31 x := fun p31 => c145 h p31 p42
  let n28 : ¬ e28 x := fun p28 => c120 h p28 p42
  let n111 : ¬ e111 x := fun p111 => c1067 h p111 p191
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n224 : ¬ e224 x := fun p224 => c2472 h p42 p191 p224
  let n228 : ¬ e228 x := fun p228 => c2473 h p42 p191 p228
  let p43 : e43 x := Classical.byContradiction fun n43 => c3626 h n31 n28 n236 n64 n228 n227 n127 n40 n43 n125 n135 n235 n224 n151 n223
  let n263 : ¬ e263 x := fun p263 => c323 h p43 p263
  let n267 : ¬ e267 x := fun p267 => c324 h p43 p267
  let n275 : ¬ e275 x := fun p275 => c325 h p43 p275
  let n264 : ¬ e264 x := fun p264 => c2478 h p43 p191 p264
  let n268 : ¬ e268 x := fun p268 => c2479 h p43 p191 p268
  c3631 h n264 n87 n275 n267 n125 n93 n127 n95 n263 n135 n85 n109 n276 n151 n111 n268

theorem c4936 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun p42 n151 n137 n135 n309 n308 =>
  let n121 : ¬ e121 x := fun p121 => c279 h p42 p121
  let n123 : ¬ e123 x := fun p123 => c281 h p42 p123
  let n125 : ¬ e125 x := fun p125 => c282 h p42 p125
  let n127 : ¬ e127 x := fun p127 => c283 h p42 p127
  let n165 : ¬ e165 x := fun p165 => c288 h p42 p165
  let n167 : ¬ e167 x := fun p167 => c289 h p42 p167
  let n173 : ¬ e173 x := fun p173 => c290 h p42 p173
  let n175 : ¬ e175 x := fun p175 => c291 h p42 p175
  let n177 : ¬ e177 x := fun p177 => c292 h p42 p177
  let n189 : ¬ e189 x := fun p189 => c293 h p42 p189
  let n303 : ¬ e303 x := fun p303 => c298 h p42 p303
  let n307 : ¬ e307 x := fun p307 => c299 h p42 p307
  let n315 : ¬ e315 x := fun p315 => c301 h p42 p315
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n191 : ¬ e191 x := fun p191 => c4935 h p191 p42 n151 n135
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n179 : ¬ e179 x := fun p179 => c2469 h p42 p179 p304
  c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137

theorem c4937 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e111 x) → (¬ e307 x) → (¬ e119 x) → (¬ e64 x) → (¬ e175 x) → e302 x → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n43 n111 n307 n119 n64 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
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
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n315 : ¬ e315 x := fun p315 => c4686 h p315 n43 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let p41 : e41 x := Classical.byContradiction fun n41 => c4410 h n315 n316 n304 n111 n43 n309 n303 n175 n64 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n102 : ¬ e102 x := fun p102 => c2460 h p41 p102 p157
  c4683 h p41 n315 n308 n102 n303 n94 n307 n151 n137 n64 n119 n309 n109 n135 n77 n220 n218 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n54 n117 n63 n42

theorem c4938 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e307 x) → (¬ e119 x) → (¬ e167 x) → (¬ e165 x) → (¬ e125 x) → (¬ e173 x) → (¬ e64 x) → (¬ e127 x) → (¬ e175 x) → e302 x → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n111 n307 n119 n167 n165 n125 n173 n64 n127 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let p43 : e43 x := Classical.byContradiction fun n43 => c4937 h n43 n111 n307 n119 n64 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n85 : ¬ e85 x := fun p85 => c303 h p43 p85
  let n87 : ¬ e87 x := fun p87 => c304 h p43 p87
  let n93 : ¬ e93 x := fun p93 => c305 h p43 p93
  let n95 : ¬ e95 x := fun p95 => c306 h p43 p95
  let n189 : ¬ e189 x := fun p189 => c322 h p43 p189
  let n263 : ¬ e263 x := fun p263 => c323 h p43 p263
  let n267 : ¬ e267 x := fun p267 => c324 h p43 p267
  let n275 : ¬ e275 x := fun p275 => c325 h p43 p275
  let n315 : ¬ e315 x := fun p315 => c329 h p43 p315
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n264 : ¬ e264 x := fun p264 => c2478 h p43 p191 p264
  let n268 : ¬ e268 x := fun p268 => c2479 h p43 p191 p268
  c3631 h n264 n87 n275 n267 n125 n93 n127 n95 n263 n135 n85 n109 n276 n151 n111 n268

theorem c4939 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e111 x → (¬ e179 x) → (¬ e173 x) → (¬ e177 x) → (¬ e175 x) → (¬ e282 x) → False :=
  fun p189 p111 n179 n173 n177 n175 n282 =>
  let n289 : ¬ e289 x := fun p289 => c1075 h p111 p289
  let n287 : ¬ e287 x := fun p287 => c1074 h p111 p287
  let n281 : ¬ e281 x := fun p281 => c1073 h p111 p281
  let n163 : ¬ e163 x := fun p163 => c1059 h p111 p163
  let n161 : ¬ e161 x := fun p161 => c1058 h p111 p161
  let n99 : ¬ e99 x := fun p99 => c911 h p99 p111
  let n97 : ¬ e97 x := fun p97 => c906 h p97 p111
  let n95 : ¬ e95 x := fun p95 => c851 h p95 p111
  let n93 : ¬ e93 x := fun p93 => c796 h p93 p111
  let n83 : ¬ e83 x := fun p83 => c765 h p83 p111
  let n81 : ¬ e81 x := fun p81 => c761 h p81 p111
  let n288 : ¬ e288 x := fun p288 => c2026 h p189 p288
  let n290 : ¬ e290 x := fun p290 => c2027 h p189 p290
  c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290

theorem c4940 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e77 x) → (¬ e53 x) → (¬ e80 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e42 x) → (¬ e79 x) → False :=
  fun p315 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79 =>
  let n41 : ¬ e41 x := fun p41 => c270 h p41 p315
  let n43 : ¬ e43 x := fun p43 => c329 h p43 p315
  c4411 h p315 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42

theorem c4941 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e125 x) → (¬ e307 x) → (¬ e173 x) → (¬ e64 x) → (¬ e127 x) → (¬ e175 x) → e302 x → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n111 n125 n307 n173 n64 n127 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n315 : ¬ e315 x := fun p315 => c4940 h p315 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let p43 : e43 x := Classical.byContradiction fun n43 => c4937 h n43 n111 n307 n119 n64 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n165 : ¬ e165 x := fun p165 => c317 h p43 p165
  let n167 : ¬ e167 x := fun p167 => c318 h p43 p167
  c4938 h n111 n307 n119 n167 n165 n125 n173 n64 n127 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117

theorem c4942 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e125 x) → (¬ e307 x) → (¬ e173 x) → (¬ e177 x) → (¬ e64 x) → (¬ e127 x) → (¬ e175 x) → e302 x → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n125 n307 n173 n177 n64 n127 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n315 : ¬ e315 x := fun p315 => c4940 h p315 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let p111 : e111 x := Classical.byContradiction fun n111 => c4941 h n111 n125 n307 n173 n64 n127 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n189 : ¬ e189 x := fun p189 => c4939 h p189 p111 n179 n173 n177 n175 n282
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4943 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e173 x) → (¬ e177 x) → (¬ e64 x) → (¬ e127 x) → (¬ e175 x) → e302 x → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n307 n173 n177 n64 n127 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n315 : ¬ e315 x := fun p315 => c4940 h p315 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let p125 : e125 x := Classical.byContradiction fun n125 => c4942 h n125 n307 n173 n177 n64 n127 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n43 : ¬ e43 x := fun p43 => c310 h p43 p125
  let n111 : ¬ e111 x := fun p111 => c1048 h p111 p125
  c4937 h n43 n111 n307 n119 n64 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117

theorem c4944 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e119 x) → (¬ e78 x) → (¬ e76 x) → (¬ e75 x) → (¬ e42 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p307 n119 n78 n76 n75 n42 n79 n117 =>
  let n39 : ¬ e39 x := fun p39 => c208 h p39 p307
  let n41 : ¬ e41 x := fun p41 => c268 h p41 p307
  let n43 : ¬ e43 x := fun p43 => c327 h p43 p307
  c4143 h p307 n75 n78 n39 n79 n119 n41 n43 n76 n117 n42

theorem c4945 {x : ℕ → ℤ} (h : OddEvenBad x) : e177 x → (¬ e64 x) → (¬ e175 x) → e302 x → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p177 n64 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n315 : ¬ e315 x := fun p315 => c4940 h p315 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n43 : ¬ e43 x := fun p43 => c321 h p43 p177
  let n111 : ¬ e111 x := fun p111 => c1065 h p111 p177
  c4937 h n43 n111 n307 n119 n64 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117

theorem c4946 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e127 x) → (¬ e175 x) → e302 x → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n64 n127 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n315 : ¬ e315 x := fun p315 => c4940 h p315 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n177 : ¬ e177 x := fun p177 => c4945 h p177 n64 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let p173 : e173 x := Classical.byContradiction fun n173 => c4943 h n307 n173 n177 n64 n127 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n43 : ¬ e43 x := fun p43 => c319 h p43 p173
  let n111 : ¬ e111 x := fun p111 => c1063 h p111 p173
  c4937 h n43 n111 n307 n119 n64 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117


end Erdos789.Ten
