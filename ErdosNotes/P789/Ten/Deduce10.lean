import ErdosNotes.P789.Ten.Deduce09

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c4947 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → (¬ e77 x) → e157 x → (¬ e42 x) → (¬ e79 x) → False :=
  fun p64 n77 p157 n42 n79 =>
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n43 : ¬ e43 x := fun p43 => c302 h p43 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n41 : ¬ e41 x := fun p41 => c4034 h p64 n79 n77 p157 p41 n76 n46
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c4948 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → e302 x → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n64 : ¬ e64 x := fun p64 => c4947 h p64 n77 p157 n42 n79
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
  let p127 : e127 x := Classical.byContradiction fun n127 => c4946 h n64 n127 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  c4937 h n43 n111 n307 n119 n64 n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117

theorem c4949 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p41 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n64 : ¬ e64 x := fun p64 => c4947 h p64 n77 p157 n42 n79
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
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n102 : ¬ e102 x := fun p102 => c2460 h p41 p102 p157
  c4683 h p41 n315 n308 n102 n303 n94 n307 n151 n137 n64 n119 n309 n109 n135 n77 n220 n218 n120 n116 n115 n113 n104 n103 n101 n80 n78 n76 n75 n74 n73 n72 n70 n69 n54 n117 n63 n42

theorem c4950 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → (¬ e43 x) → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p46 n43 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n41 : ¬ e41 x := fun p41 => c4949 h p41 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n64 : ¬ e64 x := fun p64 => c4947 h p64 n77 p157 n42 n79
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
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n39 : ¬ e39 x := fun p39 => c175 h p39 p46
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let n177 : ¬ e177 x := fun p177 => c376 h p46 p177
  let p94 : e94 x := Classical.byContradiction fun n94 => c4687 h n303 n94 n43 n151 n137 n177 n64 n40 n39 n119 n309 n109 n135 n77 p157 n117 n63 n42 n308
  let p44 : e44 x := Classical.byContradiction fun n44 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  c336 h p44 p94

theorem c4951 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e127 x) → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n43 n127 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n315 : ¬ e315 x := fun p315 => c4940 h p315 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n41 : ¬ e41 x := fun p41 => c4949 h p41 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n175 : ¬ e175 x := fun p175 => c4444 h p175 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42
  let n64 : ¬ e64 x := fun p64 => c4947 h p64 n77 p157 n42 n79
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let n189 : ¬ e189 x := fun p189 => c4403 h p189 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n121 : ¬ e121 x := fun p121 => c4412 h p121 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n173 : ¬ e173 x := fun p173 => c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42
  let n165 : ¬ e165 x := fun p165 => c4409 h p165 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n125 : ¬ e125 x := fun p125 => c4405 h p125 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n46 : ¬ e46 x := fun p46 => c4950 h p46 n43 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let p111 : e111 x := Classical.byContradiction fun n111 => c4416 h n111 n43 n309 n303 n175 n64 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n46 n63 n42
  let n123 : ¬ e123 x := fun p123 => c1047 h p111 p123
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n304 : ¬ e304 x := fun p304 => c4415 h n123 p304 n307 n43 n309 n175 n137 n41 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4952 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n127 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n315 : ¬ e315 x := fun p315 => c4940 h p315 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n41 : ¬ e41 x := fun p41 => c4949 h p41 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n175 : ¬ e175 x := fun p175 => c4444 h p175 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42
  let n302 : ¬ e302 x := fun p302 => c4948 h n175 p302 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n307 : ¬ e307 x := fun p307 => c4944 h p307 n119 n78 n76 n75 n42 n79 n117
  let n303 : ¬ e303 x := fun p303 => c4784 h p303 p157 n42 n117
  let p43 : e43 x := Classical.byContradiction fun n43 => c4951 h n43 n127 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n121 : ¬ e121 x := fun p121 => c308 h p43 p121
  let n123 : ¬ e123 x := fun p123 => c309 h p43 p123
  let n125 : ¬ e125 x := fun p125 => c310 h p43 p125
  let n165 : ¬ e165 x := fun p165 => c317 h p43 p165
  let n167 : ¬ e167 x := fun p167 => c318 h p43 p167
  let n173 : ¬ e173 x := fun p173 => c319 h p43 p173
  let n189 : ¬ e189 x := fun p189 => c322 h p43 p189
  let n304 : ¬ e304 x := fun p304 => c3802 h p304 p43 n123 n121 n308
  let n191 : ¬ e191 x := fun p191 => c4154 h p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4953 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → (¬ e77 x) → e157 x → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n109 n77 p157 n151 n63 n137 n135 n309 n308 n117 =>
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
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n115 : ¬ e115 x := fun p115 => c1122 h p115 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n72 : ¬ e72 x := fun p72 => c652 h p72 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n41 : ¬ e41 x := fun p41 => c4949 h p41 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let p127 : e127 x := Classical.byContradiction fun n127 => c4952 h n127 n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  c4408 h p127 n111 n43 n109 n119 n41 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n79 n76 n117 n63 n42

theorem c4954 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → e1 x → False :=
  fun p157 n63 n137 n135 n309 n308 n117 p1 =>
  let n151 : ¬ e151 x := fun p151 => c4934 h p151 n63 n137 n135 n309 n308 n117 p1
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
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
  let n77 : ¬ e77 x := fun p77 => c2257 h p1 p77 p157
  let n315 : ¬ e315 x := fun p315 => c4940 h p315 n77 n53 n80 n78 n76 n75 n56 n55 n54 n52 n42 n79
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let p109 : e109 x := Classical.byContradiction fun n109 => c4953 h n109 n77 p157 n151 n63 n137 n135 n309 n308 n117
  c3705 h p157 n119 p109 n117

theorem c4955 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e41 x) → (¬ e113 x) → (¬ e73 x) → (¬ e167 x) → (¬ e165 x) → (¬ e80 x) → (¬ e125 x) → (¬ e70 x) → (¬ e53 x) → (¬ e56 x) → (¬ e177 x) → (¬ e78 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e303 x) → (¬ e54 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n41 n113 n73 n167 n165 n80 n125 n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n189 : ¬ e189 x := fun p189 => c4403 h p189 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n120 : ¬ e120 x := fun p120 => c4846 h p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308
  let n72 : ¬ e72 x := fun p72 => c4059 h p72 n127 n304 n316 n315 n307 n189 n173 n165 n125 n175 n151 n135 n303 n308
  let n74 : ¬ e74 x := fun p74 => c683 h p74 p191
  let n116 : ¬ e116 x := fun p116 => c1137 h p116 p191
  let n155 : ¬ e155 x := fun p155 => c1736 h p155 p191
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n238 : ¬ e238 x := fun p238 => c2036 h p191 p238
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  let n280 : ¬ e280 x := fun p280 => c2043 h p191 p280
  let p69 : e69 x := Classical.byContradiction fun n69 => c4410 h n315 n316 n304 n111 n43 n309 n303 n175 n64 n109 n119 n137 n41 n151 n135 n77 n53 n120 n116 n115 n113 n80 n78 n75 n74 n73 n72 n70 n69 n56 n55 n54 n52 n308 n76 n117 n63 n42
  let n153 : ¬ e153 x := fun p153 => c615 h p69 p153
  let n239 : ¬ e239 x := fun p239 => c619 h p69 p239
  let p46 : e46 x := Classical.byContradiction fun n46 => c4827 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n46 n76 n157 n119 n240 n159 n151 n64 n137 n117 n79
  let p235 : e235 x := Classical.byContradiction fun n235 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  c377 h p46 p235

theorem c4956 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e41 x → (¬ e75 x) → (¬ e43 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → (¬ e151 x) → (¬ e137 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p189 p41 n75 n43 n76 n157 n42 n151 n137 n79 n117 =>
  let n40 : ¬ e40 x := fun p40 => c236 h p40 p189
  let n153 : ¬ e153 x := fun p153 => c1698 h p153 p189
  let n239 : ¬ e239 x := fun p239 => c4581 h p189 p239 n43 n75 n40 n79 n76 n42
  let p235 : e235 x := Classical.byContradiction fun n235 => c3810 h n235 n239 n157 p189 n151 n76 n117 n153
  let p46 : e46 x := Classical.byContradiction fun n46 => c3989 h p189 n137 n151 n157 p41 n76 n117 n153 n46
  c377 h p46 p235

theorem c4957 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e72 x) → (¬ e69 x) → (¬ e116 x) → (¬ e112 x) → (¬ e120 x) → e41 x → (¬ e113 x) → (¬ e73 x) → (¬ e80 x) → (¬ e70 x) → (¬ e78 x) → (¬ e75 x) → (¬ e115 x) → (¬ e111 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e109 x) → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n72 n69 n116 n112 n120 p41 n113 n73 n80 n70 n78 n75 n115 n111 n64 n119 n77 n76 n109 n63 n79 n117 =>
  let n110 : ¬ e110 x := fun p110 => c259 h p41 p110
  let n74 : ¬ e74 x := fun p74 => c256 h p41 p74
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let p71 : e71 x := Classical.byContradiction fun n71 => c4679 h p41 n71 n66 n64 n77 n80 n78 n76 n75 n74 n73 n72 n70 n69 n63 n79
  c4053 h p71 n110 n109 n113 n69 n75 n120 n119 n116 n115 n112 n111 n78 n72 n66 n117 n63

theorem c4958 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e113 x) → (¬ e73 x) → (¬ e167 x) → (¬ e165 x) → (¬ e80 x) → (¬ e125 x) → (¬ e70 x) → (¬ e53 x) → (¬ e56 x) → (¬ e177 x) → (¬ e78 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e303 x) → (¬ e54 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n113 n73 n167 n165 n80 n125 n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let p41 : e41 x := Classical.byContradiction fun n41 => c4955 h n41 n113 n73 n167 n165 n80 n125 n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n189 : ¬ e189 x := fun p189 => c4956 h p189 p41 n75 n43 n76 n157 n42 n151 n137 n79 n117
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n120 : ¬ e120 x := fun p120 => c4846 h p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n116 : ¬ e116 x := fun p116 => c1137 h p116 p191
  let n155 : ¬ e155 x := fun p155 => c1736 h p155 p191
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n238 : ¬ e238 x := fun p238 => c2036 h p191 p238
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  let n280 : ¬ e280 x := fun p280 => c2043 h p191 p280
  let n72 : ¬ e72 x := fun p72 => c4059 h p72 n127 n304 n316 n315 n307 n189 n173 n165 n125 n175 n151 n135 n303 n308
  let p69 : e69 x := Classical.byContradiction fun n69 => c4957 h n72 n69 n116 n112 n120 p41 n113 n73 n80 n70 n78 n75 n115 n111 n64 n119 n77 n76 n109 n63 n79 n117
  let n153 : ¬ e153 x := fun p153 => c615 h p69 p153
  let n239 : ¬ e239 x := fun p239 => c619 h p69 p239
  let p46 : e46 x := Classical.byContradiction fun n46 => c4827 h n153 n239 n280 n278 n276 n238 n236 n155 n115 n111 n73 n46 n76 n157 n119 n240 n159 n151 n64 n137 n117 n79
  let p235 : e235 x := Classical.byContradiction fun n235 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  c377 h p46 p235

theorem c4959 {x : ℕ → ℤ} (h : OddEvenBad x) : e113 x → (¬ e167 x) → (¬ e165 x) → (¬ e125 x) → (¬ e78 x) → (¬ e75 x) → (¬ e303 x) → (¬ e173 x) → (¬ e307 x) → (¬ e315 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p113 n167 n165 n125 n78 n75 n303 n173 n307 n315 n127 p302 n175 n157 n159 n151 n63 n135 n308 =>
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n69 : ¬ e69 x := fun p69 => c612 h p69 p113
  let n153 : ¬ e153 x := fun p153 => c1090 h p113 p153
  let n158 : ¬ e158 x := fun p158 => c1093 h p113 p158
  let n189 : ¬ e189 x := fun p189 => c1094 h p113 p189
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n72 : ¬ e72 x := fun p72 => c4059 h p72 n127 n304 n316 n315 n307 n189 n173 n165 n125 n175 n151 n135 n303 n308
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n152 : ¬ e152 x := fun p152 => c1692 h p152 p191
  let n155 : ¬ e155 x := fun p155 => c1736 h p155 p191
  let n156 : ¬ e156 x := fun p156 => c1747 h p156 p191
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63

theorem c4960 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e167 x) → (¬ e165 x) → (¬ e80 x) → (¬ e125 x) → (¬ e70 x) → (¬ e53 x) → (¬ e56 x) → (¬ e177 x) → (¬ e78 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e303 x) → (¬ e54 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n167 n165 n80 n125 n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n113 : ¬ e113 x := fun p113 => c4959 h p113 n167 n165 n125 n78 n75 n303 n173 n307 n315 n127 p302 n175 n157 n159 n151 n63 n135 n308
  let p73 : e73 x := Classical.byContradiction fun n73 => c4958 h n113 n73 n167 n165 n80 n125 n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n189 : ¬ e189 x := fun p189 => c673 h p73 p189
  let n191 : ¬ e191 x := fun p191 => c674 h p73 p191
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c4961 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e41 x) → (¬ e39 x) → (¬ e153 x) → (¬ e95 x) → (¬ e44 x) → (¬ e80 x) → (¬ e70 x) → (¬ e53 x) → (¬ e56 x) → (¬ e78 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e115 x) → (¬ e303 x) → (¬ e54 x) → (¬ e173 x) → (¬ e111 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n41 n39 n153 n95 n44 n80 n70 n53 n56 n78 n75 n55 n52 n115 n303 n54 n173 n111 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n42 n159 n151 n63 n137 n135 n308 n117 =>
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p40 : e40 x := Classical.byContradiction fun n40 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p46 : e46 x := Classical.byContradiction fun n46 => c4243 h n316 n173 n109 n304 n127 n39 n95 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  c212 h p40 p46

theorem c4962 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e80 x) → (¬ e70 x) → (¬ e53 x) → (¬ e56 x) → (¬ e177 x) → (¬ e78 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e303 x) → (¬ e54 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p167 n80 n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n44 : ¬ e44 x := fun p44 => c349 h p44 p167
  let n95 : ¬ e95 x := fun p95 => c862 h p95 p167
  let n155 : ¬ e155 x := fun p155 => c1727 h p155 p167
  let n191 : ¬ e191 x := fun p191 => c1813 h p167 p191
  let n153 : ¬ e153 x := fun p153 => c4455 h p167 n191 n64 p153 n79 n76
  let n39 : ¬ e39 x := fun p39 => c4234 h n304 n127 n316 p39 n307 n315 n70 n159 n303 n78 n175 n115 n111 n309 n119 n64 n75 n151 n135 n79 n157 n308 n76 n117 n153 n63
  let p41 : e41 x := Classical.byContradiction fun n41 => c4961 h n41 n39 n153 n95 n44 n80 n70 n53 n56 n78 n75 n55 n52 n115 n303 n54 n173 n111 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n42 n159 n151 n63 n137 n135 n308 n117
  let n239 : ¬ e239 x := fun p239 => c3984 h p167 p239 n111 n75 n119 n159 n115 n151 n157 n135 p41 n117 n153 n63
  let p235 : e235 x := Classical.byContradiction fun n235 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let p46 : e46 x := Classical.byContradiction fun n46 => c4316 h p167 n70 n155 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46
  c377 h p46 p235

theorem c4963 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → e165 x → (¬ e119 x) → (¬ e157 x) → (¬ e159 x) → (¬ e135 x) → (¬ e117 x) → False :=
  fun p102 p165 n119 n157 n159 n135 n117 =>
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  c4628 h p102 p165 n119 n159 n135 n279 n157 n117

theorem c4964 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e80 x) → (¬ e125 x) → (¬ e70 x) → (¬ e53 x) → (¬ e56 x) → (¬ e177 x) → (¬ e78 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e303 x) → (¬ e54 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n80 n125 n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n167 : ¬ e167 x := fun p167 => c4962 h p167 n80 n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p165 : e165 x := Classical.byContradiction fun n165 => c4960 h n167 n165 n80 n125 n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c196 h p39 p165
  let n93 : ¬ e93 x := fun p93 => c806 h p93 p165
  let n95 : ¬ e95 x := fun p95 => c861 h p95 p165
  let n101 : ¬ e101 x := fun p101 => c933 h p101 p165
  let n103 : ¬ e103 x := fun p103 => c981 h p103 p165
  let n104 : ¬ e104 x := fun p104 => c1009 h p104 p165
  let n120 : ¬ e120 x := fun p120 => c1179 h p120 p165
  let n141 : ¬ e141 x := fun p141 => c1520 h p141 p165
  let n143 : ¬ e143 x := fun p143 => c1569 h p143 p165
  let n144 : ¬ e144 x := fun p144 => c1588 h p144 p165
  let n155 : ¬ e155 x := fun p155 => c1726 h p155 p165
  let n160 : ¬ e160 x := fun p160 => c1774 h p160 p165
  let n191 : ¬ e191 x := fun p191 => c1797 h p165 p191
  let n228 : ¬ e228 x := fun p228 => c1800 h p165 p228
  let p41 : e41 x := Classical.byContradiction fun n41 => c4409 h p165 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n189 : ¬ e189 x := fun p189 => c4956 h p189 p41 n75 n43 n76 n157 n42 n151 n137 n79 n117
  let n239 : ¬ e239 x := fun p239 => c4577 h p165 n94 p239 n119 n39 n117 n42
  let n102 : ¬ e102 x := fun p102 => c4963 h p102 p165 n119 n157 n159 n135 n117
  let p118 : e118 x := Classical.byContradiction fun n118 => c4429 h n304 n316 n42 n191 n173 n127 n95 n93 n167 n175 n119 n118 n102 n315 n307 n303 n94 n151 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117
  let n158 : ¬ e158 x := fun p158 => c1143 h p118 p158
  let p142 : e142 x := Classical.byContradiction fun n142 => c4510 h n127 n125 n142 n167 n191 n316 n304 n173 n307 n303 n134 n175 n159 n315 n189 n160 n158 n144 n143 n141 n78 n54 n75 n151 n135 n308 n157 n42
  let n231 : ¬ e231 x := fun p231 => c1557 h p142 p231
  let n153 : ¬ e153 x := fun p153 => c4469 h n191 n127 n228 n316 n304 n173 n64 n175 n307 n75 n231 p153 n43 n303 n151 n135 n308 n76 n157 n42
  let p235 : e235 x := Classical.byContradiction fun n235 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let p46 : e46 x := Classical.byContradiction fun n46 => c4320 h p165 n70 n155 n159 n64 n119 n137 n239 n151 n79 n157 n76 n117 n153 n46
  c377 h p46 p235

theorem c4965 {x : ℕ → ℤ} (h : OddEvenBad x) : e80 x → (¬ e177 x) → (¬ e303 x) → (¬ e173 x) → (¬ e315 x) → (¬ e64 x) → (¬ e119 x) → (¬ e76 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p80 n177 n303 n173 n315 n64 n119 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n123 : ¬ e123 x := fun p123 => c747 h p80 p123
  let n153 : ¬ e153 x := fun p153 => c751 h p80 p153
  let n239 : ¬ e239 x := fun p239 => c755 h p80 p239
  let p235 : e235 x := Classical.byContradiction fun n235 => c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  let p46 : e46 x := Classical.byContradiction fun n46 => c4333 h n123 n303 n46 n153 n173 n117 n315 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76
  c377 h p46 p235

theorem c4966 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e191 x) → (¬ e189 x) → (¬ e155 x) → (¬ e40 x) → (¬ e39 x) → (¬ e177 x) → (¬ e75 x) → (¬ e303 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n191 n189 n155 n40 n39 n177 n75 n303 n173 n111 n307 n43 n64 n119 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n239 : ¬ e239 x := fun p239 => c4578 h n127 n191 n189 n316 n304 n115 n307 p239 n119 n173 n175 n43 n75 n159 n151 n153 n135 n40 n39 n308 n76 n157 n117 n63 n42
  let p235 : e235 x := Classical.byContradiction fun n235 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let p46 : e46 x := Classical.byContradiction fun n46 => c4323 h n304 n127 n316 n307 n155 n173 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46
  c377 h p46 p235

theorem c4967 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e189 x) → e125 x → (¬ e177 x) → (¬ e75 x) → (¬ e303 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n191 n189 p125 n177 n75 n303 n173 n111 n307 n43 n64 n119 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n228 : ¬ e228 x := fun p228 => c1260 h p125 p228
  let n155 : ¬ e155 x := fun p155 => c1253 h p125 p155
  let n40 : ¬ e40 x := fun p40 => c228 h p40 p125
  let n39 : ¬ e39 x := fun p39 => c191 h p39 p125
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c4966 h n153 n191 n189 n155 n40 n39 n177 n75 n303 n173 n111 n307 n43 n64 n119 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p231 : e231 x := Classical.byContradiction fun n231 => c4469 h n191 n127 n228 n316 n304 n173 n64 n175 n307 n75 n231 p153 n43 n303 n151 n135 n308 n76 n157 n42
  c2663 h p125 p153 p231

theorem c4968 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → e191 x → (¬ e150 x) → (¬ e66 x) → (¬ e155 x) → (¬ e177 x) → (¬ e75 x) → (¬ e303 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e315 x) → (¬ e64 x) → (¬ e119 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 p191 n150 n66 n155 n177 n75 n303 n173 n111 n307 n315 n64 n119 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n239 : ¬ e239 x := fun p239 => c4371 h p191 n155 p239 n159 n75 n150 n66 n151 n157 n153 n63
  let p235 : e235 x := Classical.byContradiction fun n235 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let p46 : e46 x := Classical.byContradiction fun n46 => c4323 h n304 n127 n316 n307 n155 n173 n315 n303 n111 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46
  c377 h p46 p235

theorem c4969 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e70 x) → (¬ e53 x) → (¬ e56 x) → (¬ e177 x) → (¬ e78 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e303 x) → (¬ e54 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n80 : ¬ e80 x := fun p80 => c4965 h p80 n177 n303 n173 n315 n64 n119 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p125 : e125 x := Classical.byContradiction fun n125 => c4964 h n80 n125 n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n73 : ¬ e73 x := fun p73 => c658 h p73 p125
  let n120 : ¬ e120 x := fun p120 => c1170 h p120 p125
  let n155 : ¬ e155 x := fun p155 => c1253 h p125 p155
  let p41 : e41 x := Classical.byContradiction fun n41 => c4405 h p125 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n150 : ¬ e150 x := fun p150 => c261 h p41 p150
  let n189 : ¬ e189 x := fun p189 => c4956 h p189 p41 n75 n43 n76 n157 n42 n151 n137 n79 n117
  let p191 : e191 x := Classical.byContradiction fun n191 => c4967 h n191 n189 p125 n177 n75 n303 n173 n111 n307 n43 n64 n119 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n72 : ¬ e72 x := fun p72 => c654 h p72 p191
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n116 : ¬ e116 x := fun p116 => c1137 h p116 p191
  let p153 : e153 x := Classical.byContradiction fun n153 => c4968 h n153 p191 n150 n66 n155 n177 n75 n303 n173 n111 n307 n315 n64 n119 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  c4957 h n72 n69 n116 n112 n120 p41 n113 n73 n80 n70 n78 n75 n115 n111 n64 n119 n77 n76 n109 n63 n79 n117

theorem c4970 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e115 x) → (¬ e303 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e315 x) → (¬ e119 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e159 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p70 n115 n303 n173 n111 n307 n315 n119 n127 p302 n175 n157 n159 n151 n135 n308 n117 =>
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n153 : ¬ e153 x := fun p153 => c625 h p70 p153
  let n125 : ¬ e125 x := fun p125 => c3845 h p70 p125 n157 n115 n151 n117 n153
  let n165 : ¬ e165 x := fun p165 => c3834 h p70 n157 p165 n115 n151 n307 n175 n173 n135 n308 n117 n153
  let n191 : ¬ e191 x := fun p191 => c4266 h p191 p70 n159 n115 n111 n119 n151 n157 n117 n153
  c4264 h n191 n316 n304 n173 n165 n125 n127 p70 n315 n307 n303 n175 n151 n135 n157 n308 n153

theorem c4971 {x : ℕ → ℤ} (h : OddEvenBad x) : e177 x → (¬ e78 x) → (¬ e75 x) → (¬ e54 x) → (¬ e173 x) → (¬ e240 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p177 n78 n75 n54 n173 n240 n43 n64 n119 n76 n157 n42 n159 n151 n63 n137 n135 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n39 : ¬ e39 x := fun p39 => c198 h p39 p177
  let n46 : ¬ e46 x := fun p46 => c376 h p46 p177
  let p153 : e153 x := Classical.byContradiction fun n153 => c4813 h p177 n78 n153 n46 n75 n76 n157 n119 n240 n159 n151 n64 n54 n39 n42 n137 n135 n117 n79
  c4517 h n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42

theorem c4972 {x : ℕ → ℤ} (h : OddEvenBad x) : e235 x → (¬ e239 x) → (¬ e240 x) → (¬ e76 x) → (¬ e157 x) → (¬ e159 x) → (¬ e137 x) → (¬ e79 x) → False :=
  fun p235 n239 n240 n76 n157 n159 n137 n79 =>
  let n46 : ¬ e46 x := fun p46 => c377 h p46 p235
  let n49 : ¬ e49 x := fun p49 => c395 h p49 p235
  c3833 h p235 n157 n239 n240 n159 n79 n137 n49 n76 n46

theorem c4973 {x : ℕ → ℤ} (h : OddEvenBad x) : e53 x → (¬ e177 x) → (¬ e78 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e54 x) → (¬ e173 x) → (¬ e43 x) → (¬ e64 x) → (¬ e76 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p53 n177 n78 n75 n55 n52 n54 n173 n43 n64 n76 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n158 : ¬ e158 x := fun p158 => c437 h p53 p158
  let n231 : ¬ e231 x := fun p231 => c439 h p53 p231
  let n239 : ¬ e239 x := fun p239 => c441 h p53 p239
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let p153 : e153 x := Classical.byContradiction fun n153 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let p46 : e46 x := Classical.byContradiction fun n46 => c4517 h n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n39 : ¬ e39 x := fun p39 => c175 h p39 p46
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let p228 : e228 x := Classical.byContradiction fun n228 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let p123 : e123 x := Classical.byContradiction fun n123 => c4604 h n123 n43 n137 p153 n135 n309 n177 n64 n40 n39 n308 n76 n157 n117 n63 n42
  c1231 h p123 p228

theorem c4974 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e78 x) → (¬ e75 x) → (¬ e55 x) → (¬ e52 x) → (¬ e303 x) → (¬ e54 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n70 : ¬ e70 x := fun p70 => c4970 h p70 n115 n303 n173 n111 n307 n315 n119 n127 p302 n175 n157 n159 n151 n135 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n177 : ¬ e177 x := fun p177 => c4971 h p177 n78 n75 n54 n173 n240 n43 n64 n119 n76 n157 n42 n159 n151 n63 n137 n135 n308 n117
  let n53 : ¬ e53 x := fun p53 => c4973 h p53 n177 n78 n75 n55 n52 n54 n173 n43 n64 n76 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p56 : e56 x := Classical.byContradiction fun n56 => c4969 h n70 n53 n56 n177 n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n153 : ¬ e153 x := fun p153 => c487 h p56 p153
  let n239 : ¬ e239 x := fun p239 => c491 h p56 p239
  let p235 : e235 x := Classical.byContradiction fun n235 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  c4972 h p235 n239 n240 n76 n157 n159 n137 n79

theorem c4975 {x : ℕ → ℤ} (h : OddEvenBad x) : e78 x → (¬ e70 x) → (¬ e303 x) → (¬ e173 x) → (¬ e307 x) → (¬ e64 x) → (¬ e119 x) → (¬ e76 x) → (¬ e127 x) → (¬ e304 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p78 n70 n303 n173 n307 n64 n119 n76 n127 n304 n175 n157 n151 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n153 : ¬ e153 x := fun p153 => c716 h p78 p153
  c4276 h n127 n304 n173 n307 n70 n303 n159 p78 n175 n309 n119 n137 n64 n151 n135 n79 n157 n308 n76 n117 n153

theorem c4976 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e177 x) → e75 x → (¬ e55 x) → (¬ e52 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e76 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n177 p75 n55 n52 n43 n64 n119 n76 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let p153 : e153 x := Classical.byContradiction fun n153 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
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
  let n39 : ¬ e39 x := fun p39 => c175 h p39 p46
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let p123 : e123 x := Classical.byContradiction fun n123 => c4604 h n123 n43 n137 p153 n135 n309 n177 n64 n40 n39 n308 n76 n157 n117 n63 n42
  c4527 h p123 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117

theorem c4977 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e55 x) → (¬ e52 x) → (¬ e303 x) → (¬ e54 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n70 : ¬ e70 x := fun p70 => c4970 h p70 n115 n303 n173 n111 n307 n315 n119 n127 p302 n175 n157 n159 n151 n135 n308 n117
  let n78 : ¬ e78 x := fun p78 => c4975 h p78 n70 n303 n173 n307 n64 n119 n76 n127 n304 n175 n157 n151 n137 n135 n309 n308 n117
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let p75 : e75 x := Classical.byContradiction fun n75 => c4974 h n78 n75 n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let p177 : e177 x := Classical.byContradiction fun n177 => c4976 h n177 p75 n55 n52 n43 n64 n119 n76 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n46 : ¬ e46 x := fun p46 => c376 h p46 p177
  let n155 : ¬ e155 x := fun p155 => c1730 h p155 p177
  let n153 : ¬ e153 x := fun p153 => c4524 h n64 n43 p153 p75 n137 n151 n135 n46 n308 n76 n157 n117
  c4322 h n70 n304 n127 n316 n307 n155 n173 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153 n46

theorem c4978 {x : ℕ → ℤ} (h : OddEvenBad x) : e55 x → (¬ e173 x) → (¬ e315 x) → (¬ e64 x) → (¬ e76 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n123 : ¬ e123 x := fun p123 => c464 h p55 p123
  let n153 : ¬ e153 x := fun p153 => c472 h p55 p153
  let n177 : ¬ e177 x := fun p177 => c476 h p55 p177
  let n239 : ¬ e239 x := fun p239 => c478 h p55 p239
  let p235 : e235 x := Classical.byContradiction fun n235 => c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117
  c4972 h p235 n239 n240 n76 n157 n159 n137 n79

theorem c4979 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e235 x) → (¬ e123 x) → (¬ e117 x) → (¬ e70 x) → (¬ e157 x) → (¬ e119 x) → (¬ e240 x) → (¬ e304 x) → (¬ e175 x) → (¬ e315 x) → (¬ e76 x) → (¬ e137 x) → (¬ e151 x) → (¬ e307 x) → (¬ e153 x) → (¬ e309 x) → (¬ e135 x) → (¬ e109 x) → (¬ e64 x) → (¬ e308 x) → (¬ e239 x) → (¬ e173 x) → False :=
  fun n235 n123 n117 n70 n157 n119 n240 n304 n175 n315 n76 n137 n151 n307 n153 n309 n135 n109 n64 n308 n239 n173 =>
  let p155 : e155 x := Classical.byContradiction fun n155 => c4565 h n304 n70 n307 n155 n239 n119 n173 n123 n175 n315 n240 n137 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117
  let p177 : e177 x := Classical.byContradiction fun n177 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  c1730 h p155 p177

theorem c4980 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e303 x) → (¬ e54 x) → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p52 : e52 x := Classical.byContradiction fun n52 => c4977 h n55 n52 n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n70 : ¬ e70 x := fun p70 => c4970 h p70 n115 n303 n173 n111 n307 n315 n119 n127 p302 n175 n157 n159 n151 n135 n308 n117
  let n153 : ¬ e153 x := fun p153 => c426 h p52 p153
  let n235 : ¬ e235 x := fun p235 => c429 h p52 p235
  let n239 : ¬ e239 x := fun p239 => c431 h p52 p239
  let n123 : ¬ e123 x := fun p123 => c4556 h p123 n240 n159 n239 n119 n151 n153 n235 n64 n79 n76 n157 n117
  c4979 h n235 n123 n117 n70 n157 n119 n240 n304 n175 n315 n76 n137 n151 n307 n153 n309 n135 n109 n64 n308 n239 n173

theorem c4981 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e303 x → (¬ e173 x) → (¬ e307 x) → (¬ e175 x) → (¬ e157 x) → (¬ e159 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p153 p303 n173 n307 n175 n157 n159 n135 n308 =>
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308

theorem c4982 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e315 x) → (¬ e64 x) → (¬ e119 x) → (¬ e76 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p303 n173 n111 n307 n315 n64 n119 n76 p302 n175 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n73 : ¬ e73 x := fun p73 => c675 h p73 p303
  let n155 : ¬ e155 x := fun p155 => c1737 h p155 p303
  let n239 : ¬ e239 x := fun p239 => c4270 h p239 p303
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n153 : ¬ e153 x := fun p153 => c4981 h p153 p303 n173 n307 n175 n157 n159 n135 n308
  let p70 : e70 x := Classical.byContradiction fun n70 => c4563 h n316 n73 n304 n70 n155 n239 n119 n175 n315 n240 n159 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117
  let p177 : e177 x := Classical.byContradiction fun n177 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let n115 : ¬ e115 x := fun p115 => c1127 h p115 p177
  let n276 : ¬ e276 x := fun p276 => c1908 h p177 p276
  c3883 h p177 n111 n276 p70 n115 n119 n155 n159 n151 n157 n117 n153

theorem c4983 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n303 : ¬ e303 x := fun p303 => c4982 h p303 n173 n111 n307 n315 n64 n119 n76 p302 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p54 : e54 x := Classical.byContradiction fun n54 => c4980 h n303 n54 n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n70 : ¬ e70 x := fun p70 => c4970 h p70 n115 n303 n173 n111 n307 n315 n119 n127 p302 n175 n157 n159 n151 n135 n308 n117
  let n123 : ¬ e123 x := fun p123 => c447 h p54 p123
  let n153 : ¬ e153 x := fun p153 => c453 h p54 p153
  let n239 : ¬ e239 x := fun p239 => c458 h p54 p239
  let p235 : e235 x := Classical.byContradiction fun n235 => c4979 h n235 n123 n117 n70 n157 n119 n240 n304 n175 n315 n76 n137 n151 n307 n153 n309 n135 n109 n64 n308 n239 n173
  c4972 h p235 n239 n240 n76 n157 n159 n137 n79

theorem c4984 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → e173 x → (¬ e111 x) → (¬ e240 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e76 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n75 p173 n111 n240 n43 n64 n119 n76 n157 n42 n159 n151 n137 n135 n79 n117 =>
  let n153 : ¬ e153 x := fun p153 => c4603 h p173 p153 n64 n79 n76
  let n115 : ¬ e115 x := fun p115 => c1125 h p115 p173
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n39 : ¬ e39 x := fun p39 => c197 h p39 p173
  let p235 : e235 x := Classical.byContradiction fun n235 => c4589 h p173 n43 n240 n75 n159 n151 n153 n135 n235 n64 n40 n39 n79 n76 n157 n117 n42
  let n46 : ¬ e46 x := fun p46 => c377 h p46 p235
  let n78 : ¬ e78 x := fun p78 => c719 h p78 p235
  let p239 : e239 x := Classical.byContradiction fun n239 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let p41 : e41 x := Classical.byContradiction fun n41 => c4246 h p173 n39 n43 n159 n78 n115 n111 n119 n137 n64 n75 n41 n151 n79 n157 n76 n117 n153 n46 n42
  let p94 : e94 x := Classical.byContradiction fun n94 => c4810 h p173 n94 p239 n78 n119 n39 n42 n117
  c258 h p41 p94

theorem c4985 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p173 : e173 x := Classical.byContradiction fun n173 => c4983 h n173 n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n153 : ¬ e153 x := fun p153 => c4603 h p173 p153 n64 n79 n76
  let p75 : e75 x := Classical.byContradiction fun n75 => c4984 h n75 p173 n111 n240 n43 n64 n119 n76 n157 n42 n159 n151 n137 n135 n79 n117
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  c4595 h p173 n239 n240 n159 n151 n153 n235 n64 n79 n76 n157 n117

theorem c4986 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let p111 : e111 x := Classical.byContradiction fun n111 => c4985 h n111 n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n123 : ¬ e123 x := fun p123 => c1047 h p111 p123
  let n125 : ¬ e125 x := fun p125 => c1048 h p111 p125
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n173 : ¬ e173 x := fun p173 => c1063 h p111 p173
  let n177 : ¬ e177 x := fun p177 => c1065 h p111 p177
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n189 : ¬ e189 x := fun p189 => c4939 h p189 p111 n179 n173 n177 n175 n282
  let p303 : e303 x := Classical.byContradiction fun n303 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n239 : ¬ e239 x := fun p239 => c4270 h p239 p303
  let n153 : ¬ e153 x := fun p153 => c4981 h p153 p303 n173 n307 n175 n157 n159 n135 n308
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117

theorem c4987 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e111 x) → (¬ e239 x) → (¬ e155 x) → (¬ e73 x) → (¬ e315 x) → (¬ e64 x) → (¬ e119 x) → (¬ e76 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n111 n239 n155 n73 n315 n64 n119 n76 p302 n175 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let p177 : e177 x := Classical.byContradiction fun n177 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let p70 : e70 x := Classical.byContradiction fun n70 => c4563 h n316 n73 n304 n70 n155 n239 n119 n175 n315 n240 n159 n151 n153 n135 n309 n235 n109 n64 n308 n76 n157 n117
  let n115 : ¬ e115 x := fun p115 => c1127 h p115 p177
  let n276 : ¬ e276 x := fun p276 => c1908 h p177 p276
  c3883 h p177 n111 n276 p70 n115 n119 n155 n159 n151 n157 n117 n153

theorem c4988 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e307 x → (¬ e119 x) → (¬ e157 x) → (¬ e159 x) → (¬ e135 x) → (¬ e117 x) → False :=
  fun p153 p307 n119 n157 n159 n135 n117 =>
  let n272 : ¬ e272 x := fun p272 => c2166 h p272 p307
  let n271 : ¬ e271 x := fun p271 => c2164 h p271 p307
  let n268 : ¬ e268 x := fun p268 => c2160 h p268 p307
  let n267 : ¬ e267 x := fun p267 => c2158 h p267 p307
  let n143 : ¬ e143 x := fun p143 => c1579 h p143 p307
  let n141 : ¬ e141 x := fun p141 => c1550 h p141 p307
  let n103 : ¬ e103 x := fun p103 => c990 h p103 p307
  let n101 : ¬ e101 x := fun p101 => c944 h p101 p307
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  let n93 : ¬ e93 x := fun p93 => c821 h p93 p307
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c4989 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e64 x) → (¬ e119 x) → (¬ e77 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p307 : e307 x := Classical.byContradiction fun n307 => c4986 h n307 n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c208 h p39 p307
  let n73 : ¬ e73 x := fun p73 => c676 h p73 p307
  let n93 : ¬ e93 x := fun p93 => c821 h p93 p307
  let n94 : ¬ e94 x := fun p94 => c841 h p94 p307
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  let n96 : ¬ e96 x := fun p96 => c902 h p96 p307
  let n101 : ¬ e101 x := fun p101 => c944 h p101 p307
  let n102 : ¬ e102 x := fun p102 => c964 h p102 p307
  let n103 : ¬ e103 x := fun p103 => c990 h p103 p307
  let n104 : ¬ e104 x := fun p104 => c1015 h p104 p307
  let n120 : ¬ e120 x := fun p120 => c1188 h p120 p307
  let n155 : ¬ e155 x := fun p155 => c1738 h p155 p307
  let n239 : ¬ e239 x := fun p239 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n153 : ¬ e153 x := fun p153 => c4988 h p153 p307 n119 n157 n159 n135 n117
  let p177 : e177 x := Classical.byContradiction fun n177 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let p111 : e111 x := Classical.byContradiction fun n111 => c4987 h n153 n111 n239 n155 n73 n315 n64 n119 n76 p302 n175 n109 n157 n151 n137 n135 n309 n308 n117
  c1065 h p111 p177

theorem c4990 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p43 n127 p302 n175 n109 n151 n135 n308 =>
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n85 : ¬ e85 x := fun p85 => c303 h p43 p85
  let n87 : ¬ e87 x := fun p87 => c304 h p43 p87
  let n93 : ¬ e93 x := fun p93 => c305 h p43 p93
  let n95 : ¬ e95 x := fun p95 => c306 h p43 p95
  let n125 : ¬ e125 x := fun p125 => c310 h p43 p125
  let n165 : ¬ e165 x := fun p165 => c317 h p43 p165
  let n167 : ¬ e167 x := fun p167 => c318 h p43 p167
  let n173 : ¬ e173 x := fun p173 => c319 h p43 p173
  let n189 : ¬ e189 x := fun p189 => c322 h p43 p189
  let n263 : ¬ e263 x := fun p263 => c323 h p43 p263
  let n267 : ¬ e267 x := fun p267 => c324 h p43 p267
  let n275 : ¬ e275 x := fun p275 => c325 h p43 p275
  let n303 : ¬ e303 x := fun p303 => c326 h p43 p303
  let n307 : ¬ e307 x := fun p307 => c327 h p43 p307
  let n315 : ¬ e315 x := fun p315 => c329 h p43 p315
  let p191 : e191 x := Classical.byContradiction fun n191 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n111 : ¬ e111 x := fun p111 => c1067 h p111 p191
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n264 : ¬ e264 x := fun p264 => c2478 h p43 p191 p264
  let n268 : ¬ e268 x := fun p268 => c2479 h p43 p191 p268
  c3631 h n264 n87 n275 n267 n125 n93 n127 n95 n263 n135 n85 n109 n276 n151 n111 n268

theorem c4991 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e111 x) → (¬ e307 x) → (¬ e239 x) → (¬ e64 x) → (¬ e315 x) → (¬ e76 x) → (¬ e304 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n111 n307 n239 n64 n315 n76 n304 n175 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let p177 : e177 x := Classical.byContradiction fun n177 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let n173 : ¬ e173 x := fun p173 => c4595 h p173 n239 n240 n159 n151 n153 n235 n64 n79 n76 n157 n117
  let n123 : ¬ e123 x := fun p123 => c4556 h p123 n240 n159 n239 n119 n151 n153 n235 n64 n79 n76 n157 n117
  let p70 : e70 x := Classical.byContradiction fun n70 => c4979 h n235 n123 n117 n70 n157 n119 n240 n304 n175 n315 n76 n137 n151 n307 n153 n309 n135 n109 n64 n308 n239 n173
  let n115 : ¬ e115 x := fun p115 => c1127 h p115 p177
  let n155 : ¬ e155 x := fun p155 => c1730 h p155 p177
  let n276 : ¬ e276 x := fun p276 => c1908 h p177 p276
  c3883 h p177 n111 n276 p70 n115 n119 n155 n159 n151 n157 n117 n153

theorem c4992 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e177 x) → e153 x → e77 x → (¬ e64 x) → (¬ e76 x) → (¬ e43 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n177 p153 p77 n64 n76 n43 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n173 : ¬ e173 x := fun p173 => c4603 h p173 p153 n64 n79 n76
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n160 : ¬ e160 x := fun p160 => c1697 h p153 p160
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n239 : ¬ e239 x := fun p239 => c707 h p77 p239
  let n158 : ¬ e158 x := fun p158 => c705 h p77 p158
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n75 : ¬ e75 x := fun p75 => c4976 h n177 p75 n55 n52 n43 n64 n119 n76 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p46 : e46 x := Classical.byContradiction fun n46 => c4517 h n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n39 : ¬ e39 x := fun p39 => c175 h p39 p46
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let p123 : e123 x := Classical.byContradiction fun n123 => c4823 h n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let p231 : e231 x := Classical.byContradiction fun n231 => c4468 h n40 n39 n228 n75 n231 n159 n240 n239 n232 n160 n158 n144 n143 n141 n78 n55 n54 n52 n43 n135 n79 n76 n157 n42
  let p134 : e134 x := Classical.byContradiction fun n134 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  c2606 h p77 p134 p231

theorem c4993 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e77 x → (¬ e64 x) → (¬ e76 x) → (¬ e43 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p153 p77 n64 n76 n43 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n173 : ¬ e173 x := fun p173 => c4603 h p173 p153 n64 n79 n76
  let p177 : e177 x := Classical.byContradiction fun n177 => c4992 h n177 p153 p77 n64 n76 n43 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n46 : ¬ e46 x := fun p46 => c376 h p46 p177
  let p75 : e75 x := Classical.byContradiction fun n75 => c4971 h p177 n78 n75 n54 n173 n240 n43 n64 n119 n76 n157 n42 n159 n151 n63 n137 n135 n308 n117
  c4524 h n64 n43 p153 p75 n137 n151 n135 n46 n308 n76 n157 n117

theorem c4994 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n64 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n43 : ¬ e43 x := fun p43 => c4990 h p43 n127 p302 n175 n109 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p77 : e77 x := Classical.byContradiction fun n77 => c4989 h n43 n64 n119 n77 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n239 : ¬ e239 x := fun p239 => c707 h p77 p239
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n153 : ¬ e153 x := fun p153 => c4993 h p153 p77 n64 n76 n43 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p177 : e177 x := Classical.byContradiction fun n177 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let n46 : ¬ e46 x := fun p46 => c376 h p46 p177
  let n73 : ¬ e73 x := fun p73 => c671 h p73 p177
  let n115 : ¬ e115 x := fun p115 => c1127 h p115 p177
  let n155 : ¬ e155 x := fun p155 => c1730 h p155 p177
  let n236 : ¬ e236 x := fun p236 => c1903 h p177 p236
  let n238 : ¬ e238 x := fun p238 => c1904 h p177 p238
  let n276 : ¬ e276 x := fun p276 => c1908 h p177 p276
  let n111 : ¬ e111 x := fun p111 => c1065 h p111 p177
  let n70 : ¬ e70 x := fun p70 => c3883 h p177 n111 n276 p70 n115 n119 n155 n159 n151 n157 n117 n153
  c4078 h n239 n70 n240 n238 n236 n73 n155 n159 n137 n119 n64 n151 n79 n157 n76 n117 n153 n46

theorem c4995 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → (¬ e75 x) → (¬ e115 x) → (¬ e303 x) → (¬ e173 x) → (¬ e153 x) → (¬ e111 x) → e64 x → (¬ e119 x) → (¬ e76 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n155 n75 n115 n303 n173 n153 n111 p64 n119 n76 p302 n175 n157 n42 n159 n151 n63 n137 n135 n308 n117 =>
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p41 : e41 x := Classical.byContradiction fun n41 => c4301 h n304 n316 n155 n173 n115 n303 n111 n175 n159 n119 p64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n63 n42
  c4380 h n304 n316 n155 n173 p64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42

theorem c4996 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → (¬ e177 x) → (¬ e173 x) → (¬ e189 x) → (¬ e315 x) → (¬ e175 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun p155 n177 n173 n189 n315 n175 n151 n137 n135 n309 n308 =>
  let n123 : ¬ e123 x := fun p123 => c1221 h p123 p155
  c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308

theorem c4997 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e141 x) → (¬ e183 x) → (¬ e199 x) → (¬ e179 x) → (¬ e311 x) → (¬ e319 x) → (¬ e197 x) → (¬ e177 x) → (¬ e173 x) → (¬ e307 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e159 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun n143 n141 n183 n199 n179 n311 n319 n197 n177 n173 n307 p302 n175 n157 n159 n137 n135 n309 n308 =>
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let p181 : e181 x := Classical.byContradiction fun n181 => c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199
  let n313 : ¬ e313 x := fun p313 => c3731 h p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308
  let n147 : ¬ e147 x := fun p147 => c1623 h p147 p181
  let n145 : ¬ e145 x := fun p145 => c2684 h p145 p181 p302
  c3742 h p181 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157

theorem c4998 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e199 x) → (¬ e179 x) → (¬ e319 x) → (¬ e197 x) → (¬ e177 x) → e302 x → (¬ e157 x) → (¬ e159 x) → (¬ e137 x) → (¬ e309 x) → False :=
  fun p143 n199 n179 n319 n197 n177 p302 n157 n159 n137 n309 =>
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  c4634 h p143 p302 n185 n313 n310 n199 n179 n159 n137 n177 n309 n319 n197 n157

theorem c4999 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e303 x) → (¬ e177 x) → (¬ e239 x) → (¬ e173 x) → (¬ e153 x) → (¬ e307 x) → (¬ e111 x) → e64 x → (¬ e315 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n303 n177 n239 n173 n153 n307 n111 p64 n315 n76 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n155 : ¬ e155 x := fun p155 => c4996 h p155 n177 n173 n189 n315 n175 n151 n137 n135 n309 n308
  let n61 : ¬ e61 x := fun p61 => c526 h p61 p64
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p75 : e75 x := Classical.byContradiction fun n75 => c4995 h n155 n75 n115 n303 n173 n153 n111 p64 n119 n76 p302 n175 n157 n42 n159 n151 n63 n137 n135 n308 n117
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let p191 : e191 x := Classical.byContradiction fun n191 => c4343 h n304 n127 n191 n111 n316 n307 n155 n173 n303 n175 p64 n309 n119 n137 p75 n151 n135 n79 n157 n308 n76 n117 n153
  let n311 : ¬ e311 x := fun p311 => c2560 h p75 p191 p311
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n249 : ¬ e249 x := fun p249 => c2039 h p191 p249
  let n183 : ¬ e183 x := fun p183 => c4147 h p183 p302 n249 n199 n179 n177 p75 n159 n309 n137 n49 n79 n157 n76 n46
  let n143 : ¬ e143 x := fun p143 => c4998 h p143 n199 n179 n319 n197 n177 p302 n157 n159 n137 n309
  let p141 : e141 x := Classical.byContradiction fun n141 => c4997 h n143 n141 n183 n199 n179 n311 n319 n197 n177 n173 n307 p302 n175 n157 n159 n137 n135 n309 n308
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n229 : ¬ e229 x := fun p229 => c1532 h p141 p229
  let n233 : ¬ e233 x := fun p233 => c1533 h p141 p233
  let n234 : ¬ e234 x := fun p234 => c1534 h p141 p234
  let n230 : ¬ e230 x := fun p230 => c2555 h p75 p141 p230
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c5000 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e173 x) → (¬ e153 x) → (¬ e307 x) → e64 x → (¬ e76 x) → (¬ e175 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p303 n173 n153 n307 p64 n76 n175 n157 n42 n159 n151 n63 n135 n308 n117 =>
  let n30 : ¬ e30 x := fun p30 => c141 h p30 p303
  let n141 : ¬ e141 x := fun p141 => c1549 h p141 p303
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  let p75 : e75 x := Classical.byContradiction fun n75 => c4790 h p303 n153 n175 n75 n76 n157 n30 p64 n159 n151 n63 n42 n135 n117 n308
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  c4497 h p303 n173 n307 n175 n159 n319 n197 n143 n141 n135 n308 n157

theorem c5001 {x : ℕ → ℤ} (h : OddEvenBad x) : e177 x → (¬ e115 x) → (¬ e173 x) → (¬ e153 x) → (¬ e307 x) → (¬ e111 x) → e64 x → (¬ e119 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p177 n115 n173 n153 n307 n111 p64 n119 n76 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n303 : ¬ e303 x := fun p303 => c5000 h p303 n173 n153 n307 p64 n76 n175 n157 n42 n159 n151 n63 n135 n308 n117
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n155 : ¬ e155 x := fun p155 => c1730 h p155 p177
  let n191 : ¬ e191 x := fun p191 => c1899 h p177 p191
  let p75 : e75 x := Classical.byContradiction fun n75 => c4995 h n155 n75 n115 n303 n173 n153 n111 p64 n119 n76 p302 n175 n157 n42 n159 n151 n63 n137 n135 n308 n117
  c4343 h n304 n127 n191 n111 n316 n307 n155 n173 n303 n175 p64 n309 n119 n137 p75 n151 n135 n79 n157 n308 n76 n117 n153

theorem c5002 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e153 x) → (¬ e307 x) → (¬ e111 x) → e64 x → (¬ e315 x) → (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n173 n153 n307 n111 p64 n315 n76 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n303 : ¬ e303 x := fun p303 => c5000 h p303 n173 n153 n307 p64 n76 n175 n157 n42 n159 n151 n63 n135 n308 n117
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n177 : ¬ e177 x := fun p177 => c5001 h p177 n115 n173 n153 n307 n111 p64 n119 n76 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let n155 : ¬ e155 x := fun p155 => c4996 h p155 n177 n173 n189 n315 n175 n151 n137 n135 n309 n308
  let p239 : e239 x := Classical.byContradiction fun n239 => c4999 h n303 n177 n239 n173 n153 n307 n111 p64 n315 n76 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let p75 : e75 x := Classical.byContradiction fun n75 => c4995 h n155 n75 n115 n303 n173 n153 n111 p64 n119 n76 p302 n175 n157 n42 n159 n151 n63 n137 n135 n308 n117
  c689 h p75 p239

theorem c5003 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e77 x) → (¬ e307 x) → (¬ e111 x) → e64 x → (¬ e76 x) → (¬ e43 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n77 n307 n111 p64 n76 n43 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n150 : ¬ e150 x := fun p150 => c560 h p64 p150
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n66 : ¬ e66 x := fun p66 => c551 h p64 p66
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p173 : e173 x := Classical.byContradiction fun n173 => c5002 h n173 n153 n307 n111 p64 n315 n76 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let n115 : ¬ e115 x := fun p115 => c1125 h p115 p173
  let n141 : ¬ e141 x := fun p141 => c1522 h p141 p173
  let n143 : ¬ e143 x := fun p143 => c1571 h p143 p173
  let n152 : ¬ e152 x := fun p152 => c1689 h p152 p173
  let n155 : ¬ e155 x := fun p155 => c1728 h p155 p173
  let n156 : ¬ e156 x := fun p156 => c1744 h p156 p173
  let n160 : ¬ e160 x := fun p160 => c1776 h p160 p173
  let n228 : ¬ e228 x := fun p228 => c1851 h p173 p228
  let n232 : ¬ e232 x := fun p232 => c1852 h p173 p232
  let n276 : ¬ e276 x := fun p276 => c1861 h p173 p276
  let n278 : ¬ e278 x := fun p278 => c1862 h p173 p278
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let n75 : ¬ e75 x := fun p75 => c4488 h p173 p75 n159 n55 n52 n119 n43 n135 n79 n76 n157 n117
  let n41 : ¬ e41 x := fun p41 => c4045 h p64 n75 n157 n280 n278 n276 n160 n159 n156 n155 n152 n151 n119 n115 n111 n79 p41 n76 n117 n153 n46 n63
  let n239 : ¬ e239 x := fun p239 => c4193 h p239 n75 n157 n160 n159 n156 n155 n152 n151 n150 n78 n72 n66 n153 n63
  let n53 : ¬ e53 x := fun p53 => c4308 h p53 n232 n240 n228 n143 n141 n159 n239 n55 n52 n43 n40 n135 n79 n157 n76
  c4181 h p173 n79 n77 n53 n80 n78 n75 n56 n55 n54 n52 n41 n43 n76 n42

theorem c5004 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e307 x) → (¬ e189 x) → (¬ e78 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e46 x) → (¬ e40 x) → (¬ e39 x) → (¬ e76 x) → (¬ e43 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p153 n307 n189 n78 n55 n54 n52 n46 n40 n39 n76 n43 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n220 : ¬ e220 x := fun p220 => c1704 h p153 p220
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let p75 : e75 x := Classical.byContradiction fun n75 => c4792 h p153 n75 n76 n157 n240 n78 n55 n54 n52 n46 n40 n39 n43 n159 n151 n63 n42 n137 n135 n117 n308
  let n173 : ¬ e173 x := fun p173 => c4359 h p173 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let n228 : ¬ e228 x := fun p228 => c2556 h p75 p153 p228
  let n268 : ¬ e268 x := fun p268 => c2557 h p75 p153 p268
  let n303 : ¬ e303 x := fun p303 => c4981 h p153 p303 n173 n307 n175 n157 n159 n135 n308
  let n167 : ¬ e167 x := fun p167 => c4525 h p167 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117
  let n121 : ¬ e121 x := fun p121 => c4522 h p121 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117
  let n123 : ¬ e123 x := fun p123 => c4527 h p123 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117
  let p191 : e191 x := Classical.byContradiction fun n191 => c4482 h n127 n167 n117 n191 n316 n304 n307 n173 n268 n228 p75 n175 n159 n315 n280 n272 n240 n232 n220 n212 n189 n143 n141 n103 n101 n55 n52 n119 n43 n303 n151 n135 n308 n76 n157
  c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308

theorem c5005 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e111 x) → e64 x → (¬ e76 x) → (¬ e43 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n307 n111 p64 n76 n43 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5004 h p153 n307 n189 n78 n55 n54 n52 n46 n40 n39 n76 n43 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let p173 : e173 x := Classical.byContradiction fun n173 => c5002 h n173 n153 n307 n111 p64 n315 n76 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let p77 : e77 x := Classical.byContradiction fun n77 => c5003 h n153 n77 n307 n111 p64 n76 n43 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let n115 : ¬ e115 x := fun p115 => c1125 h p115 p173
  let n141 : ¬ e141 x := fun p141 => c1522 h p141 p173
  let n143 : ¬ e143 x := fun p143 => c1571 h p143 p173
  let n144 : ¬ e144 x := fun p144 => c1590 h p144 p173
  let n152 : ¬ e152 x := fun p152 => c1689 h p152 p173
  let n155 : ¬ e155 x := fun p155 => c1728 h p155 p173
  let n156 : ¬ e156 x := fun p156 => c1744 h p156 p173
  let n160 : ¬ e160 x := fun p160 => c1776 h p160 p173
  let n228 : ¬ e228 x := fun p228 => c1851 h p173 p228
  let n232 : ¬ e232 x := fun p232 => c1852 h p173 p232
  let n276 : ¬ e276 x := fun p276 => c1861 h p173 p276
  let n278 : ¬ e278 x := fun p278 => c1862 h p173 p278
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let n75 : ¬ e75 x := fun p75 => c4488 h p173 p75 n159 n55 n52 n119 n43 n135 n79 n76 n157 n117
  let n158 : ¬ e158 x := fun p158 => c705 h p77 p158
  let n239 : ¬ e239 x := fun p239 => c707 h p77 p239
  let n41 : ¬ e41 x := fun p41 => c4045 h p64 n75 n157 n280 n278 n276 n160 n159 n156 n155 n152 n151 n119 n115 n111 n79 p41 n76 n117 n153 n46 n63
  c4504 h n228 p64 n43 n41 n159 n240 n239 n232 n160 n158 n144 n143 n141 n80 n78 n56 n55 n54 n52 n75 n135 n79 n76 n157 n42

theorem c5006 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → e64 x → (¬ e119 x) → (¬ e76 x) → (¬ e43 x) → e302 x → (¬ e175 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p307 p64 n119 n76 n43 p302 n175 n157 n42 n159 n151 n135 n79 n117 =>
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n93 : ¬ e93 x := fun p93 => c821 h p93 p307
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  let n101 : ¬ e101 x := fun p101 => c944 h p101 p307
  let n103 : ¬ e103 x := fun p103 => c990 h p103 p307
  let n141 : ¬ e141 x := fun p141 => c1550 h p141 p307
  let n143 : ¬ e143 x := fun p143 => c1579 h p143 p307
  let n155 : ¬ e155 x := fun p155 => c1738 h p155 p307
  let n181 : ¬ e181 x := fun p181 => c1952 h p181 p307
  let n183 : ¬ e183 x := fun p183 => c1989 h p183 p307
  let n191 : ¬ e191 x := fun p191 => c2048 h p191 p307
  let n195 : ¬ e195 x := fun p195 => c2069 h p195 p307
  let n199 : ¬ e199 x := fun p199 => c2082 h p199 p307
  let n267 : ¬ e267 x := fun p267 => c2158 h p267 p307
  let n268 : ¬ e268 x := fun p268 => c2160 h p268 p307
  let n271 : ¬ e271 x := fun p271 => c2164 h p271 p307
  let n272 : ¬ e272 x := fun p272 => c2166 h p272 p307
  let n288 : ¬ e288 x := fun p288 => c2188 h p288 p307
  let n291 : ¬ e291 x := fun p291 => c2194 h p291 p307
  let n300 : ¬ e300 x := fun p300 => c2206 h p300 p307
  let n153 : ¬ e153 x := fun p153 => c4988 h p153 p307 n119 n157 n159 n135 n117
  let p75 : e75 x := Classical.byContradiction fun n75 => c4586 h p307 n78 n119 n43 n75 n39 n79 n76 n117 n42
  let p173 : e173 x := Classical.byContradiction fun n173 => c3863 h p75 p64 n157 n189 n318 n316 n300 n291 n288 n272 n271 n268 n267 n199 n195 n191 n183 n181 n159 n155 n151 n143 n141 n119 n103 n101 n95 n93 n175 n173 n315 n135 n117 n153
  c4359 h p173 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c5007 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n43 : ¬ e43 x := fun p43 => c4990 h p43 n127 p302 n175 n109 n151 n135 n308
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n315 : ¬ e315 x := fun p315 => c4096 h p315 n159 n43 n79 n157 n135 n76 n42
  let n119 : ¬ e119 x := fun p119 => c4795 h p119 n315 n151 n137 n135 n309 n308
  let p64 : e64 x := Classical.byContradiction fun n64 => c4994 h n64 n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let n307 : ¬ e307 x := fun p307 => c5006 h p307 p64 n119 n76 n43 p302 n175 n157 n42 n159 n151 n135 n79 n117
  let n153 : ¬ e153 x := fun p153 => c5004 h p153 n307 n189 n78 n55 n54 n52 n46 n40 n39 n76 n43 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let p111 : e111 x := Classical.byContradiction fun n111 => c5005 h n307 n111 p64 n76 n43 n127 p302 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let n125 : ¬ e125 x := fun p125 => c1048 h p111 p125
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n173 : ¬ e173 x := fun p173 => c1063 h p111 p173
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let p303 : e303 x := Classical.byContradiction fun n303 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  c5000 h p303 n173 n153 n307 p64 n76 n175 n157 n42 n159 n151 n63 n135 n308 n117

theorem c5008 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e280 x) → (¬ e39 x) → (¬ e101 x) → (¬ e120 x) → (¬ e155 x) → (¬ e115 x) → (¬ e153 x) → (¬ e119 x) → (¬ e111 x) → e76 x → (¬ e109 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e117 x) → False :=
  fun p125 n280 n39 n101 n120 n155 n115 n153 n119 n111 p76 n109 n157 n42 n159 n151 n63 n117 =>
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n95 : ¬ e95 x := fun p95 => c855 h p95 p125
  let n103 : ¬ e103 x := fun p103 => c971 h p103 p125
  let n104 : ¬ e104 x := fun p104 => c996 h p104 p125
  let n152 : ¬ e152 x := fun p152 => c1252 h p125 p152
  let n156 : ¬ e156 x := fun p156 => c1254 h p125 p156
  let n160 : ¬ e160 x := fun p160 => c1256 h p125 p160
  let n276 : ¬ e276 x := fun p276 => c1267 h p125 p276
  let n278 : ¬ e278 x := fun p278 => c1268 h p125 p278
  let p94 : e94 x := Classical.byContradiction fun n94 => c4844 h p125 n120 n104 n94 n101 n103 n95 p76 n119 n39 n42 n117
  let n66 : ¬ e66 x := fun p66 => c566 h p66 p94
  c4651 h p94 n160 n156 n152 n111 n66 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n158 n78 n75 n72 n69 n157 n117 n63

theorem c5009 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e280 x) → (¬ e39 x) → (¬ e143 x) → (¬ e189 x) → (¬ e141 x) → (¬ e191 x) → (¬ e155 x) → (¬ e315 x) → (¬ e153 x) → (¬ e173 x) → (¬ e119 x) → (¬ e111 x) → (¬ e307 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n280 n39 n143 n189 n141 n191 n155 n315 n153 n173 n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5007 h n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n165 : ¬ e165 x := fun p165 => c4630 h p165 n155 n119 n159 n151 n39 n153 n135 p76 n157 n117 n63 n42
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n101 : ¬ e101 x := fun p101 => c4864 h n191 n304 n127 p101 n316 n155 n173 n175 n153 n307 n177 n319 n197 n157 n151 n315 n189 n137 n135 n309 n308
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n120 : ¬ e120 x := fun p120 => c4846 h p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n125 : ¬ e125 x := fun p125 => c5008 h p125 n280 n39 n101 n120 n155 n115 n153 n119 n111 p76 n109 n157 n42 n159 n151 n63 n117
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n66 : ¬ e66 x := fun p66 => c576 h p66 p167
  let n152 : ¬ e152 x := fun p152 => c1688 h p152 p167
  let n156 : ¬ e156 x := fun p156 => c1743 h p156 p167
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  let n179 : ¬ e179 x := fun p179 => c1812 h p167 p179
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n276 : ¬ e276 x := fun p276 => c1827 h p167 p276
  let n113 : ¬ e113 x := fun p113 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let p93 : e93 x := Classical.byContradiction fun n93 => c4626 h n141 n93 n276 n165 n125 n111 n315 n191 n115 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n151 n137 n39 n177 n309 n153 n135 n109 p76 n157 n117 n63 n42 n308
  let n275 : ¬ e275 x := fun p275 => c818 h p93 p275
  let n277 : ¬ e277 x := fun p277 => c2562 h p76 p93 p277
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let p278 : e278 x := Classical.byContradiction fun n278 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let p183 : e183 x := Classical.byContradiction fun n183 => c4997 h n143 n141 n183 n199 n179 n311 n319 n197 n177 n173 n307 p302 n175 n157 n159 n137 n135 n309 n308
  c1981 h p183 p278

theorem c5010 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e143 x) → (¬ e189 x) → (¬ e141 x) → (¬ e191 x) → (¬ e155 x) → (¬ e315 x) → (¬ e153 x) → (¬ e173 x) → (¬ e119 x) → (¬ e111 x) → (¬ e307 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n39 n143 n189 n141 n191 n155 n315 n153 n173 n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5007 h n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let p280 : e280 x := Classical.byContradiction fun n280 => c5009 h n280 n39 n143 n189 n141 n191 n155 n315 n153 n173 n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n123 : ¬ e123 x := fun p123 => c1243 h p123 p280
  c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308

theorem c5011 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e155 x) → (¬ e115 x) → (¬ e153 x) → (¬ e119 x) → (¬ e111 x) → e76 x → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p39 n155 n115 n153 n119 n111 p76 p302 n175 n109 n157 n159 n151 n63 n135 n308 n117 =>
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n114 : ¬ e114 x := fun p114 => c2444 h p39 p76 p114
  c4613 h n111 n155 n316 n304 n175 n119 n115 n159 n151 n114 p39 n153 n135 n109 n158 n118 n78 n75 n72 n69 n157 n117 n63 n308

theorem c5012 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e189 x) → (¬ e191 x) → (¬ e165 x) → (¬ e315 x) → (¬ e303 x) → (¬ e173 x) → (¬ e307 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e151 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p143 n189 n191 n165 n315 n303 n173 n307 n127 p302 n175 n151 n135 n308 =>
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n125 : ¬ e125 x := fun p125 => c1250 h p125 p143
  let n167 : ¬ e167 x := fun p167 => c1570 h p143 p167
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5013 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e189 x) → (¬ e191 x) → (¬ e155 x) → (¬ e315 x) → (¬ e153 x) → (¬ e173 x) → (¬ e119 x) → (¬ e111 x) → (¬ e307 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n189 n191 n155 n315 n153 n173 n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5007 h n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n39 : ¬ e39 x := fun p39 => c5011 h p39 n155 n115 n153 n119 n111 p76 p302 n175 n109 n157 n159 n151 n63 n135 n308 n117
  let n165 : ¬ e165 x := fun p165 => c4630 h p165 n155 n119 n159 n151 n39 n153 n135 p76 n157 n117 n63 n42
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n143 : ¬ e143 x := fun p143 => c5012 h p143 n189 n191 n165 n315 n303 n173 n307 n127 p302 n175 n151 n135 n308
  let p141 : e141 x := Classical.byContradiction fun n141 => c5010 h n39 n143 n189 n141 n191 n155 n315 n153 n173 n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n125 : ¬ e125 x := fun p125 => c1249 h p125 p141
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n317 : ¬ e317 x := fun p317 => c1553 h p141 p317
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c5014 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → (¬ e39 x) → (¬ e115 x) → (¬ e119 x) → (¬ e111 x) → e76 x → (¬ e109 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e63 x) → (¬ e135 x) → (¬ e117 x) → False :=
  fun p189 n39 n115 n119 n111 p76 n109 n157 n42 n159 n63 n135 n117 =>
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n66 : ¬ e66 x := fun p66 => c580 h p66 p189
  let n93 : ¬ e93 x := fun p93 => c809 h p93 p189
  let n95 : ¬ e95 x := fun p95 => c867 h p95 p189
  let n96 : ¬ e96 x := fun p96 => c895 h p96 p189
  let n101 : ¬ e101 x := fun p101 => c936 h p101 p189
  let n103 : ¬ e103 x := fun p103 => c985 h p103 p189
  let n112 : ¬ e112 x := fun p112 => c1085 h p112 p189
  let n113 : ¬ e113 x := fun p113 => c1094 h p113 p189
  let n120 : ¬ e120 x := fun p120 => c1185 h p120 p189
  let n143 : ¬ e143 x := fun p143 => c1575 h p143 p189
  let n160 : ¬ e160 x := fun p160 => c1780 h p160 p189
  let n102 : ¬ e102 x := fun p102 => c2572 h p76 p102 p189
  let n114 : ¬ e114 x := fun p114 => c2575 h p76 p114 p189
  let n104 : ¬ e104 x := fun p104 => c4654 h p104 n143 n160 n159 n39 n135 n158 n78 n75 n54 n157 n42
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n110 : ¬ e110 x := fun p110 => c4619 h p110 n101 n103 n104 n96 n95 n120 n119 n39 p76 n117 n42
  let n116 : ¬ e116 x := fun p116 => c826 h p94 p116
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c5015 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e94 x) → (¬ e125 x) → (¬ e103 x) → (¬ e101 x) → e191 x → (¬ e189 x) → (¬ e39 x) → (¬ e155 x) → (¬ e315 x) → (¬ e153 x) → (¬ e173 x) → (¬ e119 x) → (¬ e307 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p183 n94 n125 n103 n101 p191 n189 n39 n155 n315 n153 n173 n119 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5007 h n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n143 : ¬ e143 x := fun p143 => c4998 h p143 n199 n179 n319 n197 n177 p302 n157 n159 n137 n309
  let n104 : ¬ e104 x := fun p104 => c4654 h p104 n143 n160 n159 n39 n135 n158 n78 n75 n54 n157 n42
  let n293 : ¬ e293 x := fun p293 => c2599 h p76 p191 p293
  let n313 : ¬ e313 x := fun p313 => c2601 h p76 p191 p313
  let n300 : ¬ e300 x := fun p300 => c2046 h p191 p300
  let n289 : ¬ e289 x := fun p289 => c2045 h p191 p289
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n299 : ¬ e299 x := fun p299 => c702 h p76 p299
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n290 : ¬ e290 x := fun p290 => c2596 h p76 p183 p290
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let n105 : ¬ e105 x := fun p105 => c1019 h p105 p145
  let n93 : ¬ e93 x := fun p93 => c4636 h p93 n105 n290 n294 n187 n293 n185 n300 n289 n199 n179 n119 n177 p76 n117
  let p95 : e95 x := Classical.byContradiction fun n95 => c4635 h n93 n104 n103 n94 n101 n95 p191 n125 n115 n315 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n159 n151 n39 n153 n135 n109 p76 n157 n117 n63 n42 n308
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n99 : ¬ e99 x := fun p99 => c846 h p95 p99
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  c3899 h p183 n294 n290 n99 n97 n107 n105 n299 n197 n185 n300 n289 n199 n179 n177 n119 n117

theorem c5016 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → (¬ e315 x) → (¬ e153 x) → (¬ e173 x) → (¬ e119 x) → (¬ e111 x) → (¬ e307 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n155 n315 n153 n173 n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5007 h n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n39 : ¬ e39 x := fun p39 => c5011 h p39 n155 n115 n153 n119 n111 p76 p302 n175 n109 n157 n159 n151 n63 n135 n308 n117
  let n189 : ¬ e189 x := fun p189 => c5014 h p189 n39 n115 n119 n111 p76 n109 n157 n42 n159 n63 n135 n117
  let n120 : ¬ e120 x := fun p120 => c4846 h p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c5013 h n189 n191 n155 n315 n153 n173 n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n116 : ¬ e116 x := fun p116 => c1137 h p116 p191
  let n152 : ¬ e152 x := fun p152 => c1692 h p152 p191
  let n156 : ¬ e156 x := fun p156 => c1747 h p156 p191
  let n160 : ¬ e160 x := fun p160 => c1781 h p160 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  let n280 : ¬ e280 x := fun p280 => c2043 h p191 p280
  let n311 : ¬ e311 x := fun p311 => c2600 h p76 p191 p311
  let n113 : ¬ e113 x := fun p113 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n143 : ¬ e143 x := fun p143 => c4998 h p143 n199 n179 n319 n197 n177 p302 n157 n159 n137 n309
  let n101 : ¬ e101 x := fun p101 => c4659 h p101 n113 n280 n278 n276 n155 n115 n111 n119 n159 n151 n153 n109 n279 n157 n117
  let n103 : ¬ e103 x := fun p103 => c4653 h p103 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117
  let n125 : ¬ e125 x := fun p125 => c5008 h p125 n280 n39 n101 n120 n155 n115 n153 n119 n111 p76 n109 n157 n42 n159 n151 n63 n117
  let n94 : ¬ e94 x := fun p94 => c4651 h p94 n160 n156 n152 n111 n66 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n158 n78 n75 n72 n69 n157 n117 n63
  let n104 : ¬ e104 x := fun p104 => c4654 h p104 n143 n160 n159 n39 n135 n158 n78 n75 n54 n157 n42
  let n183 : ¬ e183 x := fun p183 => c5015 h p183 n94 n125 n103 n101 p191 n189 n39 n155 n315 n153 n173 n119 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p141 : e141 x := Classical.byContradiction fun n141 => c4997 h n143 n141 n183 n199 n179 n311 n319 n197 n177 n173 n307 p302 n175 n157 n159 n137 n135 n309 n308
  let n277 : ¬ e277 x := fun p277 => c1543 h p141 p277
  let p275 : e275 x := Classical.byContradiction fun n275 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n93 : ¬ e93 x := fun p93 => c818 h p93 p275
  let n114 : ¬ e114 x := fun p114 => c1110 h p114 p275
  let p95 : e95 x := Classical.byContradiction fun n95 => c4635 h n93 n104 n103 n94 n101 n95 p191 n125 n115 n315 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n159 n151 n39 n153 n135 n109 p76 n157 n117 n63 n42 n308
  let p110 : e110 x := Classical.byContradiction fun n110 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  c850 h p95 p110

theorem c5017 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e315 x) → (¬ e153 x) → (¬ e173 x) → (¬ e119 x) → (¬ e111 x) → (¬ e307 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n315 n153 n173 n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5007 h n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let p155 : e155 x := Classical.byContradiction fun n155 => c5016 h n155 n315 n153 n173 n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n123 : ¬ e123 x := fun p123 => c1221 h p123 p155
  let n189 : ¬ e189 x := fun p189 => c1735 h p155 p189
  c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308

theorem c5018 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e119 x) → e76 x → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e135 x) → (¬ e117 x) → False :=
  fun p315 n119 p76 n157 n42 n159 n135 n117 =>
  let n39 : ¬ e39 x := fun p39 => c210 h p39 p315
  c4640 h p315 n119 n159 n39 n135 p76 n157 n117 n42

theorem c5019 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e119 x) → e76 x → (¬ e135 x) → False :=
  fun p153 n119 p76 n135 =>
  let p99 : e99 x := Classical.byContradiction fun n99 => c3701 h p76 p153 n135 n99
  c3399 h p99 n119 p76 p153

theorem c5020 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e119 x) → (¬ e111 x) → (¬ e307 x) → (¬ e127 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c5007 h n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n315 : ¬ e315 x := fun p315 => c5018 h p315 n119 p76 n157 n42 n159 n135 n117
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let p173 : e173 x := Classical.byContradiction fun n173 => c5017 h n315 n153 n173 n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c197 h p39 p173
  c4658 h p173 n119 n159 n151 n39 n153 n109 p76 n157 n117 n63 n42

theorem c5021 {x : ℕ → ℤ} (h : OddEvenBad x) : e119 x → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun p119 n151 n137 n135 n309 n308 =>
  let n315 : ¬ e315 x := fun p315 => c1167 h p119 p315
  c4795 h p119 n315 n151 n137 n135 n309 n308

theorem c5022 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e303 x) → (¬ e153 x) → (¬ e173 x) → (¬ e315 x) → e127 x → (¬ e111 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n75 n303 n153 n173 n315 p127 n111 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n155 : ¬ e155 x := fun p155 => c1283 h p127 p155
  let n39 : ¬ e39 x := fun p39 => c4699 h p127 p39 n63
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n115 : ¬ e115 x := fun p115 => c1114 h p115 p127
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n76 : ¬ e76 x := fun p76 => c4648 h p127 n155 n115 n119 n159 n151 n137 n39 n153 n135 n109 p76 n157 n117 n63 n42
  let n93 : ¬ e93 x := fun p93 => c4647 h p93 p127 n151 n137 n109
  let n120 : ¬ e120 x := fun p120 => c1171 h p120 p127
  let n104 : ¬ e104 x := fun p104 => c997 h p104 p127
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n96 : ¬ e96 x := fun p96 => c885 h p96 p127
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n73 : ¬ e73 x := fun p73 => c659 h p73 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n64 : ¬ e64 x := fun p64 => c4995 h n155 n75 n115 n303 n173 n153 n111 p64 n119 n76 p302 n175 n157 n42 n159 n151 n63 n137 n135 n308 n117
  let p239 : e239 x := Classical.byContradiction fun n239 => c4987 h n153 n111 n239 n155 n73 n315 n64 n119 n76 p302 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let p40 : e40 x := Classical.byContradiction fun n40 => c4582 h p127 p239 n43 n75 n159 n135 n40 n39 n79 n76 n157 n42
  let p94 : e94 x := Classical.byContradiction fun n94 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  c224 h p40 p94

theorem c5023 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → (¬ e76 x) → (¬ e153 x) → (¬ e315 x) → e127 x → (¬ e111 x) → (¬ e307 x) → (¬ e304 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p75 n76 n153 n315 p127 n111 n307 n304 n175 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n155 : ¬ e155 x := fun p155 => c1283 h p127 p155
  let n115 : ¬ e115 x := fun p115 => c1114 h p115 p127
  let n55 : ¬ e55 x := fun p55 => c466 h p55 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let p64 : e64 x := Classical.byContradiction fun n64 => c4991 h n153 n111 n307 n239 n64 n315 n76 n304 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  c4349 h p127 n111 n115 n155 n277 n275 n109 n55 n52 n49 n43 n40 n159 n119 n137 p75 n151 n135 n79 n157 n76 n117 n153 n46

theorem c5024 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e173 x) → (¬ e315 x) → (¬ e111 x) → (¬ e307 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n173 n315 n111 n307 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p127 : e127 x := Classical.byContradiction fun n127 => c5020 h n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c4699 h p127 p39 n63
  let n155 : ¬ e155 x := fun p155 => c1283 h p127 p155
  let n115 : ¬ e115 x := fun p115 => c1114 h p115 p127
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n76 : ¬ e76 x := fun p76 => c4648 h p127 n155 n115 n119 n159 n151 n137 n39 n153 n135 n109 p76 n157 n117 n63 n42
  let n75 : ¬ e75 x := fun p75 => c5023 h p75 n76 n153 n315 p127 n111 n307 n304 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let p303 : e303 x := Classical.byContradiction fun n303 => c5022 h n75 n303 n153 n173 n315 p127 n111 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p64 : e64 x := Classical.byContradiction fun n64 => c4982 h p303 n173 n111 n307 n315 n64 n119 n76 p302 n175 n109 n157 n151 n137 n135 n309 n308 n117
  c5000 h p303 n173 n153 n307 p64 n76 n175 n157 n42 n159 n151 n63 n135 n308 n117

theorem c5025 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → e153 x → (¬ e173 x) → e127 x → (¬ e307 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n75 p153 n173 p127 n307 n175 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n99 : ¬ e99 x := fun p99 => c913 h p99 p127
  let n76 : ¬ e76 x := fun p76 => c3701 h p76 p153 n135 n99
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n272 : ¬ e272 x := fun p272 => c1299 h p127 p272
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n232 : ¬ e232 x := fun p232 => c1292 h p127 p232
  let n160 : ¬ e160 x := fun p160 => c1286 h p127 p160
  let n144 : ¬ e144 x := fun p144 => c1280 h p127 p144
  let n143 : ¬ e143 x := fun p143 => c1279 h p127 p143
  let n123 : ¬ e123 x := fun p123 => c1212 h p123 p127
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n55 : ¬ e55 x := fun p55 => c466 h p55 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p46 : e46 x := Classical.byContradiction fun n46 => c4517 h n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let n64 : ¬ e64 x := fun p64 => c371 h p46 p64
  let n177 : ¬ e177 x := fun p177 => c376 h p46 p177
  let n121 : ¬ e121 x := fun p121 => c4499 h p121 n40 n43 n119 n159 n280 n279 n272 n240 n239 n232 n160 n158 n144 n143 n141 n103 n101 n78 n55 n54 n52 n75 n135 n79 n76 n157 n117 n42
  c4602 h n173 n121 n307 n75 n123 n43 n137 n175 p153 n135 n309 n177 n64 n40 n308 n76 n157 n63 n42

theorem c5026 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e315 x) → (¬ e111 x) → (¬ e307 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n173 n315 n111 n307 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p127 : e127 x := Classical.byContradiction fun n127 => c5020 h n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n272 : ¬ e272 x := fun p272 => c1299 h p127 p272
  let n268 : ¬ e268 x := fun p268 => c1297 h p127 p268
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n232 : ¬ e232 x := fun p232 => c1292 h p127 p232
  let n228 : ¬ e228 x := fun p228 => c1290 h p127 p228
  let n220 : ¬ e220 x := fun p220 => c1288 h p127 p220
  let n208 : ¬ e208 x := fun p208 => c1287 h p127 p208
  let n143 : ¬ e143 x := fun p143 => c1279 h p127 p143
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n99 : ¬ e99 x := fun p99 => c913 h p99 p127
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n55 : ¬ e55 x := fun p55 => c466 h p55 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5024 h n153 n173 n315 n111 n307 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n235 : ¬ e235 x := fun p235 => c1706 h p153 p235
  let n76 : ¬ e76 x := fun p76 => c3701 h p76 p153 n135 n99
  let p75 : e75 x := Classical.byContradiction fun n75 => c5025 h n75 p153 n173 p127 n307 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let p40 : e40 x := Classical.byContradiction fun n40 => c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let n46 : ¬ e46 x := fun p46 => c212 h p40 p46
  let n64 : ¬ e64 x := fun p64 => c216 h p40 p64
  c4502 h p127 p40 n64 n235 n137 n151 n46

theorem c5027 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → e173 x → (¬ e315 x) → e127 x → (¬ e111 x) → (¬ e307 x) → (¬ e304 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 p173 n315 p127 n111 n307 n304 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n39 : ¬ e39 x := fun p39 => c4699 h p127 p39 n63
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n141 : ¬ e141 x := fun p141 => c1522 h p141 p173
  let n101 : ¬ e101 x := fun p101 => c934 h p101 p173
  let n76 : ¬ e76 x := fun p76 => c4862 h p127 n101 n141 p76 n157 n119 n159 n151 n109 n39 n42 n137 n135 n117
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n160 : ¬ e160 x := fun p160 => c1286 h p127 p160
  let n156 : ¬ e156 x := fun p156 => c1284 h p127 p156
  let n155 : ¬ e155 x := fun p155 => c1283 h p127 p155
  let n152 : ¬ e152 x := fun p152 => c1282 h p127 p152
  let n115 : ¬ e115 x := fun p115 => c1114 h p115 p127
  let n66 : ¬ e66 x := fun p66 => c568 h p66 p127
  let n55 : ¬ e55 x := fun p55 => c466 h p55 p127
  let n44 : ¬ e44 x := fun p44 => c343 h p44 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n75 : ¬ e75 x := fun p75 => c5023 h p75 n76 n153 n315 p127 n111 n307 n304 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let p64 : e64 x := Classical.byContradiction fun n64 => c4984 h n75 p173 n111 n240 n43 n64 n119 n76 n157 n42 n159 n151 n137 n135 n79 n117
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
  let n41 : ¬ e41 x := fun p41 => c4045 h p64 n75 n157 n280 n278 n276 n160 n159 n156 n155 n152 n151 n119 n115 n111 n79 p41 n76 n117 n153 n46 n63
  c4163 h n75 n154 n160 n159 n156 n155 n152 n150 n80 n78 n72 n69 n66 n56 n55 n54 n52 n44 n40 n39 n79 n151 n157 n41 n43 n76 n153 n63 n42

theorem c5028 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e315 x) → (¬ e111 x) → (¬ e307 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n315 n111 n307 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p127 : e127 x := Classical.byContradiction fun n127 => c5020 h n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c4699 h p127 p39 n63
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n55 : ¬ e55 x := fun p55 => c466 h p55 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p173 : e173 x := Classical.byContradiction fun n173 => c5026 h n173 n315 n111 n307 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n101 : ¬ e101 x := fun p101 => c934 h p101 p173
  let n141 : ¬ e141 x := fun p141 => c1522 h p141 p173
  let n76 : ¬ e76 x := fun p76 => c4862 h p127 n101 n141 p76 n157 n119 n159 n151 n109 n39 n42 n137 n135 n117
  let p153 : e153 x := Classical.byContradiction fun n153 => c5027 h n153 p173 n315 p127 n111 n307 n304 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let p64 : e64 x := Classical.byContradiction fun n64 => c4603 h p173 p153 n64 n79 n76
  let n75 : ¬ e75 x := fun p75 => c4488 h p173 p75 n159 n55 n52 n119 n43 n135 n79 n76 n157 n117
  let p46 : e46 x := Classical.byContradiction fun n46 => c4792 h p153 n75 n76 n157 n240 n78 n55 n54 n52 n46 n40 n39 n43 n159 n151 n63 n42 n137 n135 n117 n308
  c371 h p46 p64

theorem c5029 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e307 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n111 n307 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p127 : e127 x := Classical.byContradiction fun n127 => c5020 h n119 n111 n307 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n39 : ¬ e39 x := fun p39 => c4699 h p127 p39 n63
  let p315 : e315 x := Classical.byContradiction fun n315 => c5028 h n315 n111 n307 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p76 : e76 x := Classical.byContradiction fun n76 => c4069 h p315 n39 n159 n43 n79 n157 n135 n76 n42
  c4640 h p315 n119 n159 n39 n135 p76 n157 n117 n42

theorem c5030 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n307 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n282 : ¬ e282 x := fun p282 => c2177 h p282 p302
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p111 : e111 x := Classical.byContradiction fun n111 => c5029 h n111 n307 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n125 : ¬ e125 x := fun p125 => c1048 h p111 p125
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n173 : ¬ e173 x := fun p173 => c1063 h p111 p173
  let n177 : ¬ e177 x := fun p177 => c1065 h p111 p177
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n189 : ¬ e189 x := fun p189 => c4939 h p189 p111 n179 n173 n177 n175 n282
  let p76 : e76 x := Classical.byContradiction fun n76 => c5007 h n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n315 : ¬ e315 x := fun p315 => c5018 h p315 n119 p76 n157 n42 n159 n135 n117
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5031 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p307 : e307 x := Classical.byContradiction fun n307 => c5030 h n307 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c208 h p39 p307
  let n43 : ¬ e43 x := fun p43 => c327 h p43 p307
  let n73 : ¬ e73 x := fun p73 => c676 h p73 p307
  let n93 : ¬ e93 x := fun p93 => c821 h p93 p307
  let n94 : ¬ e94 x := fun p94 => c841 h p94 p307
  let n95 : ¬ e95 x := fun p95 => c878 h p95 p307
  let n96 : ¬ e96 x := fun p96 => c902 h p96 p307
  let n101 : ¬ e101 x := fun p101 => c944 h p101 p307
  let n102 : ¬ e102 x := fun p102 => c964 h p102 p307
  let n103 : ¬ e103 x := fun p103 => c990 h p103 p307
  let n104 : ¬ e104 x := fun p104 => c1015 h p104 p307
  let n120 : ¬ e120 x := fun p120 => c1188 h p120 p307
  let n155 : ¬ e155 x := fun p155 => c1738 h p155 p307
  let n236 : ¬ e236 x := fun p236 => c2126 h p236 p307
  let n238 : ¬ e238 x := fun p238 => c2135 h p238 p307
  let n240 : ¬ e240 x := fun p240 => c2138 h p240 p307
  let n237 : ¬ e237 x := fun p237 => c3579 h p307 n135 n119 n117 n159 p237 n157
  let n76 : ¬ e76 x := fun p76 => c4657 h p307 n119 p76 n42
  let n153 : ¬ e153 x := fun p153 => c4988 h p153 p307 n119 n157 n159 n135 n117
  let n64 : ¬ e64 x := fun p64 => c5006 h p307 p64 n119 n76 n43 p302 n175 n157 n42 n159 n151 n135 n79 n117
  let n239 : ¬ e239 x := fun p239 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  let p127 : e127 x := Classical.byContradiction fun n127 => c5007 h n76 n127 p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n70 : ¬ e70 x := fun p70 => c3841 h p70 n157 p127 n117 n153
  let p235 : e235 x := Classical.byContradiction fun n235 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c4972 h p235 n239 n240 n76 n157 n159 n137 n79

theorem c5032 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e46 x) → (¬ e191 x) → (¬ e189 x) → (¬ e304 x) → (¬ e303 x) → (¬ e155 x) → (¬ e75 x) → (¬ e64 x) → (¬ e43 x) → (¬ e39 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n46 n191 n189 n304 n303 n155 n75 n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let p239 : e239 x := Classical.byContradiction fun n239 => c4991 h n153 n111 n307 n239 n64 n315 n76 n304 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n41 : ¬ e41 x := fun p41 => c4376 h n173 p239 n64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  let n165 : ¬ e165 x := fun p165 => c4077 h p165 n173 n307 n155 n39 n78 n159 n175 n115 n137 n75 n43 n119 n64 n151 n79 n157 n135 n41 n308 n76 n117 n153 n46 n42
  let n125 : ¬ e125 x := fun p125 => c4405 h p125 n43 n41 n77 n53 n80 n78 n75 n56 n55 n54 n52 n79 n76 n42
  let n316 : ¬ e316 x := fun p316 => c4414 h p316 n111 n307 n43 n309 n175 n64 n109 n137 n41 n151 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n46 n42
  let n120 : ¬ e120 x := fun p120 => c4241 h p120 n189 n165 n125 n316 n173 n304 n127 n307 n315 n303 n175 n151 n135 n308
  let n70 : ¬ e70 x := fun p70 => c4264 h n191 n316 n304 n173 n165 n125 n127 p70 n315 n307 n303 n175 n151 n135 n157 n308 n153
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let p95 : e95 x := Classical.byContradiction fun n95 => c4239 h n191 n120 n189 n165 n125 n155 n316 n173 n109 n304 n127 n39 n95 n307 n43 n70 n159 n303 n175 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n42
  c862 h p95 p167

theorem c5033 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → (¬ e189 x) → (¬ e304 x) → (¬ e303 x) → (¬ e155 x) → (¬ e75 x) → (¬ e64 x) → (¬ e43 x) → (¬ e39 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n191 n189 n304 n303 n155 n75 n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let p239 : e239 x := Classical.byContradiction fun n239 => c4991 h n153 n111 n307 n239 n64 n315 n76 n304 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p46 : e46 x := Classical.byContradiction fun n46 => c5032 h n46 n191 n189 n304 n303 n155 n75 n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let n235 : ¬ e235 x := fun p235 => c377 h p46 p235
  let p316 : e316 x := Classical.byContradiction fun n316 => c4578 h n127 n191 n189 n316 n304 n115 n307 p239 n119 n173 n175 n43 n75 n159 n151 n153 n135 n40 n39 n308 n76 n157 n117 n63 n42
  let n123 : ¬ e123 x := fun p123 => c4590 h p123 n43 n240 n75 n159 n151 n153 n235 n64 n40 n39 n79 n76 n157 n117 n63 n42
  let p94 : e94 x := Classical.byContradiction fun n94 => c4375 h p316 n173 n123 p239 n175 n119 n137 n309 n307 n94 n135 n308 n42
  let p41 : e41 x := Classical.byContradiction fun n41 => c4805 h n41 n127 n80 n77 n56 n53 n303 n52 n55 n40 n307 n78 n175 n123 n75 n76 n43 n151 n315 n189 n64 n54 n39 n42 n137 n135 n309 n308
  c258 h p41 p94

theorem c5034 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e239 x → (¬ e115 x) → (¬ e75 x) → (¬ e64 x) → (¬ e43 x) → (¬ e39 x) → (¬ e153 x) → (¬ e76 x) → (¬ e111 x) → (¬ e109 x) → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p191 p239 n115 n75 n64 n43 n39 n153 n76 n111 n109 n119 n157 n42 n159 n151 n63 n79 n117 =>
  let n118 : ¬ e118 x := fun p118 => c1145 h p118 p239
  let n114 : ¬ e114 x := fun p114 => c1109 h p114 p239
  let n113 : ¬ e113 x := fun p113 => c1101 h p113 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n69 : ¬ e69 x := fun p69 => c619 h p69 p239
  let n66 : ¬ e66 x := fun p66 => c581 h p66 p191
  let n72 : ¬ e72 x := fun p72 => c654 h p72 p191
  let n73 : ¬ e73 x := fun p73 => c674 h p73 p191
  let n112 : ¬ e112 x := fun p112 => c1086 h p112 p191
  let n116 : ¬ e116 x := fun p116 => c1137 h p116 p191
  let n120 : ¬ e120 x := fun p120 => c1186 h p120 p191
  let n70 : ¬ e70 x := fun p70 => c4266 h p191 p70 n159 n115 n111 n119 n151 n157 n117 n153
  let p110 : e110 x := Classical.byContradiction fun n110 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let n41 : ¬ e41 x := fun p41 => c4957 h n72 n69 n116 n112 n120 p41 n113 n73 n80 n70 n78 n75 n115 n111 n64 n119 n77 n76 n109 n63 n79 n117
  let n95 : ¬ e95 x := fun p95 => c850 h p95 p110
  c4066 h p110 p239 n120 n39 n78 n95 n75 n43 n119 n79 n41 n76 n42

theorem c5035 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e303 x) → (¬ e155 x) → (¬ e75 x) → (¬ e64 x) → (¬ e43 x) → (¬ e39 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n304 n303 n155 n75 n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p239 : e239 x := Classical.byContradiction fun n239 => c4991 h n153 n111 n307 n239 n64 n315 n76 n304 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n191 : ¬ e191 x := fun p191 => c5034 h p191 p239 n115 n75 n64 n43 n39 n153 n76 n111 n109 n119 n157 n42 n159 n151 n63 n79 n117
  let p189 : e189 x := Classical.byContradiction fun n189 => c5033 h n191 n189 n304 n303 n155 n75 n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n40 : ¬ e40 x := fun p40 => c236 h p40 p189
  c4581 h p189 p239 n43 n75 n40 n79 n76 n42

theorem c5036 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e303 x) → (¬ e155 x) → (¬ e64 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n239 n303 n155 n64 n153 n315 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let n123 : ¬ e123 x := fun p123 => c4556 h p123 n240 n159 n239 n119 n151 n153 n235 n64 n79 n76 n157 n117
  let p177 : e177 x := Classical.byContradiction fun n177 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let p46 : e46 x := Classical.byContradiction fun n46 => c4332 h n155 n123 n46 n315 n303 n175 n159 n64 n309 n119 n137 n239 n151 n135 n79 n157 n308 n76 n117 n153
  c376 h p46 p177

theorem c5037 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e46 x) → e239 x → e304 x → (¬ e115 x) → (¬ e303 x) → (¬ e75 x) → (¬ e55 x) → (¬ e64 x) → (¬ e43 x) → (¬ e173 x) → (¬ e153 x) → (¬ e76 x) → (¬ e111 x) → (¬ e307 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n46 p239 p304 n115 n303 n75 n55 n64 n43 n173 n153 n76 n111 n307 n175 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n41 : ¬ e41 x := fun p41 => c4376 h n173 p239 n64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  let n28 : ¬ e28 x := fun p28 => c3824 h p239 n79 n43 n41 p28 n76 n42
  let p123 : e123 x := Classical.byContradiction fun n123 => c4415 h n123 p304 n307 n43 n309 n175 n137 n41 n135 n77 n53 n80 n78 n75 n56 n55 n54 n52 n308 n76 n42
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n70 : ¬ e70 x := fun p70 => c4203 h p123 p70 n111 n115 n119 n151 n157 n117 n153
  c4259 h n95 n28 n43 n70 n159 n303 n78 n175 n115 n111 n119 n137 n64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42

theorem c5038 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e303 x) → (¬ e155 x) → (¬ e75 x) → (¬ e64 x) → (¬ e43 x) → (¬ e39 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n303 n155 n75 n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n55 : ¬ e55 x := fun p55 => c4978 h p55 n173 n315 n64 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p304 : e304 x := Classical.byContradiction fun n304 => c5035 h n304 n303 n155 n75 n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p239 : e239 x := Classical.byContradiction fun n239 => c5036 h n239 n303 n155 n64 n153 n315 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let p46 : e46 x := Classical.byContradiction fun n46 => c5037 h n46 p239 p304 n115 n303 n75 n55 n64 n43 n173 n153 n76 n111 n307 n175 n157 n151 n63 n137 n135 n309 n308 n117
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let n235 : ¬ e235 x := fun p235 => c377 h p46 p235
  let n123 : ¬ e123 x := fun p123 => c4590 h p123 n43 n240 n75 n159 n151 n153 n235 n64 n40 n39 n79 n76 n157 n117 n63 n42
  let p121 : e121 x := Classical.byContradiction fun n121 => c4541 h n307 p239 p304 n173 n123 n175 n137 n75 n119 n151 n43 n121 n135 n309 n39 n308 n76 n117 n42
  let n27 : ¬ e27 x := fun p27 => c113 h p27 p121
  c4584 h p121 p239 n43 n75 n27 n109 n39 n79 n76 n63 n42

theorem c5039 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → (¬ e75 x) → (¬ e64 x) → (¬ e43 x) → (¬ e39 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n155 n75 n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p303 : e303 x := Classical.byContradiction fun n303 => c5038 h n303 n155 n75 n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n73 : ¬ e73 x := fun p73 => c675 h p73 p303
  let n236 : ¬ e236 x := fun p236 => c2125 h p236 p303
  let n238 : ¬ e238 x := fun p238 => c2134 h p238 p303
  let n239 : ¬ e239 x := fun p239 => c4270 h p239 p303
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  let p304 : e304 x := Classical.byContradiction fun n304 => c4991 h n153 n111 n307 n239 n64 n315 n76 n304 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let p177 : e177 x := Classical.byContradiction fun n177 => c4841 h n153 n235 n177 n239 n76 n157 n151 n315 n109 n64 n137 n135 n309 n117 n308
  let p70 : e70 x := Classical.byContradiction fun n70 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  let n276 : ¬ e276 x := fun p276 => c3575 h p304 n307 n308 p276 n135
  let n115 : ¬ e115 x := fun p115 => c3561 h p304 n308 n307 n309 p115 n135
  c3883 h p177 n111 n276 p70 n115 n119 n155 n159 n151 n157 n117 n153

theorem c5040 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → (¬ e173 x) → (¬ e315 x) → (¬ e175 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun p155 n173 n315 n175 n151 n137 n135 n309 n308 =>
  let n123 : ¬ e123 x := fun p123 => c1221 h p123 p155
  let n177 : ¬ e177 x := fun p177 => c1730 h p155 p177
  let n189 : ¬ e189 x := fun p189 => c1735 h p155 p189
  c4573 h p155 n189 n173 n123 n175 n315 n137 n151 n135 n309 n177 n308

theorem c5041 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e43 x) → (¬ e39 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p75 : e75 x := Classical.byContradiction fun n75 => c5039 h n155 n75 n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let p303 : e303 x := Classical.byContradiction fun n303 => c5036 h n239 n303 n155 n64 n153 n315 n76 n175 n109 n157 n151 n137 n135 n309 n308 n117
  c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308

theorem c5042 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e316 x) → (¬ e304 x) → (¬ e75 x) → (¬ e115 x) → (¬ e303 x) → e64 x → (¬ e155 x) → (¬ e173 x) → (¬ e153 x) → (¬ e76 x) → (¬ e111 x) → (¬ e175 x) → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n316 n304 n75 n115 n303 p64 n155 n173 n153 n76 n111 n175 n119 n157 n42 n159 n151 n63 n137 n135 n308 n117 =>
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n41 : ¬ e41 x := fun p41 => c4380 h n304 n316 n155 n173 p64 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  c4301 h n304 n316 n155 n173 n115 n303 n111 n175 n159 n119 p64 n75 n41 n151 n135 n79 n157 n308 n76 n117 n153 n63 n42

theorem c5043 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e75 x) → (¬ e115 x) → e64 x → (¬ e39 x) → (¬ e153 x) → (¬ e76 x) → (¬ e111 x) → (¬ e109 x) → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p121 n75 n115 p64 n39 n153 n76 n111 n109 n119 n157 n42 n159 n151 n63 n79 n117 =>
  let n27 : ¬ e27 x := fun p27 => c113 h p27 p121
  let n30 : ¬ e30 x := fun p30 => c138 h p30 p121
  let n32 : ¬ e32 x := fun p32 => c155 h p32 p121
  let n41 : ¬ e41 x := fun p41 => c4382 h p121 n111 n30 n109 n39 p41 n27 n63 n42
  c4305 h p121 n115 n111 n159 n119 n30 p64 n75 n41 n151 n79 n157 n32 n27 n76 n117 n153 n63 n42

theorem c5044 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e75 x) → (¬ e115 x) → e64 x → (¬ e43 x) → (¬ e39 x) → (¬ e155 x) → (¬ e153 x) → (¬ e76 x) → (¬ e111 x) → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p123 n75 n115 p64 n43 n39 n155 n153 n76 n111 n119 n157 n42 n159 n151 n63 n79 n117 =>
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
  let n152 : ¬ e152 x := fun p152 => c1220 h p123 p152
  let n156 : ¬ e156 x := fun p156 => c1222 h p123 p156
  let n160 : ¬ e160 x := fun p160 => c1224 h p123 p160
  let n276 : ¬ e276 x := fun p276 => c1241 h p123 p276
  let n278 : ¬ e278 x := fun p278 => c1242 h p123 p278
  let n280 : ¬ e280 x := fun p280 => c1243 h p123 p280
  let n41 : ¬ e41 x := fun p41 => c4045 h p64 n75 n157 n280 n278 n276 n160 n159 n156 n155 n152 n151 n119 n115 n111 n79 p41 n76 n117 n153 n46 n63
  let p154 : e154 x := Classical.byContradiction fun n154 => c4163 h n75 n154 n160 n159 n156 n155 n152 n150 n80 n78 n72 n69 n66 n56 n55 n54 n52 n44 n40 n39 n79 n151 n157 n41 n43 n76 n153 n63 n42
  c3829 h p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153

theorem c5045 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e115 x) → e64 x → (¬ e43 x) → (¬ e39 x) → (¬ e155 x) → (¬ e173 x) → (¬ e153 x) → (¬ e240 x) → (¬ e76 x) → (¬ e111 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n75 n115 p64 n43 n39 n155 n173 n153 n240 n76 n111 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n303 : ¬ e303 x := fun p303 => c5000 h p303 n173 n153 n307 p64 n76 n175 n157 n42 n159 n151 n63 n135 n308 n117
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n302 : ¬ e302 x := fun p302 => c5031 h p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n121 : ¬ e121 x := fun p121 => c5043 h p121 n75 n115 p64 n39 n153 n76 n111 n109 n119 n157 n42 n159 n151 n63 n79 n117
  let n123 : ¬ e123 x := fun p123 => c5044 h p123 n75 n115 p64 n43 n39 n155 n153 n76 n111 n119 n157 n42 n159 n151 n63 n79 n117
  let n191 : ¬ e191 x := fun p191 => c4154 h p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c5042 h n316 n304 n75 n115 n303 p64 n155 n173 n153 n76 n111 n175 n119 n157 n42 n159 n151 n63 n137 n135 n308 n117
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n41 : ¬ e41 x := fun p41 => c4381 h n121 n123 n111 p304 n155 n173 p64 n43 n175 n119 n137 n75 p41 n151 n135 n79 n157 n308 n76 n117 n153 n46 n63 n42
  let n239 : ¬ e239 x := fun p239 => c4253 h p239 p304 n123 n173 n121 n39 n307 n43 n78 n175 n309 n137 n75 n41 n135 n79 n308 n76 n42
  let p95 : e95 x := Classical.byContradiction fun n95 => c4134 h p304 n95 n307 n239 n240 n173 n111 n175 n115 n75 n155 n159 n123 n309 n137 p64 n79 n119 n151 n157 n135 n41 n43 n121 n308 n76 n117 n153 n63 n42
  let n179 : ¬ e179 x := fun p179 => c2627 h p95 p179 p304
  c3675 h p95 n161 n179 n191 n163 n302 n151

theorem c5046 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e316 x) → (¬ e123 x) → (¬ e304 x) → e75 x → (¬ e303 x) → e64 x → (¬ e43 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e302 x) → (¬ e175 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n316 n123 n304 p75 n303 p64 n43 n173 n153 n315 n76 n111 n127 n307 n302 n175 n157 n151 n137 n135 n309 n308 n117 =>
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n280 : ¬ e280 x := fun p280 => c4128 h p280 n304 n316 n127 n307 n173 n175 p64 n151 n135 n303 n308
  let p191 : e191 x := Classical.byContradiction fun n191 => c4343 h n304 n127 n191 n111 n316 n307 n155 n173 n303 n175 p64 n309 n119 n137 p75 n151 n135 n79 n157 n308 n76 n117 n153
  let n125 : ¬ e125 x := fun p125 => c4342 h p125 n280 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let n165 : ¬ e165 x := fun p165 => c1797 h p165 p191
  let n167 : ¬ e167 x := fun p167 => c1813 h p167 p191
  let n177 : ¬ e177 x := fun p177 => c1899 h p177 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n287 : ¬ e287 x := fun p287 => c2044 h p191 p287
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n311 : ¬ e311 x := fun p311 => c2560 h p75 p191 p311
  let p121 : e121 x := Classical.byContradiction fun n121 => c3805 h p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308
  let p113 : e113 x := Classical.byContradiction fun n113 => c4211 h n304 n165 n167 n279 n277 n113 n316 n276 n175 n173 n125 n127 n155 n159 p64 n111 n115 n119 n151 n135 n157 n315 n307 n303 n308 n117 n153
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  let n101 : ¬ e101 x := fun p101 => c924 h p101 p121
  let n103 : ¬ e103 x := fun p103 => c969 h p103 p121
  let n141 : ¬ e141 x := fun p141 => c1195 h p121 p141
  let n143 : ¬ e143 x := fun p143 => c1196 h p121 p143
  let n208 : ¬ e208 x := fun p208 => c1202 h p121 p208
  let n228 : ¬ e228 x := fun p228 => c1203 h p121 p228
  let n268 : ¬ e268 x := fun p268 => c1207 h p121 p268
  let n272 : ¬ e272 x := fun p272 => c1208 h p121 p272
  let n212 : ¬ e212 x := fun p212 => c1097 h p113 p212
  let n220 : ¬ e220 x := fun p220 => c1099 h p113 p220
  let p232 : e232 x := Classical.byContradiction fun n232 => c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let n145 : ¬ e145 x := fun p145 => c1603 h p145 p232
  let n183 : ¬ e183 x := fun p183 => c1976 h p183 p232
  let p181 : e181 x := Classical.byContradiction fun n181 => c4355 h n181 n287 n183 n199 n311 n95 p121 n307 n173 n175 n159 n119 p75 n135 n157 n308 n117
  let n147 : ¬ e147 x := fun p147 => c1623 h p147 p181
  let n313 : ¬ e313 x := fun p313 => c1953 h p181 p313
  let n314 : ¬ e314 x := fun p314 => c1954 h p181 p314
  c3742 h p181 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157

theorem c5047 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e304 x) → e75 x → (¬ e303 x) → e64 x → (¬ e43 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e302 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n123 n304 p75 n303 p64 n43 n173 n153 n315 n76 n111 n127 n307 n302 n175 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n219 : ¬ e219 x := fun p219 => c688 h p75 p219
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p316 : e316 x := Classical.byContradiction fun n316 => c5046 h n316 n123 n304 p75 n303 p64 n43 n173 n153 n315 n76 n111 n127 n307 n302 n175 n157 n151 n137 n135 n309 n308 n117
  let n177 : ¬ e177 x := fun p177 => c1912 h p177 p316
  let n179 : ¬ e179 x := fun p179 => c1931 h p179 p316
  let n310 : ¬ e310 x := fun p310 => c2249 h p310 p316
  let n95 : ¬ e95 x := fun p95 => c3674 h p316 p95 n302 n179
  let p121 : e121 x := Classical.byContradiction fun n121 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n101 : ¬ e101 x := fun p101 => c924 h p101 p121
  let n103 : ¬ e103 x := fun p103 => c969 h p103 p121
  let n141 : ¬ e141 x := fun p141 => c1195 h p121 p141
  let n143 : ¬ e143 x := fun p143 => c1196 h p121 p143
  let n208 : ¬ e208 x := fun p208 => c1202 h p121 p208
  let n228 : ¬ e228 x := fun p228 => c1203 h p121 p228
  let n268 : ¬ e268 x := fun p268 => c1207 h p121 p268
  let n272 : ¬ e272 x := fun p272 => c1208 h p121 p272
  let n276 : ¬ e276 x := fun p276 => c1209 h p121 p276
  let n278 : ¬ e278 x := fun p278 => c1210 h p121 p278
  let n280 : ¬ e280 x := fun p280 => c1211 h p121 p280
  let n311 : ¬ e311 x := fun p311 => c3826 h p311 p75 p64 n52 n157 n280 n276 n272 n268 n208 n159 n155 n143 n141 n119 n111 n103 n101 n95 n93 n79 n115 n151 n135 n43 n40 n76 n117 n153
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n212 : ¬ e212 x := fun p212 => c1097 h p113 p212
  let n220 : ¬ e220 x := fun p220 => c1099 h p113 p220
  let n199 : ¬ e199 x := fun p199 => c2650 h p113 p199 p316
  let n267 : ¬ e267 x := fun p267 => c4354 h p267 n220 n212 n208 n103 n101 n93 n95 n55 n52 n43 n40 n119 n219 n79 n76 n117
  let p232 : e232 x := Classical.byContradiction fun n232 => c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117
  let p271 : e271 x := Classical.byContradiction fun n271 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  let n145 : ¬ e145 x := fun p145 => c1603 h p145 p232
  let n183 : ¬ e183 x := fun p183 => c1976 h p183 p232
  let n287 : ¬ e287 x := fun p287 => c2163 h p271 p287
  let p181 : e181 x := Classical.byContradiction fun n181 => c4355 h n181 n287 n183 n199 n311 n95 p121 n307 n173 n175 n159 n119 p75 n135 n157 n308 n117
  let n147 : ¬ e147 x := fun p147 => c1623 h p147 p181
  let n313 : ¬ e313 x := fun p313 => c1953 h p181 p313
  let n314 : ¬ e314 x := fun p314 => c1954 h p181 p314
  c3742 h p181 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157

theorem c5048 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e277 x) → e75 x → (¬ e115 x) → (¬ e275 x) → (¬ e61 x) → (¬ e58 x) → (¬ e55 x) → (¬ e52 x) → (¬ e49 x) → (¬ e46 x) → (¬ e40 x) → (¬ e43 x) → (¬ e155 x) → (¬ e153 x) → (¬ e240 x) → (¬ e76 x) → (¬ e111 x) → (¬ e109 x) → (¬ e119 x) → (¬ e157 x) → (¬ e159 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun p123 n277 p75 n115 n275 n61 n58 n55 n52 n49 n46 n40 n43 n155 n153 n240 n76 n111 n109 n119 n157 n159 n151 n137 n135 n79 n117 =>
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n103 : ¬ e103 x := fun p103 => c970 h p103 p123
  let n143 : ¬ e143 x := fun p143 => c1217 h p123 p143
  let n147 : ¬ e147 x := fun p147 => c1218 h p123 p147
  let n212 : ¬ e212 x := fun p212 => c1227 h p123 p212
  let n220 : ¬ e220 x := fun p220 => c1229 h p123 p220
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let n230 : ¬ e230 x := fun p230 => c1232 h p123 p230
  let n232 : ¬ e232 x := fun p232 => c1233 h p123 p232
  let n268 : ¬ e268 x := fun p268 => c1238 h p123 p268
  let n272 : ¬ e272 x := fun p272 => c1240 h p123 p272
  let n276 : ¬ e276 x := fun p276 => c1241 h p123 p276
  let n278 : ¬ e278 x := fun p278 => c1242 h p123 p278
  let n280 : ¬ e280 x := fun p280 => c1243 h p123 p280
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n101 : ¬ e101 x := fun p101 => c922 h p101 p113
  let p141 : e141 x := Classical.byContradiction fun n141 => c4527 h p123 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n229 : ¬ e229 x := fun p229 => c1532 h p141 p229
  let n233 : ¬ e233 x := fun p233 => c1533 h p141 p233
  let n234 : ¬ e234 x := fun p234 => c1534 h p141 p234
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c5049 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e280 x) → (¬ e141 x) → (¬ e95 x) → (¬ e191 x) → (¬ e177 x) → e304 x → e75 x → (¬ e115 x) → e64 x → (¬ e43 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n280 n141 n95 n191 n177 p304 p75 n115 p64 n43 n173 n153 n315 n76 n111 n307 n175 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n61 : ¬ e61 x := fun p61 => c526 h p61 p64
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let n123 : ¬ e123 x := fun p123 => c5048 h p123 n277 p75 n115 n275 n61 n58 n55 n52 n49 n46 n40 n43 n155 n153 n240 n76 n111 n109 n119 n157 n159 n151 n137 n135 n79 n117
  let n208 : ¬ e208 x := fun p208 => c3604 h p304 n309 n307 p208 n123 n308
  let n276 : ¬ e276 x := fun p276 => c3575 h p304 n307 n308 p276 n135
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  let n316 : ¬ e316 x := fun p316 => c2230 h p304 p316
  let n312 : ¬ e312 x := fun p312 => c2228 h p304 p312
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let p121 : e121 x := Classical.byContradiction fun n121 => c4857 h p304 n111 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n101 : ¬ e101 x := fun p101 => c924 h p101 p121
  let n103 : ¬ e103 x := fun p103 => c969 h p103 p121
  let n143 : ¬ e143 x := fun p143 => c1196 h p121 p143
  let n268 : ¬ e268 x := fun p268 => c1207 h p121 p268
  let n272 : ¬ e272 x := fun p272 => c1208 h p121 p272
  let n278 : ¬ e278 x := fun p278 => c1210 h p121 p278
  let n199 : ¬ e199 x := fun p199 => c2661 h p121 p199 p304
  c3852 h p75 n199 n318 n312 p64 n316 n280 n278 n276 n272 n268 n208 n191 n159 n155 n143 n141 n119 n111 n103 n101 n95 n93 n79 n157 n189 n115 n151 n307 n175 n173 n315 n135 n43 n40 n308 n76 n117 n153

theorem c5050 {x : ℕ → ℤ} (h : OddEvenBad x) : e280 x → e304 x → (¬ e123 x) → (¬ e173 x) → (¬ e307 x) → (¬ e175 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun p280 p304 n123 n173 n307 n175 n137 n135 n309 n308 =>
  let n121 : ¬ e121 x := fun p121 => c1211 h p121 p280
  c4153 h p280 p304 n173 n175 n307 n123 n309 n137 n135 n121 n308

theorem c5051 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e177 x) → e304 x → e75 x → (¬ e115 x) → e64 x → (¬ e43 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n177 p304 p75 n115 p64 n43 n173 n153 n315 n76 n111 n307 n175 n109 n157 n151 n137 n135 n309 n308 n117 =>
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n61 : ¬ e61 x := fun p61 => c526 h p61 p64
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let n123 : ¬ e123 x := fun p123 => c5048 h p123 n277 p75 n115 n275 n61 n58 n55 n52 n49 n46 n40 n43 n155 n153 n240 n76 n111 n109 n119 n157 n159 n151 n137 n135 n79 n117
  let n280 : ¬ e280 x := fun p280 => c5050 h p280 p304 n123 n173 n307 n175 n137 n135 n309 n308
  let n208 : ¬ e208 x := fun p208 => c3604 h p304 n309 n307 p208 n123 n308
  let n276 : ¬ e276 x := fun p276 => c3575 h p304 n307 n308 p276 n135
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n189 : ¬ e189 x := fun p189 => c561 h p64 p189
  let p121 : e121 x := Classical.byContradiction fun n121 => c4857 h p304 n111 n280 n173 n115 n175 n153 n277 n307 n121 n177 n123 n319 n279 n197 n157 n151 n315 n275 n189 n109 n137 n135 n309 n117 n308
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  let n101 : ¬ e101 x := fun p101 => c924 h p101 p121
  let n103 : ¬ e103 x := fun p103 => c969 h p103 p121
  let n141 : ¬ e141 x := fun p141 => c1195 h p121 p141
  let n143 : ¬ e143 x := fun p143 => c1196 h p121 p143
  let n268 : ¬ e268 x := fun p268 => c1207 h p121 p268
  let n272 : ¬ e272 x := fun p272 => c1208 h p121 p272
  let n278 : ¬ e278 x := fun p278 => c1210 h p121 p278
  let n199 : ¬ e199 x := fun p199 => c2661 h p121 p199 p304
  let p191 : e191 x := Classical.byContradiction fun n191 => c5049 h n280 n141 n95 n191 n177 p304 p75 n115 p64 n43 n173 n153 n315 n76 n111 n307 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n311 : ¬ e311 x := fun p311 => c3826 h p311 p75 p64 n52 n157 n280 n276 n272 n268 n208 n159 n155 n143 n141 n119 n111 n103 n101 n95 n93 n79 n115 n151 n135 n43 n40 n76 n117 n153
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n287 : ¬ e287 x := fun p287 => c2044 h p191 p287
  let n181 : ¬ e181 x := fun p181 => c2645 h p113 p181 p304
  let n183 : ¬ e183 x := fun p183 => c2646 h p113 p183 p304
  c4355 h n181 n287 n183 n199 n311 n95 p121 n307 n173 n175 n159 n119 p75 n135 n157 n308 n117

theorem c5052 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e39 x) → (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n302 : ¬ e302 x := fun p302 => c5031 h p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p64 : e64 x := Classical.byContradiction fun n64 => c5041 h n64 n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n49 : ¬ e49 x := fun p49 => c387 h p49 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n61 : ¬ e61 x := fun p61 => c526 h p61 p64
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n303 : ¬ e303 x := fun p303 => c5000 h p303 n173 n153 n307 p64 n76 n175 n157 n42 n159 n151 n63 n135 n308 n117
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p75 : e75 x := Classical.byContradiction fun n75 => c5045 h n75 n115 p64 n43 n39 n155 n173 n153 n240 n76 n111 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let n123 : ¬ e123 x := fun p123 => c5048 h p123 n277 p75 n115 n275 n61 n58 n55 n52 n49 n46 n40 n43 n155 n153 n240 n76 n111 n109 n119 n157 n159 n151 n137 n135 n79 n117
  let p304 : e304 x := Classical.byContradiction fun n304 => c5047 h n123 n304 p75 n303 p64 n43 n173 n153 n315 n76 n111 n127 n307 n302 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n276 : ¬ e276 x := fun p276 => c3575 h p304 n307 n308 p276 n135
  let n208 : ¬ e208 x := fun p208 => c3604 h p304 n309 n307 p208 n123 n308
  let n280 : ¬ e280 x := fun p280 => c5050 h p280 p304 n123 n173 n307 n175 n137 n135 n309 n308
  let p177 : e177 x := Classical.byContradiction fun n177 => c5051 h n177 p304 p75 n115 p64 n43 n173 n153 n315 n76 n111 n307 n175 n109 n157 n151 n137 n135 n309 n308 n117
  let n95 : ¬ e95 x := fun p95 => c866 h p95 p177
  let n101 : ¬ e101 x := fun p101 => c935 h p101 p177
  let n103 : ¬ e103 x := fun p103 => c984 h p103 p177
  let n141 : ¬ e141 x := fun p141 => c1524 h p141 p177
  let n143 : ¬ e143 x := fun p143 => c1573 h p143 p177
  let n228 : ¬ e228 x := fun p228 => c1901 h p177 p228
  let n232 : ¬ e232 x := fun p232 => c1902 h p177 p232
  let n268 : ¬ e268 x := fun p268 => c1906 h p177 p268
  let n272 : ¬ e272 x := fun p272 => c1907 h p177 p272
  let n278 : ¬ e278 x := fun p278 => c1909 h p177 p278
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n212 : ¬ e212 x := fun p212 => c1097 h p113 p212
  let n220 : ¬ e220 x := fun p220 => c1099 h p113 p220
  c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c5053 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → (¬ e173 x) → (¬ e315 x) → (¬ e127 x) → (¬ e307 x) → (¬ e302 x) → (¬ e175 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308 =>
  let n121 : ¬ e121 x := fun p121 => c308 h p43 p121
  let n123 : ¬ e123 x := fun p123 => c309 h p43 p123
  let n125 : ¬ e125 x := fun p125 => c310 h p43 p125
  let n165 : ¬ e165 x := fun p165 => c317 h p43 p165
  let n167 : ¬ e167 x := fun p167 => c318 h p43 p167
  let n189 : ¬ e189 x := fun p189 => c322 h p43 p189
  let n303 : ¬ e303 x := fun p303 => c326 h p43 p303
  let n304 : ¬ e304 x := fun p304 => c3802 h p304 p43 n123 n121 n308
  let n191 : ¬ e191 x := fun p191 => c4154 h p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5054 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e173 x) → (¬ e117 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → False :=
  fun n43 n173 n117 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 =>
  let p39 : e39 x := Classical.byContradiction fun n39 => c5052 h n43 n39 n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n28 : ¬ e28 x := fun p28 => c118 h p28 p39
  let n40 : ¬ e40 x := fun p40 => c173 h p39 p40
  let n64 : ¬ e64 x := fun p64 => c179 h p39 p64
  let n85 : ¬ e85 x := fun p85 => c182 h p39 p85
  let n93 : ¬ e93 x := fun p93 => c185 h p39 p93
  let n203 : ¬ e203 x := fun p203 => c200 h p39 p203
  let n207 : ¬ e207 x := fun p207 => c201 h p39 p207
  let n215 : ¬ e215 x := fun p215 => c202 h p39 p215
  let p123 : e123 x := Classical.byContradiction fun n123 => c4765 h n153 n123 n76 n175 p39 n157 n64 n151 n63 n137 n135 n309 n117 n308
  c4702 h p123 n43 n215 n207 n203 n93 n85 n64 n40 n28 n109

theorem c5055 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n302 : ¬ e302 x := fun p302 => c5031 h p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n43 : ¬ e43 x := fun p43 => c5053 h p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308
  c5054 h n43 n173 n117 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308

theorem c5056 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → e173 x → (¬ e153 x) → (¬ e240 x) → (¬ e76 x) → (¬ e111 x) → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e137 x) → (¬ e135 x) → (¬ e79 x) → (¬ e117 x) → False :=
  fun n64 p173 n153 n240 n76 n111 n119 n157 n42 n159 n151 n137 n135 n79 n117 =>
  let n43 : ¬ e43 x := fun p43 => c319 h p43 p173
  let p75 : e75 x := Classical.byContradiction fun n75 => c4984 h n75 p173 n111 n240 n43 n64 n119 n76 n157 n42 n159 n151 n137 n135 n79 n117
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  c4595 h p173 n239 n240 n159 n151 n153 n235 n64 n79 n76 n157 n117

theorem c5057 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p173 : e173 x := Classical.byContradiction fun n173 => c5055 h n173 n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c197 h p39 p173
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n43 : ¬ e43 x := fun p43 => c319 h p43 p173
  let n44 : ¬ e44 x := fun p44 => c350 h p44 p173
  let n55 : ¬ e55 x := fun p55 => c474 h p55 p173
  let n66 : ¬ e66 x := fun p66 => c577 h p66 p173
  let n115 : ¬ e115 x := fun p115 => c1125 h p115 p173
  let n152 : ¬ e152 x := fun p152 => c1689 h p152 p173
  let n155 : ¬ e155 x := fun p155 => c1728 h p155 p173
  let n156 : ¬ e156 x := fun p156 => c1744 h p156 p173
  let n160 : ¬ e160 x := fun p160 => c1776 h p160 p173
  let n276 : ¬ e276 x := fun p276 => c1861 h p173 p276
  let n278 : ¬ e278 x := fun p278 => c1862 h p173 p278
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let p64 : e64 x := Classical.byContradiction fun n64 => c5056 h n64 p173 n153 n240 n76 n111 n119 n157 n42 n159 n151 n137 n135 n79 n117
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

theorem c5058 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e39 x) → (¬ e64 x) → (¬ e43 x) → (¬ e173 x) → e153 x → (¬ e240 x) → (¬ e76 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n75 n39 n64 n43 n173 p153 n240 n76 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n77 : ¬ e77 x := fun p77 => c4993 h p153 p77 n64 n76 n43 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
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
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p46 : e46 x := Classical.byContradiction fun n46 => c4517 h n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let n177 : ¬ e177 x := fun p177 => c4971 h p177 n78 n75 n54 n173 n240 n43 n64 n119 n76 n157 n42 n159 n151 n63 n137 n135 n308 n117
  let n40 : ¬ e40 x := fun p40 => c212 h p40 p46
  let p123 : e123 x := Classical.byContradiction fun n123 => c4823 h n40 n177 p153 n175 n123 n75 n76 n157 n119 n240 n43 n151 n189 n109 n64 n54 n39 n42 n137 n135 n309 n117 n308
  let n53 : ¬ e53 x := fun p53 => c4973 h p53 n177 n78 n75 n55 n52 n54 n173 n43 n64 n76 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n44 : ¬ e44 x := fun p44 => c341 h p44 p123
  let n136 : ¬ e136 x := fun p136 => c1215 h p123 p136
  let n228 : ¬ e228 x := fun p228 => c1231 h p123 p228
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75

theorem c5059 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → (¬ e64 x) → (¬ e43 x) → e153 x → (¬ e76 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p75 n64 n43 p153 n76 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p177 : e177 x := Classical.byContradiction fun n177 => c4976 h n177 p75 n55 n52 n43 n64 n119 n76 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p46 : e46 x := Classical.byContradiction fun n46 => c4524 h n64 n43 p153 p75 n137 n151 n135 n46 n308 n76 n157 n117
  c376 h p46 p177

theorem c5060 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e43 x) → (¬ e173 x) → e153 x → (¬ e240 x) → (¬ e76 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n64 n43 n173 p153 n240 n76 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n75 : ¬ e75 x := fun p75 => c5059 h p75 n64 n43 p153 n76 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let p46 : e46 x := Classical.byContradiction fun n46 => c4517 h n173 n43 p153 n75 n137 n151 n135 n46 n308 n76 n157 n117 n63 n42
  let p39 : e39 x := Classical.byContradiction fun n39 => c5058 h n75 n39 n64 n43 n173 p153 n240 n76 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  c175 h p39 p46

theorem c5061 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e173 x) → e153 x → (¬ e315 x) → (¬ e76 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n173 p153 n315 n76 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n280 : ¬ e280 x := fun p280 => c1715 h p153 p280
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n220 : ¬ e220 x := fun p220 => c1704 h p153 p220
  let n212 : ¬ e212 x := fun p212 => c1703 h p153 p212
  let n189 : ¬ e189 x := fun p189 => c1698 h p153 p189
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let n302 : ¬ e302 x := fun p302 => c5031 h p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n43 : ¬ e43 x := fun p43 => c5053 h p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308
  let n303 : ¬ e303 x := fun p303 => c4981 h p153 p303 n173 n307 n175 n157 n159 n135 n308
  let p64 : e64 x := Classical.byContradiction fun n64 => c5060 h n64 n43 n173 p153 n240 n76 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n40 : ¬ e40 x := fun p40 => c216 h p40 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let p75 : e75 x := Classical.byContradiction fun n75 => c4792 h p153 n75 n76 n157 n240 n78 n55 n54 n52 n46 n40 n39 n43 n159 n151 n63 n42 n137 n135 n117 n308
  let n228 : ¬ e228 x := fun p228 => c2556 h p75 p153 p228
  let n268 : ¬ e268 x := fun p268 => c2557 h p75 p153 p268
  let n123 : ¬ e123 x := fun p123 => c4527 h p123 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117
  let n121 : ¬ e121 x := fun p121 => c4522 h p121 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117
  let n167 : ¬ e167 x := fun p167 => c4525 h p167 n40 n43 n268 n228 n119 n159 n280 n272 n240 n232 n220 n212 n143 n141 n103 n101 n55 n52 p75 n135 n79 n76 n157 n117
  let n191 : ¬ e191 x := fun p191 => c4470 h p191 n123 n173 n309 n175 n307 n137 p153 n121 n135 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c4482 h n127 n167 n117 n191 n316 n304 n307 n173 n268 n228 p75 n175 n159 n315 n280 n272 n240 n232 n220 n212 n189 n143 n141 n103 n101 n55 n52 n119 n43 n303 n151 n135 n308 n76 n157
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n208 : ¬ e208 x := fun p208 => c3604 h p304 n309 n307 p208 n123 n308
  let n95 : ¬ e95 x := fun p95 => c3698 h p95 n161 n302 n163 n127 n151 n191 n135 p153
  c4348 h n141 n212 n101 n280 n272 n268 n240 n232 n228 n220 n208 n143 n103 n95 n55 n52 n43 n40 n159 n119 p75 n135 n79 n157 n76 n117

theorem c5062 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e315 x) → (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p153 : e153 x := Classical.byContradiction fun n153 => c5057 h n153 n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let p173 : e173 x := Classical.byContradiction fun n173 => c5061 h n173 p153 n315 n76 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c197 h p39 p173
  let n40 : ¬ e40 x := fun p40 => c234 h p40 p173
  let n43 : ¬ e43 x := fun p43 => c319 h p43 p173
  let p64 : e64 x := Classical.byContradiction fun n64 => c4603 h p173 p153 n64 n79 n76
  let n75 : ¬ e75 x := fun p75 => c4488 h p173 p75 n159 n55 n52 n119 n43 n135 n79 n76 n157 n117
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  c4792 h p153 n75 n76 n157 n240 n78 n55 n54 n52 n46 n40 n39 n43 n159 n151 n63 n42 n137 n135 n117 n308

theorem c5063 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p315 : e315 x := Classical.byContradiction fun n315 => c5062 h n315 n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c210 h p39 p315
  let n43 : ¬ e43 x := fun p43 => c329 h p43 p315
  c4069 h p315 n39 n159 n43 n79 n157 n135 n76 n42

theorem c5064 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e123 x) → (¬ e304 x) → (¬ e39 x) → (¬ e173 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n141 n123 n304 n39 n173 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let p76 : e76 x := Classical.byContradiction fun n76 => c5063 h n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n315 : ¬ e315 x := fun p315 => c5018 h p315 n119 p76 n157 n42 n159 n135 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n189 : ¬ e189 x := fun p189 => c5014 h p189 n39 n115 n119 n111 p76 n109 n157 n42 n159 n63 n135 n117
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n165 : ¬ e165 x := fun p165 => c4630 h p165 n155 n119 n159 n151 n39 n153 n135 p76 n157 n117 n63 n42
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n302 : ¬ e302 x := fun p302 => c5031 h p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n191 : ¬ e191 x := fun p191 => c4154 h p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n120 : ¬ e120 x := fun p120 => c4846 h p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n101 : ¬ e101 x := fun p101 => c4864 h n191 n304 n127 p101 n316 n155 n173 n175 n153 n307 n177 n319 n197 n157 n151 n315 n189 n137 n135 n309 n308
  let n125 : ¬ e125 x := fun p125 => c5008 h p125 n280 n39 n101 n120 n155 n115 n153 n119 n111 p76 n109 n157 n42 n159 n151 n63 n117
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n66 : ¬ e66 x := fun p66 => c576 h p66 p167
  let n152 : ¬ e152 x := fun p152 => c1688 h p152 p167
  let n156 : ¬ e156 x := fun p156 => c1743 h p156 p167
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  let n113 : ¬ e113 x := fun p113 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let n276 : ¬ e276 x := fun p276 => c1827 h p167 p276
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n143 : ¬ e143 x := fun p143 => c1570 h p143 p167
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let p93 : e93 x := Classical.byContradiction fun n93 => c4626 h n141 n93 n276 n165 n125 n111 n315 n191 n115 n303 n127 n155 n304 n189 n316 n307 n173 n175 n119 n151 n137 n39 n177 n309 n153 n135 n109 p76 n157 n117 n63 n42 n308
  let n275 : ¬ e275 x := fun p275 => c818 h p93 p275
  let n277 : ¬ e277 x := fun p277 => c2562 h p76 p93 p277
  let n311 : ¬ e311 x := fun p311 => c2564 h p76 p93 p311
  let n317 : ¬ e317 x := fun p317 => c2565 h p76 p93 p317
  let p278 : e278 x := Classical.byContradiction fun n278 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let p193 : e193 x := Classical.byContradiction fun n193 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let n181 : ¬ e181 x := fun p181 => c1947 h p181 p278
  let n183 : ¬ e183 x := fun p183 => c1981 h p183 p278
  let n312 : ¬ e312 x := fun p312 => c2060 h p193 p312
  c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199

theorem c5065 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e123 x) → (¬ e304 x) → (¬ e39 x) → (¬ e173 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n123 n304 n39 n173 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5063 h n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n315 : ¬ e315 x := fun p315 => c5018 h p315 n119 p76 n157 n42 n159 n135 n117
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n165 : ¬ e165 x := fun p165 => c4630 h p165 n155 n119 n159 n151 n39 n153 n135 p76 n157 n117 n63 n42
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n189 : ¬ e189 x := fun p189 => c5014 h p189 n39 n115 n119 n111 p76 n109 n157 n42 n159 n63 n135 n117
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n302 : ¬ e302 x := fun p302 => c5031 h p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n191 : ¬ e191 x := fun p191 => c4154 h p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n101 : ¬ e101 x := fun p101 => c4864 h n191 n304 n127 p101 n316 n155 n173 n175 n153 n307 n177 n319 n197 n157 n151 n315 n189 n137 n135 n309 n308
  let n120 : ¬ e120 x := fun p120 => c4846 h p120 n304 n127 n316 n303 n173 n175 n307 n151 n315 n189 n135 n308
  let n125 : ¬ e125 x := fun p125 => c5008 h p125 n280 n39 n101 n120 n155 n115 n153 n119 n111 p76 n109 n157 n42 n159 n151 n63 n117
  let p167 : e167 x := Classical.byContradiction fun n167 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let p141 : e141 x := Classical.byContradiction fun n141 => c5064 h n141 n123 n304 n39 n173 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n317 : ¬ e317 x := fun p317 => c1553 h p141 p317
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c5066 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e39 x) → (¬ e115 x) → (¬ e155 x) → (¬ e153 x) → (¬ e279 x) → (¬ e158 x) → (¬ e118 x) → (¬ e78 x) → (¬ e75 x) → (¬ e72 x) → (¬ e69 x) → (¬ e54 x) → (¬ e111 x) → (¬ e109 x) → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e117 x) → False :=
  fun p123 n39 n115 n155 n153 n279 n158 n118 n78 n75 n72 n69 n54 n111 n109 n119 n157 n42 n159 n151 n63 n137 n117 =>
  let n66 : ¬ e66 x := fun p66 => c567 h p66 p123
  let n91 : ¬ e91 x := fun p91 => c784 h p91 p123
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n96 : ¬ e96 x := fun p96 => c883 h p96 p123
  let n99 : ¬ e99 x := fun p99 => c912 h p99 p123
  let n103 : ¬ e103 x := fun p103 => c970 h p103 p123
  let n104 : ¬ e104 x := fun p104 => c995 h p104 p123
  let n120 : ¬ e120 x := fun p120 => c1169 h p120 p123
  let n131 : ¬ e131 x := fun p131 => c1213 h p123 p131
  let n152 : ¬ e152 x := fun p152 => c1220 h p123 p152
  let n156 : ¬ e156 x := fun p156 => c1222 h p123 p156
  let n160 : ¬ e160 x := fun p160 => c1224 h p123 p160
  let n266 : ¬ e266 x := fun p266 => c1237 h p123 p266
  let n270 : ¬ e270 x := fun p270 => c1239 h p123 p270
  let n276 : ¬ e276 x := fun p276 => c1241 h p123 p276
  let n278 : ¬ e278 x := fun p278 => c1242 h p123 p278
  let n280 : ¬ e280 x := fun p280 => c1243 h p123 p280
  let n113 : ¬ e113 x := fun p113 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n94 : ¬ e94 x := fun p94 => c4651 h p94 n160 n156 n152 n111 n66 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n158 n78 n75 n72 n69 n157 n117 n63
  let n102 : ¬ e102 x := fun p102 => c4650 h p102 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117
  let n101 : ¬ e101 x := fun p101 => c4659 h p101 n113 n280 n278 n276 n155 n115 n111 n119 n159 n151 n153 n109 n279 n157 n117
  let p93 : e93 x := Classical.byContradiction fun n93 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n89 : ¬ e89 x := fun p89 => c780 h p89 p93
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n129 : ¬ e129 x := fun p129 => c801 h p93 p129
  let n265 : ¬ e265 x := fun p265 => c816 h p93 p265
  let n269 : ¬ e269 x := fun p269 => c817 h p93 p269
  let n275 : ¬ e275 x := fun p275 => c818 h p93 p275
  c3633 h n265 n270 n269 n111 n99 n266 n276 n137 n131 n97 n89 n129 n109 n91 n151 n275

theorem c5067 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e173 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n39 n173 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5063 h n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n315 : ¬ e315 x := fun p315 => c5018 h p315 n119 p76 n157 n42 n159 n135 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let n155 : ¬ e155 x := fun p155 => c5040 h p155 n173 n315 n175 n151 n137 n135 n309 n308
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n302 : ¬ e302 x := fun p302 => c5031 h p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n121 : ¬ e121 x := fun p121 => c4642 h p121 n119 n159 n39 n135 p76 n157 n117 n42
  let n189 : ¬ e189 x := fun p189 => c5014 h p189 n39 n115 n119 n111 p76 n109 n157 n42 n159 n63 n135 n117
  let n123 : ¬ e123 x := fun p123 => c5066 h p123 n39 n115 n155 n153 n279 n158 n118 n78 n75 n72 n69 n54 n111 n109 n119 n157 n42 n159 n151 n63 n137 n117
  let n280 : ¬ e280 x := fun p280 => c4868 h p280 n303 n173 n175 n307 n121 n123 n151 n315 n189 n137 n135 n309 n308
  let n191 : ¬ e191 x := fun p191 => c4154 h p191 n302 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let p304 : e304 x := Classical.byContradiction fun n304 => c5065 h n123 n304 n39 n173 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  let n276 : ¬ e276 x := fun p276 => c3575 h p304 n307 n308 p276 n135
  let n93 : ¬ e93 x := fun p93 => c4462 h p93 n123 p304 n173 n309 n175 n307 n137 n121 n135 n308
  let n278 : ¬ e278 x := fun p278 => c4155 h p278 p304 n173 n175 n307 n123 n309 n137 n135 n121 n308
  let p179 : e179 x := Classical.byContradiction fun n179 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n66 : ¬ e66 x := fun p66 => c579 h p66 p179
  let n120 : ¬ e120 x := fun p120 => c1184 h p120 p179
  let n152 : ¬ e152 x := fun p152 => c1691 h p152 p179
  let n156 : ¬ e156 x := fun p156 => c1746 h p156 p179
  let n160 : ¬ e160 x := fun p160 => c1779 h p160 p179
  let n195 : ¬ e195 x := fun p195 => c1917 h p179 p195
  let n199 : ¬ e199 x := fun p199 => c1919 h p179 p199
  let n95 : ¬ e95 x := fun p95 => c2627 h p95 p179 p304
  let n113 : ¬ e113 x := fun p113 => c4649 h p113 n160 n156 n152 n66 n155 n159 n151 n153 n158 n78 n75 n72 n69 n157 n63
  let n94 : ¬ e94 x := fun p94 => c4651 h p94 n160 n156 n152 n111 n66 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n158 n78 n75 n72 n69 n157 n117 n63
  let n143 : ¬ e143 x := fun p143 => c4652 h p143 n199 n195 n191 n318 n155 n189 n316 n315 n159 n151 n153 n319 n197 n157
  let n101 : ¬ e101 x := fun p101 => c4659 h p101 n113 n280 n278 n276 n155 n115 n111 n119 n159 n151 n153 n109 n279 n157 n117
  let n102 : ¬ e102 x := fun p102 => c4650 h p102 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117
  let n103 : ¬ e103 x := fun p103 => c4653 h p103 n113 n111 n278 n280 n276 n155 n115 n119 n159 n151 n153 n109 n279 n157 n117
  let n104 : ¬ e104 x := fun p104 => c4654 h p104 n143 n160 n159 n39 n135 n158 n78 n75 n54 n157 n42
  c4427 h p304 n173 n123 n121 n95 n93 n175 n119 n137 n118 n102 n309 n307 n94 n135 n120 n104 n103 n101 n78 n75 n54 n308 n117 n42

theorem c5068 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e43 x) → (¬ e177 x) → e76 x → (¬ e175 x) → (¬ e109 x) → (¬ e119 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun p39 n43 n177 p76 n175 n109 n119 n157 n151 n63 n135 n309 n308 n117 =>
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n72 : ¬ e72 x := fun p72 => c642 h p72 p76
  let n69 : ¬ e69 x := fun p69 => c610 h p69 p76
  let n28 : ¬ e28 x := fun p28 => c118 h p28 p39
  let n40 : ¬ e40 x := fun p40 => c173 h p39 p40
  let n64 : ¬ e64 x := fun p64 => c179 h p39 p64
  let n85 : ¬ e85 x := fun p85 => c182 h p39 p85
  let n93 : ¬ e93 x := fun p93 => c185 h p39 p93
  let n203 : ¬ e203 x := fun p203 => c200 h p39 p203
  let n207 : ¬ e207 x := fun p207 => c201 h p39 p207
  let n215 : ¬ e215 x := fun p215 => c202 h p39 p215
  let n114 : ¬ e114 x := fun p114 => c2444 h p39 p76 p114
  let n123 : ¬ e123 x := fun p123 => c4702 h p123 n43 n215 n207 n203 n93 n85 n64 n40 n28 n109
  c4614 h n175 n119 n151 n114 p39 n177 n309 n153 n135 n109 n123 n158 n118 n78 n75 n72 n69 n157 n117 n63 n308

theorem c5069 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n39 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5063 h n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n153 : ¬ e153 x := fun p153 => c5019 h p153 n119 p76 n135
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n173 : ¬ e173 x := fun p173 => c4658 h p173 n119 n159 n151 n39 n153 n109 p76 n157 n117 n63 n42
  c5067 h n39 n173 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117

theorem c5070 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n302 : ¬ e302 x := fun p302 => c5031 h p302 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p76 : e76 x := Classical.byContradiction fun n76 => c5063 h n76 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n177 : ¬ e177 x := fun p177 => c4664 h p177 n135 p76 n157 n117 n42
  let n315 : ¬ e315 x := fun p315 => c5018 h p315 n119 p76 n157 n42 n159 n135 n117
  let p39 : e39 x := Classical.byContradiction fun n39 => c5069 h n39 n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n173 : ¬ e173 x := fun p173 => c197 h p39 p173
  let p43 : e43 x := Classical.byContradiction fun n43 => c5068 h p39 n43 n177 p76 n175 n109 n119 n157 n151 n63 n135 n309 n308 n117
  c5053 h p43 n173 n315 n127 n307 n302 n175 n151 n137 n135 n309 n308

theorem c5071 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e315 x) → (¬ e76 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n315 n76 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let p111 : e111 x := Classical.byContradiction fun n111 => c5070 h n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n177 : ¬ e177 x := fun p177 => c1065 h p111 p177
  let n173 : ¬ e173 x := fun p173 => c1063 h p111 p173
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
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
  let n129 : ¬ e129 x := fun p129 => c1050 h p111 p129
  let n131 : ¬ e131 x := fun p131 => c1051 h p111 p131
  let n261 : ¬ e261 x := fun p261 => c1068 h p111 p261
  let n265 : ¬ e265 x := fun p265 => c1070 h p111 p265
  let n269 : ¬ e269 x := fun p269 => c1072 h p111 p269
  let n267 : ¬ e267 x := fun p267 => c1071 h p111 p267
  let n263 : ¬ e263 x := fun p263 => c1069 h p111 p263
  let n282 : ¬ e282 x := fun p282 => c3590 h p282 n269 n267 n265 n263 n261 n137 n131 n129 n127 n125 n123 n121 n99 n97 n95 n93 n91 n89 n87 n85 n83 n81 n135
  let n189 : ¬ e189 x := fun p189 => c4939 h p189 p111 n179 n173 n177 n175 n282
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let n240 : ¬ e240 x := fun p240 => c4593 h p240 n315 n137 n151 n135 n309 n308
  let p303 : e303 x := Classical.byContradiction fun n303 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n153 : ¬ e153 x := fun p153 => c5061 h n173 p153 n315 n76 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n239 : ¬ e239 x := fun p239 => c4270 h p239 p303
  let n64 : ¬ e64 x := fun p64 => c5000 h p303 n173 n153 n307 p64 n76 n175 n157 n42 n159 n151 n63 n135 n308 n117
  let n235 : ¬ e235 x := fun p235 => c4972 h p235 n239 n240 n76 n157 n159 n137 n79
  c4594 h n173 n123 n175 n239 n315 n137 n151 n153 n135 n309 n235 n177 n109 n64 n308 n76 n157 n117

theorem c5072 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n76 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let n79 : ¬ e79 x := fun p79 => c4398 h p79 n308
  let p315 : e315 x := Classical.byContradiction fun n315 => c5071 h n315 n76 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n39 : ¬ e39 x := fun p39 => c210 h p39 p315
  let n43 : ¬ e43 x := fun p43 => c329 h p43 p315
  c4069 h p315 n39 n159 n43 n79 n157 n135 n76 n42

theorem c5073 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e127 x) → (¬ e307 x) → (¬ e175 x) → (¬ e109 x) → (¬ e157 x) → (¬ e151 x) → (¬ e63 x) → (¬ e137 x) → (¬ e135 x) → (¬ e309 x) → (¬ e308 x) → (¬ e117 x) → False :=
  fun n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117 =>
  let n119 : ¬ e119 x := fun p119 => c5021 h p119 n151 n137 n135 n309 n308
  let n42 : ¬ e42 x := fun p42 => c4936 h p42 n151 n137 n135 n309 n308
  let n159 : ¬ e159 x := fun p159 => c4338 h p159 n309 n137 n151 n135 n308
  let p111 : e111 x := Classical.byContradiction fun n111 => c5070 h n111 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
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
  let n129 : ¬ e129 x := fun p129 => c1050 h p111 p129
  let n131 : ¬ e131 x := fun p131 => c1051 h p111 p131
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n173 : ¬ e173 x := fun p173 => c1063 h p111 p173
  let n177 : ¬ e177 x := fun p177 => c1065 h p111 p177
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n261 : ¬ e261 x := fun p261 => c1068 h p111 p261
  let n263 : ¬ e263 x := fun p263 => c1069 h p111 p263
  let n265 : ¬ e265 x := fun p265 => c1070 h p111 p265
  let n267 : ¬ e267 x := fun p267 => c1071 h p111 p267
  let n269 : ¬ e269 x := fun p269 => c1072 h p111 p269
  let n316 : ¬ e316 x := fun p316 => c4135 h p316 n307 n173 n175 n123 n309 n137 n135 n121 n308
  let n304 : ¬ e304 x := fun p304 => c4285 h n179 p304 n308 n177 n123 n175 n173 n309 n307 n121 n135 n137
  let n282 : ¬ e282 x := fun p282 => c3590 h p282 n269 n267 n265 n263 n261 n137 n131 n129 n127 n125 n123 n121 n99 n97 n95 n93 n91 n89 n87 n85 n83 n81 n135
  let n189 : ¬ e189 x := fun p189 => c4939 h p189 p111 n179 n173 n177 n175 n282
  let p76 : e76 x := Classical.byContradiction fun n76 => c5072 h n76 n127 n307 n175 n109 n157 n151 n63 n137 n135 n309 n308 n117
  let n197 : ¬ e197 x := fun p197 => c699 h p76 p197
  let n319 : ¬ e319 x := fun p319 => c703 h p76 p319
  let n315 : ¬ e315 x := fun p315 => c5018 h p315 n119 p76 n157 n42 n159 n135 n117
  let n303 : ¬ e303 x := fun p303 => c4643 h p303 n307 n173 n175 n159 n135 n319 n197 n157 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c5074 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e75 x) → (¬ e76 x) → (¬ e39 x) → (¬ e93 x) → e127 x → (¬ e119 x) → (¬ e157 x) → (¬ e42 x) → (¬ e159 x) → (¬ e135 x) → (¬ e79 x) → False :=
  fun p239 n75 n76 n39 n93 p127 n119 n157 n42 n159 n135 n79 =>
  let n120 : ¬ e120 x := fun p120 => c1171 h p120 p127
  let n104 : ¬ e104 x := fun p104 => c997 h p104 p127
  let n103 : ¬ e103 x := fun p103 => c972 h p103 p127
  let n96 : ¬ e96 x := fun p96 => c885 h p96 p127
  let n95 : ¬ e95 x := fun p95 => c856 h p95 p127
  let n43 : ¬ e43 x := fun p43 => c311 h p43 p127
  let n101 : ¬ e101 x := fun p101 => c939 h p101 p239
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let p40 : e40 x := Classical.byContradiction fun n40 => c4582 h p127 p239 n43 n75 n159 n135 n40 n39 n79 n76 n157 n42
  let p94 : e94 x := Classical.byContradiction fun n94 => c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94
  c224 h p40 p94


end Erdos789.Ten
