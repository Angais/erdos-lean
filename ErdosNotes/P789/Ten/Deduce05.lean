import ErdosNotes.P789.Ten.Deduce04

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c3622 {x : ℕ → ℤ} (h : OddEvenBad x) : e76 x → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p76 n119 p109 n117 =>
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n107 : ¬ e107 x := fun p107 => c1028 h p107 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n48 : ¬ e48 x := fun p48 => c382 h p48 p109
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n57 : ¬ e57 x := fun p57 => c495 h p57 p76
  let n60 : ¬ e60 x := fun p60 => c520 h p60 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let p94 : e94 x := Classical.byContradiction fun n94 => c3108 h p109 n96 n119 p76 n104 n94
  let n106 : ¬ e106 x := fun p106 => c2573 h p76 p106 p109
  let n98 : ¬ e98 x := fun p98 => c824 h p94 p98
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3624 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e144 x) → (¬ e142 x) → (¬ e159 x) → (¬ e158 x) → (¬ e135 x) → (¬ e39 x) → (¬ e160 x) → (¬ e143 x) → (¬ e54 x) → (¬ e134 x) → (¬ e141 x) → (¬ e157 x) → (¬ e42 x) → (¬ e78 x) → (¬ e136 x) → (¬ e75 x) → False :=
  fun n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158

theorem c3625 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e146 x) → (¬ e138 x) → (¬ e147 x) → (¬ e158 x) → (¬ e140 x) → (¬ e60 x) → (¬ e137 x) → (¬ e48 x) → (¬ e57 x) → (¬ e145 x) → (¬ e148 x) → (¬ e75 x) → (¬ e157 x) → (¬ e45 x) → (¬ e78 x) → (¬ e159 x) → (¬ e160 x) → False :=
  fun n146 n138 n147 n158 n140 n60 n137 n48 n57 n145 n148 n75 n157 n45 n78 n159 n160 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  c26 h n45 n137 n138 n48 n139 n140 n57 n145 n146 n60 n147 n148 n75 n157 n158 n78 n159 n160

theorem c3626 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e31 x) → (¬ e28 x) → (¬ e236 x) → (¬ e64 x) → (¬ e228 x) → (¬ e227 x) → (¬ e127 x) → (¬ e40 x) → (¬ e43 x) → (¬ e125 x) → (¬ e135 x) → (¬ e235 x) → (¬ e224 x) → (¬ e151 x) → (¬ e223 x) → False :=
  fun n31 n28 n236 n64 n228 n227 n127 n40 n43 n125 n135 n235 n224 n151 n223 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3038 h n224 n223 n235 n228 n227 n31 n127 n133 n28 n43 n125 n135 n64 n40 n151 n236

theorem c3627 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e228 x) → (¬ e79 x) → (¬ e157 x) → (¬ e231 x) → (¬ e135 x) → (¬ e232 x) → (¬ e240 x) → (¬ e239 x) → (¬ e43 x) → (¬ e141 x) → (¬ e76 x) → (¬ e52 x) → (¬ e55 x) → (¬ e40 x) → (¬ e159 x) → (¬ e227 x) → False :=
  fun n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240

theorem c3628 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e34 x) → (¬ e226 x) → (¬ e235 x) → (¬ e64 x) → (¬ e225 x) → (¬ e229 x) → (¬ e129 x) → (¬ e137 x) → (¬ e131 x) → (¬ e46 x) → (¬ e230 x) → (¬ e37 x) → (¬ e49 x) → (¬ e151 x) → (¬ e236 x) → False :=
  fun n34 n226 n235 n64 n225 n229 n129 n137 n131 n46 n230 n37 n49 n151 n236 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  c3039 h n34 n226 n235 n230 n225 n229 n129 n137 n131 n46 n139 n37 n64 n49 n151 n236

theorem c3629 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e234 x) → (¬ e229 x) → (¬ e76 x) → (¬ e239 x) → (¬ e137 x) → (¬ e58 x) → (¬ e230 x) → (¬ e49 x) → (¬ e240 x) → (¬ e61 x) → (¬ e46 x) → (¬ e233 x) → (¬ e79 x) → (¬ e157 x) → (¬ e145 x) → (¬ e159 x) → (¬ e147 x) → False :=
  fun n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240

theorem c3630 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e270 x) → (¬ e262 x) → (¬ e268 x) → (¬ e97 x) → (¬ e123 x) → (¬ e269 x) → (¬ e93 x) → (¬ e121 x) → (¬ e95 x) → (¬ e135 x) → (¬ e99 x) → (¬ e81 x) → (¬ e137 x) → (¬ e261 x) → (¬ e83 x) → (¬ e267 x) → False :=
  fun n270 n262 n268 n97 n123 n269 n93 n121 n95 n135 n99 n81 n137 n261 n83 n267 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  c58 h n81 n121 n261 n83 n123 n262 n93 n133 n267 n95 n135 n268 n97 n137 n269 n99 n139 n270

theorem c3631 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e264 x) → (¬ e87 x) → (¬ e275 x) → (¬ e267 x) → (¬ e125 x) → (¬ e93 x) → (¬ e127 x) → (¬ e95 x) → (¬ e263 x) → (¬ e135 x) → (¬ e85 x) → (¬ e109 x) → (¬ e276 x) → (¬ e151 x) → (¬ e111 x) → (¬ e268 x) → False :=
  fun n264 n87 n275 n267 n125 n93 n127 n95 n263 n135 n85 n109 n276 n151 n111 n268 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3043 h n275 n264 n85 n87 n127 n125 n93 n133 n276 n95 n135 n263 n109 n267 n151 n111 n268

theorem c3632 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e272 x) → (¬ e268 x) → (¬ e119 x) → (¬ e157 x) → (¬ e279 x) → (¬ e143 x) → (¬ e267 x) → (¬ e101 x) → (¬ e271 x) → (¬ e280 x) → (¬ e141 x) → (¬ e117 x) → (¬ e135 x) → (¬ e95 x) → (¬ e103 x) → (¬ e159 x) → (¬ e93 x) → False :=
  fun n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280

theorem c3633 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e265 x) → (¬ e270 x) → (¬ e269 x) → (¬ e111 x) → (¬ e99 x) → (¬ e266 x) → (¬ e276 x) → (¬ e137 x) → (¬ e131 x) → (¬ e97 x) → (¬ e89 x) → (¬ e129 x) → (¬ e109 x) → (¬ e91 x) → (¬ e151 x) → (¬ e275 x) → False :=
  fun n265 n270 n269 n111 n99 n266 n276 n137 n131 n97 n89 n129 n109 n91 n151 n275 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  c3044 h n89 n265 n111 n91 n99 n270 n276 n137 n97 n131 n266 n129 n109 n139 n269 n151 n275

theorem c3634 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e273 x) → (¬ e274 x) → (¬ e147 x) → (¬ e269 x) → (¬ e107 x) → (¬ e99 x) → (¬ e119 x) → (¬ e145 x) → (¬ e117 x) → (¬ e159 x) → (¬ e157 x) → (¬ e97 x) → (¬ e270 x) → (¬ e105 x) → (¬ e279 x) → (¬ e137 x) → (¬ e280 x) → False :=
  fun n273 n274 n147 n269 n107 n99 n119 n145 n117 n159 n157 n97 n270 n105 n279 n137 n280 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280

theorem c3635 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e179 x) → (¬ e163 x) → (¬ e135 x) → (¬ e301 x) → (¬ e302 x) → (¬ e310 x) → (¬ e137 x) → (¬ e173 x) → (¬ e175 x) → (¬ e177 x) → (¬ e309 x) → (¬ e123 x) → (¬ e307 x) → (¬ e308 x) → (¬ e161 x) → False :=
  fun n121 n179 n163 n135 n301 n302 n310 n137 n173 n175 n177 n309 n123 n307 n308 n161 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3636 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e316 x) → (¬ e135 x) → (¬ e125 x) → (¬ e315 x) → (¬ e151 x) → (¬ e173 x) → (¬ e189 x) → (¬ e127 x) → (¬ e191 x) → (¬ e165 x) → (¬ e175 x) → (¬ e308 x) → (¬ e303 x) → (¬ e307 x) → (¬ e167 x) → False :=
  fun n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125

theorem c3637 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e311 x) → (¬ e143 x) → (¬ e319 x) → (¬ e307 x) → (¬ e175 x) → (¬ e308 x) → (¬ e312 x) → (¬ e173 x) → (¬ e181 x) → (¬ e159 x) → (¬ e141 x) → (¬ e157 x) → (¬ e197 x) → (¬ e183 x) → (¬ e135 x) → (¬ e199 x) → False :=
  fun n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319

theorem c3638 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e313 x) → (¬ e187 x) → (¬ e309 x) → (¬ e145 x) → (¬ e314 x) → (¬ e310 x) → (¬ e199 x) → (¬ e157 x) → (¬ e147 x) → (¬ e319 x) → (¬ e159 x) → (¬ e179 x) → (¬ e197 x) → (¬ e185 x) → (¬ e137 x) → (¬ e177 x) → False :=
  fun n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310

theorem c3674 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → e95 x → (¬ e302 x) → (¬ e179 x) → False :=
  fun p316 p95 n302 n179 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  c3159 h p316 n139 n179 n302 p95

theorem c3675 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e161 x) → (¬ e179 x) → (¬ e191 x) → (¬ e163 x) → (¬ e302 x) → (¬ e151 x) → False :=
  fun p95 n161 n179 n191 n163 n302 n151 =>
  let n139 : ¬ e139 x := fun p139 => c3348 h p139
  c3161 h n139 n163 n161 n151 n179 n191 n302 p95

theorem c3677 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e309 x) → (¬ e307 x) → (¬ e121 x) → (¬ e175 x) → (¬ e173 x) → (¬ e137 x) → (¬ e123 x) → (¬ e177 x) → (¬ e308 x) → (¬ e135 x) → False :=
  fun p316 n309 n307 n121 n175 n173 n137 n123 n177 n308 n135 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3352 h p316 n308 n309 n177 n175 n173 n137 n123 n121 n307 n135 n133

theorem c3678 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e191 x) → e42 x → (¬ e308 x) → (¬ e151 x) → (¬ e307 x) → (¬ e135 x) → e153 x → False :=
  fun n191 p42 n308 n151 n307 n135 p153 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3353 h n308 n191 p42 n307 n135 n133 n151 p153

theorem c3680 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e311 x) → (¬ e313 x) → (¬ e179 x) → (¬ e159 x) → (¬ e177 x) → (¬ e123 x) → (¬ e301 x) → (¬ e163 x) → (¬ e161 x) → (¬ e308 x) → (¬ e310 x) → (¬ e199 x) → (¬ e307 x) → (¬ e175 x) → (¬ e173 x) → (¬ e137 x) → e153 x → (¬ e121 x) → (¬ e135 x) → (¬ e309 x) → (¬ e312 x) → False :=
  fun n311 n313 n179 n159 n177 n123 n301 n163 n161 n308 n310 n199 n307 n175 n173 n137 p153 n121 n135 n309 n312 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3361 h n310 n312 n313 n311 n301 n199 n179 n163 n161 n308 n309 n307 n177 n175 n173 n137 n123 n121 n135 n133 n159 p153

theorem c3683 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → e95 x → (¬ e135 x) → (¬ e127 x) → (¬ e151 x) → e153 x → False :=
  fun p179 p95 n135 n127 n151 p153 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3364 h p179 p95 n135 n133 n127 n151 p153

theorem c3684 {x : ℕ → ℤ} (h : OddEvenBad x) : e163 x → e153 x → (¬ e308 x) → (¬ e307 x) → (¬ e303 x) → (¬ e316 x) → (¬ e173 x) → (¬ e167 x) → (¬ e165 x) → (¬ e125 x) → (¬ e175 x) → (¬ e135 x) → (¬ e151 x) → (¬ e127 x) → False :=
  fun p163 p153 n308 n307 n303 n316 n173 n167 n165 n125 n175 n135 n151 n127 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3365 h p163 n316 n308 n307 n303 n175 n173 n167 n165 n125 n135 n133 n127 n151 p153

theorem c3688 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e268 x) → (¬ e159 x) → (¬ e135 x) → (¬ e119 x) → (¬ e93 x) → (¬ e95 x) → (¬ e117 x) → e102 x → False :=
  fun p153 n268 n159 n135 n119 n93 n95 n117 p102 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3377 h p102 n135 n133 n95 n93 n119 n268 n159 n117 p153

theorem c3693 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e268 x) → (¬ e264 x) → e308 x → (¬ e276 x) → (¬ e111 x) → (¬ e93 x) → (¬ e151 x) → e10 x → (¬ e267 x) → (¬ e135 x) → False :=
  fun n268 n264 p308 n276 n111 n93 n151 p10 n267 n135 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3404 h p10 n267 n264 n276 n111 n93 n151 n133 n135 p308 n268

theorem c3694 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e268 x) → e308 x → (¬ e93 x) → (¬ e151 x) → (¬ e135 x) → (¬ e191 x) → (¬ e99 x) → (¬ e189 x) → False :=
  fun n268 p308 n93 n151 n135 n191 n99 n189 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3406 h n93 n151 n133 n135 p308 n191 n99 n268 n189

theorem c3696 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e123 x) → (¬ e177 x) → (¬ e137 x) → (¬ e121 x) → (¬ e308 x) → (¬ e135 x) → (¬ e173 x) → (¬ e175 x) → (¬ e307 x) → False :=
  fun p316 n123 n177 n137 n121 n308 n135 n173 n175 n307 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3420 h p316 n177 n123 n137 n121 n307 n133 n135 n173 n175 n308

theorem c3698 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e161 x) → (¬ e302 x) → (¬ e163 x) → (¬ e127 x) → (¬ e151 x) → (¬ e191 x) → (¬ e135 x) → e153 x → False :=
  fun p95 n161 n302 n163 n127 n151 n191 n135 p153 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3427 h p95 n302 n161 n163 n127 n151 n191 n133 n135 p153

theorem c3699 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → e153 x → (¬ e135 x) → (¬ e308 x) → False :=
  fun p159 p153 n135 n308 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3430 h p159 n133 n135 n308 p153

theorem c3700 {x : ℕ → ℤ} (h : OddEvenBad x) : e119 x → e153 x → (¬ e135 x) → (¬ e308 x) → False :=
  fun p119 p153 n135 n308 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3431 h p119 n133 n135 n308 p153

theorem c3701 {x : ℕ → ℤ} (h : OddEvenBad x) : e76 x → e153 x → (¬ e135 x) → (¬ e99 x) → False :=
  fun p76 p153 n135 n99 =>
  let n133 : ¬ e133 x := fun p133 => c3555 h p133
  c3432 h n133 n135 n99 p76 p153

theorem c3702 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e179 x → (¬ e76 x) → e109 x → False :=
  fun p153 p179 n76 p109 =>
  let n260 : ¬ e260 x := fun p260 => c1926 h p179 p260
  let n258 : ¬ e258 x := fun p258 => c1925 h p179 p258
  let n256 : ¬ e256 x := fun p256 => c1924 h p179 p256
  let n199 : ¬ e199 x := fun p199 => c1919 h p179 p199
  let n195 : ¬ e195 x := fun p195 => c1917 h p179 p195
  let n191 : ¬ e191 x := fun p191 => c1915 h p179 p191
  let n73 : ¬ e73 x := fun p73 => c672 h p73 p179
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c3703 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → e77 x → e157 x → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p94 p77 p157 n119 p109 n117 =>
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n220 : ¬ e220 x := fun p220 => c1755 h p157 p220
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n76 : ¬ e76 x := fun p76 => c3622 h p76 n119 p109 n117
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n208 : ¬ e208 x := fun p208 => c833 h p94 p208
  let n211 : ¬ e211 x := fun p211 => c2604 h p77 p94 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3704 {x : ℕ → ℤ} (h : OddEvenBad x) : e77 x → e157 x → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p77 p157 n119 p109 n117 =>
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n107 : ¬ e107 x := fun p107 => c1028 h p107 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n48 : ¬ e48 x := fun p48 => c382 h p48 p109
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n94 : ¬ e94 x := fun p94 => c3703 h p94 p77 p157 n119 p109 n117
  let p102 : e102 x := Classical.byContradiction fun n102 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n98 : ¬ e98 x := fun p98 => c909 h p98 p102
  let n106 : ¬ e106 x := fun p106 => c949 h p102 p106
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3705 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p157 n119 p109 n117 =>
  let n76 : ¬ e76 x := fun p76 => c3622 h p76 n119 p109 n117
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n104 : ¬ e104 x := fun p104 => c993 h p104 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n96 : ¬ e96 x := fun p96 => c881 h p96 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n80 : ¬ e80 x := fun p80 => c745 h p80 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n44 : ¬ e44 x := fun p44 => c339 h p44 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n78 : ¬ e78 x := fun p78 => c717 h p78 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n77 : ¬ e77 x := fun p77 => c3704 h p77 p157 n119 p109 n117
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p71 : e71 x := Classical.byContradiction fun n71 => c3603 h n77 n79 n76 n75 n78 n71 n56 n54 n53 n52 p109
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n102 : ¬ e102 x := fun p102 => c2460 h p41 p102 p157
  let n118 : ¬ e118 x := fun p118 => c638 h p71 p118
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c3706 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → (¬ e137 x) → (¬ e151 x) → (¬ e157 x) → (¬ e76 x) → (¬ e237 x) → e109 x → False :=
  fun p179 n137 n151 n157 n76 n237 p109 =>
  let n159 : ¬ e159 x := fun p159 => c1766 h p159 p179
  let n153 : ¬ e153 x := fun p153 => c3702 h p153 p179 n76 p109
  c3621 h n76 n153 n157 p179 n159 n137 n151 n237 p109

theorem c3707 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e135 x) → e102 x → (¬ e159 x) → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p165 n135 p102 n159 n119 p109 n117 =>
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n157 : ¬ e157 x := fun p157 => c3705 h p157 n119 p109 n117
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n141 : ¬ e141 x := fun p141 => c1520 h p141 p165
  let n143 : ¬ e143 x := fun p143 => c1569 h p143 p165
  let n268 : ¬ e268 x := fun p268 => c1804 h p165 p268
  let n272 : ¬ e272 x := fun p272 => c1805 h p165 p272
  let n280 : ¬ e280 x := fun p280 => c1807 h p165 p280
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c3708 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e135 x) → e102 x → (¬ e159 x) → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p121 n135 p102 n159 n119 p109 n117 =>
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n157 : ¬ e157 x := fun p157 => c3705 h p157 n119 p109 n117
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n141 : ¬ e141 x := fun p141 => c1195 h p121 p141
  let n143 : ¬ e143 x := fun p143 => c1196 h p121 p143
  let n268 : ¬ e268 x := fun p268 => c1207 h p121 p268
  let n272 : ¬ e272 x := fun p272 => c1208 h p121 p272
  let n280 : ¬ e280 x := fun p280 => c1211 h p121 p280
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c3710 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → (¬ e141 x) → (¬ e143 x) → (¬ e135 x) → (¬ e158 x) → (¬ e134 x) → (¬ e66 x) → (¬ e54 x) → (¬ e75 x) → (¬ e78 x) → (¬ e159 x) → (¬ e153 x) → (¬ e151 x) → (¬ e157 x) → e109 x → False :=
  fun p167 n141 n143 n135 n158 n134 n66 n54 n75 n78 n159 n153 n151 n157 p109 =>
  let n150 : ¬ e150 x := fun p150 => c1044 h p109 p150
  let n72 : ¬ e72 x := fun p72 => c643 h p72 p109
  let n69 : ¬ e69 x := fun p69 => c611 h p69 p109
  let n63 : ¬ e63 x := fun p63 => c545 h p63 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n136 : ¬ e136 x := fun p136 => c1435 h p136 p167
  let n144 : ¬ e144 x := fun p144 => c1589 h p144 p167
  let n152 : ¬ e152 x := fun p152 => c1688 h p152 p167
  let n155 : ¬ e155 x := fun p155 => c1727 h p155 p167
  let n156 : ¬ e156 x := fun p156 => c1743 h p156 p167
  let n160 : ¬ e160 x := fun p160 => c1775 h p160 p167
  let p142 : e142 x := Classical.byContradiction fun n142 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  c1555 h p142 p154

theorem c3716 {x : ℕ → ℤ} (h : OddEvenBad x) : e177 x → (¬ e135 x) → e102 x → (¬ e159 x) → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p177 n135 p102 n159 n119 p109 n117 =>
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n157 : ¬ e157 x := fun p157 => c3705 h p157 n119 p109 n117
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n141 : ¬ e141 x := fun p141 => c1524 h p141 p177
  let n143 : ¬ e143 x := fun p143 => c1573 h p143 p177
  let n268 : ¬ e268 x := fun p268 => c1906 h p177 p268
  let n272 : ¬ e272 x := fun p272 => c1907 h p177 p272
  let n280 : ¬ e280 x := fun p280 => c1910 h p177 p280
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c3723 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e173 x) → (¬ e123 x) → (¬ e175 x) → (¬ e177 x) → (¬ e121 x) → (¬ e135 x) → e102 x → (¬ e179 x) → (¬ e137 x) → (¬ e308 x) → False :=
  fun p304 n173 n123 n175 n177 n121 n135 p102 n179 n137 n308 =>
  let n309 : ¬ e309 x := fun p309 => c965 h p102 p309
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  c3589 h p304 n309 n308 n179 n177 n175 n173 n163 n161 n137 n123 n121 n307 n135

theorem c3724 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e135 x) → e102 x → (¬ e159 x) → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p125 n135 p102 n159 n119 p109 n117 =>
  let n279 : ¬ e279 x := fun p279 => c962 h p102 p279
  let n271 : ¬ e271 x := fun p271 => c959 h p102 p271
  let n267 : ¬ e267 x := fun p267 => c957 h p102 p267
  let n157 : ¬ e157 x := fun p157 => c3705 h p157 n119 p109 n117
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n141 : ¬ e141 x := fun p141 => c1249 h p125 p141
  let n143 : ¬ e143 x := fun p143 => c1250 h p125 p143
  let n268 : ¬ e268 x := fun p268 => c1265 h p125 p268
  let n272 : ¬ e272 x := fun p272 => c1266 h p125 p272
  let n280 : ¬ e280 x := fun p280 => c1269 h p125 p280
  c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93

theorem c3730 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → e191 x → (¬ e173 x) → (¬ e175 x) → (¬ e177 x) → (¬ e121 x) → (¬ e135 x) → e102 x → (¬ e159 x) → (¬ e157 x) → (¬ e308 x) → False :=
  fun p143 p191 n173 n175 n177 n121 n135 p102 n159 n157 n308 =>
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  let n301 : ¬ e301 x := fun p301 => c2047 h p191 p301
  let n199 : ¬ e199 x := fun p199 => c2032 h p191 p199
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n163 : ¬ e163 x := fun p163 => c1790 h p163 p191
  let n161 : ¬ e161 x := fun p161 => c1785 h p161 p191
  let n309 : ¬ e309 x := fun p309 => c965 h p102 p309
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n123 : ¬ e123 x := fun p123 => c1217 h p123 p143
  let n137 : ¬ e137 x := fun p137 => c1443 h p137 p143
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n147 : ¬ e147 x := fun p147 => c1562 h p143 p147
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n197 : ¬ e197 x := fun p197 => c1577 h p143 p197
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let n319 : ¬ e319 x := fun p319 => c1583 h p143 p319
  let p302 : e302 x := Classical.byContradiction fun n302 => c3635 h n121 n179 n163 n135 n301 n302 n310 n137 n173 n175 n177 n309 n123 n307 n308 n161
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n187 : ¬ e187 x := fun p187 => c2679 h p143 p187 p302
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c3731 {x : ℕ → ℤ} (h : OddEvenBad x) : e313 x → (¬ e319 x) → (¬ e197 x) → (¬ e312 x) → (¬ e143 x) → (¬ e199 x) → (¬ e173 x) → (¬ e175 x) → (¬ e135 x) → (¬ e307 x) → (¬ e159 x) → (¬ e157 x) → (¬ e308 x) → False :=
  fun p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308 =>
  let n141 : ¬ e141 x := fun p141 => c1551 h p141 p313
  let n181 : ¬ e181 x := fun p181 => c1953 h p181 p313
  let n183 : ¬ e183 x := fun p183 => c1990 h p183 p313
  let n311 : ¬ e311 x := fun p311 => c2251 h p311 p313
  c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199

theorem c3734 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e135 x) → e102 x → (¬ e159 x) → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p153 n135 p102 n159 n119 p109 n117 =>
  let n118 : ¬ e118 x := fun p118 => c952 h p102 p118
  let n106 : ¬ e106 x := fun p106 => c949 h p102 p106
  let n98 : ¬ e98 x := fun p98 => c909 h p98 p102
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n107 : ¬ e107 x := fun p107 => c1028 h p107 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n48 : ¬ e48 x := fun p48 => c382 h p48 p109
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n78 : ¬ e78 x := fun p78 => c716 h p78 p153
  let p268 : e268 x := Classical.byContradiction fun n268 => c3688 h p153 n268 n159 n135 n119 n93 n95 n117 p102
  let n75 : ¬ e75 x := fun p75 => c2557 h p75 p153 p268
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3735 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e153 x) → (¬ e239 x) → (¬ e159 x) → (¬ e157 x) → (¬ e76 x) → (¬ e237 x) → e109 x → False :=
  fun p191 n153 n239 n159 n157 n76 n237 p109 =>
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n49 : ¬ e49 x := fun p49 => c389 h p49 p109
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let n73 : ¬ e73 x := fun p73 => c674 h p73 p191
  let n151 : ¬ e151 x := fun p151 => c1663 h p151 p191
  let n155 : ¬ e155 x := fun p155 => c1736 h p155 p191
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n238 : ¬ e238 x := fun p238 => c2036 h p191 p238
  let n240 : ¬ e240 x := fun p240 => c2037 h p191 p240
  let p235 : e235 x := Classical.byContradiction fun n235 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n58 : ¬ e58 x := fun p58 => c511 h p58 p235
  let n61 : ¬ e61 x := fun p61 => c537 h p61 p235
  let n137 : ¬ e137 x := fun p137 => c1457 h p137 p235
  let n145 : ¬ e145 x := fun p145 => c1604 h p145 p235
  let n147 : ¬ e147 x := fun p147 => c1626 h p147 p235
  let n229 : ¬ e229 x := fun p229 => c2110 h p229 p235
  let n230 : ¬ e230 x := fun p230 => c2112 h p230 p235
  let n233 : ¬ e233 x := fun p233 => c2120 h p233 p235
  let n234 : ¬ e234 x := fun p234 => c2123 h p234 p235
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c3736 {x : ℕ → ℤ} (h : OddEvenBad x) : e235 x → (¬ e240 x) → (¬ e239 x) → (¬ e159 x) → (¬ e157 x) → (¬ e76 x) → e109 x → False :=
  fun p235 n240 n239 n159 n157 n76 p109 =>
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n49 : ¬ e49 x := fun p49 => c389 h p49 p109
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let n58 : ¬ e58 x := fun p58 => c511 h p58 p235
  let n61 : ¬ e61 x := fun p61 => c537 h p61 p235
  let n137 : ¬ e137 x := fun p137 => c1457 h p137 p235
  let n145 : ¬ e145 x := fun p145 => c1604 h p145 p235
  let n147 : ¬ e147 x := fun p147 => c1626 h p147 p235
  let n229 : ¬ e229 x := fun p229 => c2110 h p229 p235
  let n230 : ¬ e230 x := fun p230 => c2112 h p230 p235
  let n233 : ¬ e233 x := fun p233 => c2120 h p233 p235
  let n234 : ¬ e234 x := fun p234 => c2123 h p234 p235
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c3737 {x : ℕ → ℤ} (h : OddEvenBad x) : e238 x → (¬ e151 x) → (¬ e191 x) → (¬ e125 x) → (¬ e177 x) → (¬ e121 x) → (¬ e165 x) → (¬ e135 x) → e102 x → e109 x → False :=
  fun p238 n151 n191 n125 n177 n121 n165 n135 p102 p109 =>
  let n315 : ¬ e315 x := fun p315 => c966 h p102 p315
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n303 : ¬ e303 x := fun p303 => c963 h p102 p303
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n123 : ¬ e123 x := fun p123 => c1235 h p123 p238
  let n127 : ¬ e127 x := fun p127 => c1294 h p127 p238
  let n137 : ¬ e137 x := fun p137 => c1459 h p137 p238
  let n167 : ¬ e167 x := fun p167 => c1819 h p167 p238
  let n173 : ¬ e173 x := fun p173 => c1854 h p173 p238
  let n175 : ¬ e175 x := fun p175 => c1876 h p175 p238
  let n179 : ¬ e179 x := fun p179 => c1922 h p179 p238
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n304 : ¬ e304 x := fun p304 => c3723 h p304 n173 n123 n175 n177 n121 n135 p102 n179 n137 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c3738 {x : ℕ → ℤ} (h : OddEvenBad x) : e236 x → (¬ e151 x) → (¬ e191 x) → (¬ e125 x) → (¬ e177 x) → (¬ e121 x) → (¬ e165 x) → (¬ e135 x) → e102 x → e109 x → False :=
  fun p236 n151 n191 n125 n177 n121 n165 n135 p102 p109 =>
  let n315 : ¬ e315 x := fun p315 => c966 h p102 p315
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n303 : ¬ e303 x := fun p303 => c963 h p102 p303
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n123 : ¬ e123 x := fun p123 => c1234 h p123 p236
  let n127 : ¬ e127 x := fun p127 => c1293 h p127 p236
  let n137 : ¬ e137 x := fun p137 => c1458 h p137 p236
  let n167 : ¬ e167 x := fun p167 => c1818 h p167 p236
  let n173 : ¬ e173 x := fun p173 => c1853 h p173 p236
  let n175 : ¬ e175 x := fun p175 => c1875 h p175 p236
  let n179 : ¬ e179 x := fun p179 => c1921 h p179 p236
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n304 : ¬ e304 x := fun p304 => c3723 h p304 n173 n123 n175 n177 n121 n135 p102 n179 n137 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c3739 {x : ℕ → ℤ} (h : OddEvenBad x) : e73 x → (¬ e179 x) → (¬ e151 x) → (¬ e191 x) → (¬ e125 x) → (¬ e177 x) → (¬ e121 x) → (¬ e165 x) → (¬ e135 x) → (¬ e137 x) → e102 x → e109 x → False :=
  fun p73 n179 n151 n191 n125 n177 n121 n165 n135 n137 p102 p109 =>
  let n315 : ¬ e315 x := fun p315 => c966 h p102 p315
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n303 : ¬ e303 x := fun p303 => c963 h p102 p303
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n123 : ¬ e123 x := fun p123 => c657 h p73 p123
  let n127 : ¬ e127 x := fun p127 => c659 h p73 p127
  let n167 : ¬ e167 x := fun p167 => c668 h p73 p167
  let n173 : ¬ e173 x := fun p173 => c669 h p73 p173
  let n175 : ¬ e175 x := fun p175 => c670 h p73 p175
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n304 : ¬ e304 x := fun p304 => c3723 h p304 n173 n123 n175 n177 n121 n135 p102 n179 n137 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c3740 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e153 x) → (¬ e125 x) → (¬ e177 x) → (¬ e121 x) → (¬ e165 x) → (¬ e135 x) → (¬ e137 x) → (¬ e240 x) → e102 x → (¬ e159 x) → (¬ e157 x) → (¬ e76 x) → (¬ e237 x) → e109 x → False :=
  fun n151 n153 n125 n177 n121 n165 n135 n137 n240 p102 n159 n157 n76 n237 p109 =>
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n191 : ¬ e191 x := fun p191 => c3735 h p191 n153 n239 n159 n157 n76 n237 p109
  let n235 : ¬ e235 x := fun p235 => c3736 h p235 n240 n239 n159 n157 n76 p109
  let n315 : ¬ e315 x := fun p315 => c966 h p102 p315
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n303 : ¬ e303 x := fun p303 => c963 h p102 p303
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n238 : ¬ e238 x := fun p238 => c3737 h p238 n151 n191 n125 n177 n121 n165 n135 p102 p109
  let n236 : ¬ e236 x := fun p236 => c3738 h p236 n151 n191 n125 n177 n121 n165 n135 p102 p109
  let n179 : ¬ e179 x := fun p179 => c3706 h p179 n137 n151 n157 n76 n237 p109
  let n73 : ¬ e73 x := fun p73 => c3739 h p73 n179 n151 n191 n125 n177 n121 n165 n135 n137 p102 p109
  let p155 : e155 x := Classical.byContradiction fun n155 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n123 : ¬ e123 x := fun p123 => c1221 h p123 p155
  let n127 : ¬ e127 x := fun p127 => c1283 h p127 p155
  let n167 : ¬ e167 x := fun p167 => c1727 h p155 p167
  let n173 : ¬ e173 x := fun p173 => c1728 h p155 p173
  let n175 : ¬ e175 x := fun p175 => c1729 h p155 p175
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n304 : ¬ e304 x := fun p304 => c3723 h p304 n173 n123 n175 n177 n121 n135 p102 n179 n137 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c3741 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e313 x) → (¬ e319 x) → (¬ e199 x) → (¬ e197 x) → (¬ e145 x) → (¬ e147 x) → (¬ e314 x) → (¬ e310 x) → (¬ e179 x) → (¬ e177 x) → (¬ e137 x) → (¬ e309 x) → (¬ e159 x) → (¬ e157 x) → False :=
  fun p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157 =>
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c3742 {x : ℕ → ℤ} (h : OddEvenBad x) : e181 x → (¬ e313 x) → (¬ e319 x) → (¬ e199 x) → (¬ e197 x) → (¬ e145 x) → (¬ e147 x) → (¬ e314 x) → (¬ e310 x) → (¬ e179 x) → (¬ e177 x) → (¬ e137 x) → (¬ e309 x) → (¬ e159 x) → (¬ e157 x) → False :=
  fun p181 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157 =>
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c3743 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e319 x) → (¬ e199 x) → (¬ e143 x) → (¬ e197 x) → (¬ e141 x) → (¬ e145 x) → (¬ e147 x) → (¬ e314 x) → (¬ e312 x) → (¬ e310 x) → e151 x → (¬ e177 x) → (¬ e135 x) → (¬ e137 x) → e102 x → (¬ e159 x) → (¬ e157 x) → (¬ e308 x) → False :=
  fun n319 n199 n143 n197 n141 n145 n147 n314 n312 n310 p151 n177 n135 n137 p102 n159 n157 n308 =>
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n309 : ¬ e309 x := fun p309 => c965 h p102 p309
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n313 : ¬ e313 x := fun p313 => c3731 h p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308
  let n183 : ¬ e183 x := fun p183 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let n181 : ¬ e181 x := fun p181 => c3742 h p181 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let p311 : e311 x := Classical.byContradiction fun n311 => c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199
  let n187 : ¬ e187 x := fun p187 => c2017 h p187 p311
  let n185 : ¬ e185 x := fun p185 => c2695 h p151 p185 p311
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c3744 {x : ℕ → ℤ} (h : OddEvenBad x) : e319 x → (¬ e143 x) → (¬ e141 x) → (¬ e145 x) → (¬ e147 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e304 x) → e151 x → (¬ e153 x) → (¬ e125 x) → (¬ e165 x) → (¬ e303 x) → False :=
  fun p319 n143 n141 n145 n147 n318 n314 n312 n306 n304 p151 n153 n125 n165 n303 =>
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n181 : ¬ e181 x := fun p181 => c1957 h p181 p319
  let n183 : ¬ e183 x := fun p183 => c1992 h p183 p319
  let n193 : ¬ e193 x := fun p193 => c2062 h p193 p319
  let n195 : ¬ e195 x := fun p195 => c2073 h p195 p319
  let n317 : ¬ e317 x := fun p317 => c2255 h p317 p319
  let n311 : ¬ e311 x := fun p311 => c3608 h p311 n193 n317 n147 n318 n314 n306 p151 n153 n145
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c3745 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → (¬ e145 x) → (¬ e147 x) → (¬ e318 x) → (¬ e314 x) → (¬ e306 x) → (¬ e305 x) → (¬ e171 x) → (¬ e169 x) → (¬ e155 x) → (¬ e131 x) → (¬ e129 x) → (¬ e153 x) → False :=
  fun p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153 =>
  let n185 : ¬ e185 x := fun p185 => c2005 h p185 p199
  let n187 : ¬ e187 x := fun p187 => c2015 h p187 p199
  let n193 : ¬ e193 x := fun p193 => c2056 h p193 p199
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let n313 : ¬ e313 x := fun p313 => c2085 h p199 p313
  let n317 : ¬ e317 x := fun p317 => c2086 h p199 p317
  c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318

theorem c3746 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e319 x) → (¬ e197 x) → (¬ e143 x) → (¬ e199 x) → (¬ e145 x) → (¬ e147 x) → e302 x → e151 x → (¬ e191 x) → (¬ e177 x) → (¬ e165 x) → (¬ e135 x) → (¬ e137 x) → e102 x → (¬ e159 x) → (¬ e157 x) → (¬ e76 x) → e109 x → False :=
  fun n319 n197 n143 n199 n145 n147 p302 p151 n191 n177 n165 n135 n137 p102 n159 n157 n76 p109 =>
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n247 : ¬ e247 x := fun p247 => c1669 h p151 p247
  let n243 : ¬ e243 x := fun p243 => c1667 h p151 p243
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n309 : ¬ e309 x := fun p309 => c965 h p102 p309
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let p141 : e141 x := Classical.byContradiction fun n141 => c3743 h n319 n199 n143 n197 n141 n145 n147 n314 n312 n310 p151 n177 n135 n137 p102 n159 n157 n308
  let n313 : ¬ e313 x := fun p313 => c3731 h p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308
  let n52 : ¬ e52 x := fun p52 => c424 h p52 p141
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n251 : ¬ e251 x := fun p251 => c1538 h p141 p251
  let n257 : ¬ e257 x := fun p257 => c1539 h p141 p257
  let n259 : ¬ e259 x := fun p259 => c1540 h p141 p259
  let n183 : ¬ e183 x := fun p183 => c2672 h p141 p183 p302
  let n258 : ¬ e258 x := fun p258 => c2676 h p141 p258 p302
  let n260 : ¬ e260 x := fun p260 => c2677 h p141 p260 p302
  let p187 : e187 x := Classical.byContradiction fun n187 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n10 : ¬ e10 x := fun p10 => c2286 h p10 p151 p256
  let n13 : ¬ e13 x := fun p13 => c2342 h p13 p151 p256
  let n31 : ¬ e31 x := fun p31 => c3331 h p31 n10 p302
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n252 : ¬ e252 x := fun p252 => c2310 h p11 p141 p252
  let p248 : e248 x := Classical.byContradiction fun n248 => c53 h n40 n173 n247 n43 n175 n248 n52 n181 n251 n55 n183 n252 n76 n197 n259 n79 n199 n260
  let n244 : ¬ e244 x := fun p244 => c2144 h p244 p248
  let n28 : ¬ e28 x := fun p28 => c2420 h p28 p151 p248
  c52 h n28 n165 n243 n31 n167 n244 n52 n181 n251 n55 n183 n252 n70 n193 n257 n73 n195 n258

theorem c3747 {x : ℕ → ℤ} (h : OddEvenBad x) : e319 x → (¬ e143 x) → (¬ e145 x) → (¬ e147 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e304 x) → e151 x → (¬ e153 x) → (¬ e125 x) → (¬ e165 x) → (¬ e303 x) → False :=
  fun p319 n143 n145 n147 n318 n314 n312 n306 n304 p151 n153 n125 n165 n303 =>
  let n141 : ¬ e141 x := fun p141 => c1554 h p141 p319
  c3744 h p319 n143 n141 n145 n147 n318 n314 n312 n306 n304 p151 n153 n125 n165 n303

theorem c3748 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → (¬ e78 x) → e102 x → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p197 n78 p102 n119 p109 n117 =>
  let n118 : ¬ e118 x := fun p118 => c952 h p102 p118
  let n106 : ¬ e106 x := fun p106 => c949 h p102 p106
  let n98 : ¬ e98 x := fun p98 => c909 h p98 p102
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n107 : ¬ e107 x := fun p107 => c1028 h p107 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n48 : ¬ e48 x := fun p48 => c382 h p48 p109
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n57 : ¬ e57 x := fun p57 => c499 h p57 p197
  let n60 : ¬ e60 x := fun p60 => c525 h p60 p197
  let n75 : ¬ e75 x := fun p75 => c687 h p75 p197
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3749 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e145 x) → (¬ e147 x) → (¬ e197 x) → e302 x → (¬ e304 x) → e151 x → (¬ e191 x) → (¬ e153 x) → (¬ e125 x) → (¬ e177 x) → (¬ e165 x) → (¬ e135 x) → (¬ e137 x) → e102 x → (¬ e159 x) → (¬ e157 x) → (¬ e76 x) → e109 x → False :=
  fun n143 n145 n147 n197 p302 n304 p151 n191 n153 n125 n177 n165 n135 n137 p102 n159 n157 n76 p109 =>
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n303 : ¬ e303 x := fun p303 => c963 h p102 p303
  let n319 : ¬ e319 x := fun p319 => c3747 h p319 n143 n145 n147 n318 n314 n312 n306 n304 p151 n153 n125 n165 n303
  c3746 h n319 n197 n143 n199 n145 n147 p302 p151 n191 n177 n165 n135 n137 p102 n159 n157 n76 p109

theorem c3750 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e145 x) → (¬ e147 x) → (¬ e197 x) → e302 x → (¬ e304 x) → e151 x → (¬ e191 x) → (¬ e153 x) → (¬ e125 x) → (¬ e177 x) → (¬ e165 x) → (¬ e135 x) → (¬ e137 x) → e102 x → (¬ e159 x) → (¬ e157 x) → (¬ e76 x) → e109 x → False :=
  fun n145 n147 n197 p302 n304 p151 n191 n153 n125 n177 n165 n135 n137 p102 n159 n157 n76 p109 =>
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n309 : ¬ e309 x := fun p309 => c965 h p102 p309
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  let p143 : e143 x := Classical.byContradiction fun n143 => c3749 h n143 n145 n147 n197 p302 n304 p151 n191 n153 n125 n177 n165 n135 n137 p102 n159 n157 n76 p109
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let n319 : ¬ e319 x := fun p319 => c1583 h p143 p319
  let n187 : ¬ e187 x := fun p187 => c2679 h p143 p187 p302
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c3751 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → (¬ e197 x) → e302 x → (¬ e304 x) → (¬ e255 x) → (¬ e249 x) → (¬ e179 x) → (¬ e167 x) → (¬ e155 x) → (¬ e127 x) → (¬ e73 x) → (¬ e191 x) → (¬ e153 x) → (¬ e125 x) → (¬ e177 x) → (¬ e165 x) → (¬ e303 x) → (¬ e76 x) → e109 x → False :=
  fun p145 n197 p302 n304 n255 n249 n179 n167 n155 n127 n73 n191 n153 n125 n177 n165 n303 n76 p109 =>
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n49 : ¬ e49 x := fun p49 => c389 h p49 p109
  let n46 : ¬ e46 x := fun p46 => c374 h p46 p109
  let n58 : ¬ e58 x := fun p58 => c506 h p58 p145
  let n141 : ¬ e141 x := fun p141 => c1509 h p141 p145
  let n143 : ¬ e143 x := fun p143 => c1561 h p143 p145
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n259 : ¬ e259 x := fun p259 => c1608 h p145 p259
  let n317 : ¬ e317 x := fun p317 => c1612 h p145 p317
  let n181 : ¬ e181 x := fun p181 => c2684 h p145 p181 p302
  let n311 : ¬ e311 x := fun p311 => c2690 h p145 p302 p311
  let n195 : ¬ e195 x := fun p195 => c2686 h p145 p195 p302
  let p183 : e183 x := Classical.byContradiction fun n183 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n61 : ¬ e61 x := fun p61 => c535 h p61 p183
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let p250 : e250 x := Classical.byContradiction fun n250 => c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  c2151 h p250 p256

theorem c3752 {x : ℕ → ℤ} (h : OddEvenBad x) : e151 x → (¬ e135 x) → (¬ e137 x) → e102 x → (¬ e159 x) → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p151 n135 n137 p102 n159 n119 p109 n117 =>
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n237 : ¬ e237 x := fun p237 => c3616 h n79 p237 n119 p109 n117
  let n76 : ¬ e76 x := fun p76 => c3622 h p76 n119 p109 n117
  let n157 : ¬ e157 x := fun p157 => c3705 h p157 n119 p109 n117
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n153 : ¬ e153 x := fun p153 => c3734 h p153 n135 p102 n159 n119 p109 n117
  let n191 : ¬ e191 x := fun p191 => c3735 h p191 n153 n239 n159 n157 n76 n237 p109
  let n125 : ¬ e125 x := fun p125 => c3724 h p125 n135 p102 n159 n119 p109 n117
  let n177 : ¬ e177 x := fun p177 => c3716 h p177 n135 p102 n159 n119 p109 n117
  let n121 : ¬ e121 x := fun p121 => c3708 h p121 n135 p102 n159 n119 p109 n117
  let n165 : ¬ e165 x := fun p165 => c3707 h p165 n135 p102 n159 n119 p109 n117
  let n309 : ¬ e309 x := fun p309 => c965 h p102 p309
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n303 : ¬ e303 x := fun p303 => c963 h p102 p303
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n78 : ¬ e78 x := fun p78 => c715 h p78 p151
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n175 : ¬ e175 x := fun p175 => c1657 h p151 p175
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n304 : ¬ e304 x := fun p304 => c3723 h p304 n173 n123 n175 n177 n121 n135 p102 n179 n137 n308
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n197 : ¬ e197 x := fun p197 => c3748 h p197 n78 p102 n119 p109 n117
  let n145 : ¬ e145 x := fun p145 => c3751 h p145 n197 p302 n304 n255 n249 n179 n167 n155 n127 n73 n191 n153 n125 n177 n165 n303 n76 p109
  let p147 : e147 x := Classical.byContradiction fun n147 => c3750 h n145 n147 n197 p302 n304 p151 n191 n153 n125 n177 n165 n135 n137 p102 n159 n157 n76 p109
  let n141 : ¬ e141 x := fun p141 => c1511 h p141 p147
  let n143 : ¬ e143 x := fun p143 => c1562 h p143 p147
  let n181 : ¬ e181 x := fun p181 => c1623 h p147 p181
  let n183 : ¬ e183 x := fun p183 => c1624 h p147 p183
  let n193 : ¬ e193 x := fun p193 => c1625 h p147 p193
  let n311 : ¬ e311 x := fun p311 => c1628 h p147 p311
  let n317 : ¬ e317 x := fun p317 => c1629 h p147 p317
  let n319 : ¬ e319 x := fun p319 => c1630 h p147 p319
  let p199 : e199 x := Classical.byContradiction fun n199 => c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199
  let p195 : e195 x := Classical.byContradiction fun n195 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  c2066 h p195 p199

theorem c3753 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e135 x) → (¬ e137 x) → e102 x → (¬ e159 x) → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun n135 n137 p102 n159 n119 p109 n117 =>
  let n315 : ¬ e315 x := fun p315 => c966 h p102 p315
  let n307 : ¬ e307 x := fun p307 => c964 h p102 p307
  let n303 : ¬ e303 x := fun p303 => c963 h p102 p303
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n157 : ¬ e157 x := fun p157 => c3705 h p157 n119 p109 n117
  let n76 : ¬ e76 x := fun p76 => c3622 h p76 n119 p109 n117
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n237 : ¬ e237 x := fun p237 => c3616 h n79 p237 n119 p109 n117
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n165 : ¬ e165 x := fun p165 => c3707 h p165 n135 p102 n159 n119 p109 n117
  let n121 : ¬ e121 x := fun p121 => c3708 h p121 n135 p102 n159 n119 p109 n117
  let n177 : ¬ e177 x := fun p177 => c3716 h p177 n135 p102 n159 n119 p109 n117
  let n125 : ¬ e125 x := fun p125 => c3724 h p125 n135 p102 n159 n119 p109 n117
  let n153 : ¬ e153 x := fun p153 => c3734 h p153 n135 p102 n159 n119 p109 n117
  let n191 : ¬ e191 x := fun p191 => c3735 h p191 n153 n239 n159 n157 n76 n237 p109
  let n151 : ¬ e151 x := fun p151 => c3752 h p151 n135 n137 p102 n159 n119 p109 n117
  let n179 : ¬ e179 x := fun p179 => c3706 h p179 n137 n151 n157 n76 n237 p109
  let p240 : e240 x := Classical.byContradiction fun n240 => c3740 h n151 n153 n125 n177 n121 n165 n135 n137 n240 p102 n159 n157 n76 n237 p109
  let n123 : ¬ e123 x := fun p123 => c1236 h p123 p240
  let n127 : ¬ e127 x := fun p127 => c1295 h p127 p240
  let n167 : ¬ e167 x := fun p167 => c1820 h p167 p240
  let n173 : ¬ e173 x := fun p173 => c1855 h p173 p240
  let n175 : ¬ e175 x := fun p175 => c1877 h p175 p240
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let n304 : ¬ e304 x := fun p304 => c3723 h p304 n173 n123 n175 n177 n121 n135 p102 n179 n137 n308
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c3754 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → e102 x → (¬ e159 x) → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p135 p102 n159 n119 p109 n117 =>
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n211 : ¬ e211 x := fun p211 => c955 h p102 p211
  let n207 : ¬ e207 x := fun p207 => c954 h p102 p207
  let n118 : ¬ e118 x := fun p118 => c952 h p102 p118
  let n106 : ¬ e106 x := fun p106 => c949 h p102 p106
  let n98 : ¬ e98 x := fun p98 => c909 h p98 p102
  let n157 : ¬ e157 x := fun p157 => c3705 h p157 n119 p109 n117
  let n76 : ¬ e76 x := fun p76 => c3622 h p76 n119 p109 n117
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n237 : ¬ e237 x := fun p237 => c3616 h n79 p237 n119 p109 n117
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n108 : ¬ e108 x := fun p108 => c1038 h p108 p109
  let n107 : ¬ e107 x := fun p107 => c1028 h p107 p109
  let n105 : ¬ e105 x := fun p105 => c1017 h p105 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  let n99 : ¬ e99 x := fun p99 => c910 h p99 p109
  let n97 : ¬ e97 x := fun p97 => c905 h p97 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n48 : ¬ e48 x := fun p48 => c382 h p48 p109
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n40 : ¬ e40 x := fun p40 => c225 h p40 p109
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n208 : ¬ e208 x := fun p208 => c1401 h p135 p208
  let n212 : ¬ e212 x := fun p212 => c1403 h p135 p212
  let n220 : ¬ e220 x := fun p220 => c1407 h p135 p220
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let p153 : e153 x := Classical.byContradiction fun n153 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let p219 : e219 x := Classical.byContradiction fun n219 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  let p75 : e75 x := Classical.byContradiction fun n75 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  c688 h p75 p219

theorem c3755 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e159 x) → (¬ e119 x) → e109 x → (¬ e117 x) → False :=
  fun p102 n159 n119 p109 n117 =>
  let n157 : ¬ e157 x := fun p157 => c3705 h p157 n119 p109 n117
  let n76 : ¬ e76 x := fun p76 => c3622 h p76 n119 p109 n117
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n237 : ¬ e237 x := fun p237 => c3616 h n79 p237 n119 p109 n117
  let n70 : ¬ e70 x := fun p70 => c621 h p70 p109
  let n64 : ¬ e64 x := fun p64 => c557 h p64 p109
  let n239 : ¬ e239 x := fun p239 => c956 h p102 p239
  let n135 : ¬ e135 x := fun p135 => c3754 h p135 p102 n159 n119 p109 n117
  let n153 : ¬ e153 x := fun p153 => c3734 h p153 n135 p102 n159 n119 p109 n117
  let p137 : e137 x := Classical.byContradiction fun n137 => c3753 h n135 n137 p102 n159 n119 p109 n117
  let n73 : ¬ e73 x := fun p73 => c662 h p73 p137
  let n151 : ¬ e151 x := fun p151 => c1446 h p137 p151
  let n155 : ¬ e155 x := fun p155 => c1448 h p137 p155
  let n235 : ¬ e235 x := fun p235 => c1457 h p137 p235
  let n236 : ¬ e236 x := fun p236 => c1458 h p137 p236
  let n238 : ¬ e238 x := fun p238 => c1459 h p137 p238
  let n240 : ¬ e240 x := fun p240 => c1460 h p137 p240
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3765 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → (¬ e179 x) → (¬ e151 x) → (¬ e191 x) → (¬ e307 x) → (¬ e177 x) → (¬ e173 x) → (¬ e165 x) → (¬ e127 x) → (¬ e125 x) → (¬ e123 x) → (¬ e121 x) → (¬ e315 x) → (¬ e135 x) → (¬ e137 x) → e109 x → False :=
  fun p155 n179 n151 n191 n307 n177 n173 n165 n127 n125 n123 n121 n315 n135 n137 p109 =>
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n167 : ¬ e167 x := fun p167 => c1727 h p155 p167
  let n175 : ¬ e175 x := fun p175 => c1729 h p155 p175
  let n303 : ¬ e303 x := fun p303 => c1737 h p155 p303
  let n309 : ¬ e309 x := fun p309 => c1739 h p155 p309
  let n316 : ¬ e316 x := fun p316 => c3696 h p316 n123 n177 n137 n121 n308 n135 n173 n175 n307
  let p304 : e304 x := Classical.byContradiction fun n304 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  c3589 h p304 n309 n308 n179 n177 n175 n173 n163 n161 n137 n123 n121 n307 n135

theorem c3768 {x : ℕ → ℤ} (h : OddEvenBad x) : e238 x → (¬ e315 x) → (¬ e304 x) → (¬ e316 x) → (¬ e175 x) → (¬ e151 x) → (¬ e191 x) → (¬ e307 x) → (¬ e173 x) → (¬ e165 x) → (¬ e127 x) → (¬ e125 x) → (¬ e135 x) → e109 x → False :=
  fun p238 n315 n304 n316 n175 n151 n191 n307 n173 n165 n127 n125 n135 p109 =>
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n167 : ¬ e167 x := fun p167 => c1819 h p167 p238
  let n303 : ¬ e303 x := fun p303 => c2134 h p238 p303
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c3769 {x : ℕ → ℤ} (h : OddEvenBad x) : e236 x → (¬ e315 x) → (¬ e304 x) → (¬ e316 x) → (¬ e175 x) → (¬ e151 x) → (¬ e191 x) → (¬ e307 x) → (¬ e173 x) → (¬ e165 x) → (¬ e127 x) → (¬ e125 x) → (¬ e135 x) → e109 x → False :=
  fun p236 n315 n304 n316 n175 n151 n191 n307 n173 n165 n127 n125 n135 p109 =>
  let n308 : ¬ e308 x := fun p308 => c3067 h p109 p308
  let n189 : ¬ e189 x := fun p189 => c1045 h p109 p189
  let n167 : ¬ e167 x := fun p167 => c1818 h p167 p236
  let n303 : ¬ e303 x := fun p303 => c2125 h p236 p303
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c3782 {x : ℕ → ℤ} (h : OddEvenBad x) : e118 x → (¬ e56 x) → (¬ e54 x) → (¬ e52 x) → (¬ e75 x) → (¬ e78 x) → (¬ e76 x) → e109 x → False :=
  fun p118 n56 n54 n52 n75 n78 n76 p109 =>
  let n79 : ¬ e79 x := fun p79 => c3617 h p79 p109
  let n53 : ¬ e53 x := fun p53 => c436 h p53 p118
  let n71 : ¬ e71 x := fun p71 => c638 h p71 p118
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  c3603 h n77 n79 n76 n75 n78 n71 n56 n54 n53 n52 p109

theorem c3784 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e314 x) → (¬ e310 x) → (¬ e309 x) → (¬ e179 x) → e272 x → (¬ e157 x) → (¬ e137 x) → (¬ e159 x) → False :=
  fun p183 n314 n310 n309 n179 p272 n157 n137 n159 =>
  let n177 : ¬ e177 x := fun p177 => c1907 h p177 p272
  let n145 : ¬ e145 x := fun p145 => c1609 h p145 p272
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n197 : ¬ e197 x := fun p197 => c1973 h p183 p197
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157

theorem c3787 {x : ℕ → ℤ} (h : OddEvenBad x) : e151 x → e143 x → (¬ e135 x) → (¬ e157 x) → (¬ e159 x) → (¬ e308 x) → False :=
  fun p151 p143 n135 n157 n159 n308 =>
  let n319 : ¬ e319 x := fun p319 => c1583 h p143 p319
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let n307 : ¬ e307 x := fun p307 => c1579 h p143 p307
  let n303 : ¬ e303 x := fun p303 => c1578 h p143 p303
  let n197 : ¬ e197 x := fun p197 => c1577 h p143 p197
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n177 : ¬ e177 x := fun p177 => c1573 h p143 p177
  let n175 : ¬ e175 x := fun p175 => c1572 h p143 p175
  let n173 : ¬ e173 x := fun p173 => c1571 h p143 p173
  let n167 : ¬ e167 x := fun p167 => c1570 h p143 p167
  let n165 : ¬ e165 x := fun p165 => c1569 h p143 p165
  let n155 : ¬ e155 x := fun p155 => c1566 h p143 p155
  let n153 : ¬ e153 x := fun p153 => c1564 h p143 p153
  let n147 : ¬ e147 x := fun p147 => c1562 h p143 p147
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n137 : ¬ e137 x := fun p137 => c1443 h p137 p143
  let n127 : ¬ e127 x := fun p127 => c1279 h p127 p143
  let n125 : ¬ e125 x := fun p125 => c1250 h p125 p143
  let n123 : ¬ e123 x := fun p123 => c1217 h p123 p143
  let n121 : ¬ e121 x := fun p121 => c1196 h p121 p143
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n161 : ¬ e161 x := fun p161 => c1648 h p151 p161
  let n163 : ¬ e163 x := fun p163 => c1650 h p151 p163
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n309 : ¬ e309 x := fun p309 => c1686 h p151 p309
  let n304 : ¬ e304 x := fun p304 => c3589 h p304 n309 n308 n179 n177 n175 n173 n163 n161 n137 n123 n121 n307 n135
  let p302 : e302 x := Classical.byContradiction fun n302 => c3607 h n302 p151 n304 n309 n307 n177 n175 n173 n167 n165 n137 n135 n127 n125 n121 n123 n303 n308
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n187 : ¬ e187 x := fun p187 => c2679 h p143 p187 p302
  let n199 : ¬ e199 x := fun p199 => c3745 h p199 n145 n147 n318 n314 n306 n305 n171 n169 n155 n131 n129 n153
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c3793 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e309 x) → (¬ e179 x) → e143 x → (¬ e135 x) → (¬ e308 x) → False :=
  fun p304 n309 n179 p143 n135 n308 =>
  let n307 : ¬ e307 x := fun p307 => c1579 h p143 p307
  let n177 : ¬ e177 x := fun p177 => c1573 h p143 p177
  let n175 : ¬ e175 x := fun p175 => c1572 h p143 p175
  let n173 : ¬ e173 x := fun p173 => c1571 h p143 p173
  let n137 : ¬ e137 x := fun p137 => c1443 h p137 p143
  let n123 : ¬ e123 x := fun p123 => c1217 h p123 p143
  let n121 : ¬ e121 x := fun p121 => c1196 h p121 p143
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  c3589 h p304 n309 n308 n179 n177 n175 n173 n163 n161 n137 n123 n121 n307 n135

theorem c3798 {x : ℕ → ℤ} (h : OddEvenBad x) : e76 x → (¬ e119 x) → e109 x → False :=
  fun p76 n119 p109 =>
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  c3622 h p76 n119 p109 n117

theorem c3801 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e179 x) → e304 x → (¬ e308 x) → (¬ e121 x) → (¬ e123 x) → (¬ e175 x) → (¬ e173 x) → (¬ e309 x) → (¬ e307 x) → (¬ e161 x) → (¬ e135 x) → (¬ e137 x) → (¬ e177 x) → False :=
  fun n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177 =>
  let p163 : e163 x := Classical.byContradiction fun n163 => c3589 h p304 n309 n308 n179 n177 n175 n173 n163 n161 n137 n123 n121 n307 n135
  c1791 h p163 p304

theorem c3802 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → e43 x → (¬ e123 x) → (¬ e121 x) → (¬ e308 x) → False :=
  fun p304 p43 n123 n121 n308 =>
  let n309 : ¬ e309 x := fun p309 => c328 h p43 p309
  let n307 : ¬ e307 x := fun p307 => c327 h p43 p307
  let n177 : ¬ e177 x := fun p177 => c321 h p43 p177
  let n175 : ¬ e175 x := fun p175 => c320 h p43 p175
  let n173 : ¬ e173 x := fun p173 => c319 h p43 p173
  let n161 : ¬ e161 x := fun p161 => c316 h p43 p161
  let n137 : ¬ e137 x := fun p137 => c314 h p43 p137
  let n135 : ¬ e135 x := fun p135 => c313 h p43 p135
  let n179 : ¬ e179 x := fun p179 => c2477 h p43 p179 p304
  c3801 h n179 p304 n308 n121 n123 n175 n173 n309 n307 n161 n135 n137 n177

theorem c3805 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e309 x) → (¬ e307 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e137 x) → (¬ e135 x) → (¬ e302 x) → (¬ e123 x) → (¬ e121 x) → (¬ e308 x) → False :=
  fun p191 n309 n307 n177 n175 n173 n137 n135 n302 n123 n121 n308 =>
  let n161 : ¬ e161 x := fun p161 => c1785 h p161 p191
  let n163 : ¬ e163 x := fun p163 => c1790 h p163 p191
  let n179 : ¬ e179 x := fun p179 => c1915 h p179 p191
  let n301 : ¬ e301 x := fun p301 => c2047 h p191 p301
  let n310 : ¬ e310 x := fun p310 => c3440 h p310 p191
  c3635 h n121 n179 n163 n135 n301 n302 n310 n137 n173 n175 n177 n309 n123 n307 n308 n161

theorem c3806 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → e315 x → (¬ e39 x) → (¬ e42 x) → False :=
  fun p239 p315 n39 n42 =>
  let n120 : ¬ e120 x := fun p120 => c1190 h p120 p315
  let n119 : ¬ e119 x := fun p119 => c1167 h p119 p315
  let n103 : ¬ e103 x := fun p103 => c992 h p103 p315
  let n102 : ¬ e102 x := fun p102 => c966 h p102 p315
  let n101 : ¬ e101 x := fun p101 => c948 h p101 p315
  let n96 : ¬ e96 x := fun p96 => c904 h p96 p315
  let n95 : ¬ e95 x := fun p95 => c880 h p95 p315
  let n94 : ¬ e94 x := fun p94 => c843 h p94 p315
  let n93 : ¬ e93 x := fun p93 => c823 h p93 p315
  let n104 : ¬ e104 x := fun p104 => c1014 h p104 p239
  c3091 h p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94

theorem c3808 {x : ℕ → ℤ} (h : OddEvenBad x) : e52 x → e189 x → (¬ e151 x) → (¬ e76 x) → (¬ e153 x) → False :=
  fun p52 p189 n151 n76 n153 =>
  let n240 : ¬ e240 x := fun p240 => c2024 h p189 p240
  let n238 : ¬ e238 x := fun p238 => c2023 h p189 p238
  let n236 : ¬ e236 x := fun p236 => c2022 h p189 p236
  let n159 : ¬ e159 x := fun p159 => c1768 h p159 p189
  let n155 : ¬ e155 x := fun p155 => c1735 h p155 p189
  let n79 : ¬ e79 x := fun p79 => c739 h p79 p189
  let n73 : ¬ e73 x := fun p73 => c673 h p73 p189
  let n70 : ¬ e70 x := fun p70 => c627 h p70 p189
  let n64 : ¬ e64 x := fun p64 => c561 h p64 p189
  let n157 : ¬ e157 x := fun p157 => c427 h p52 p157
  let n235 : ¬ e235 x := fun p235 => c429 h p52 p235
  let n237 : ¬ e237 x := fun p237 => c430 h p52 p237
  let n239 : ¬ e239 x := fun p239 => c431 h p52 p239
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3810 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e235 x) → (¬ e239 x) → (¬ e157 x) → e189 x → (¬ e151 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n235 n239 n157 p189 n151 n76 n117 n153 =>
  let n240 : ¬ e240 x := fun p240 => c2024 h p189 p240
  let n238 : ¬ e238 x := fun p238 => c2023 h p189 p238
  let n236 : ¬ e236 x := fun p236 => c2022 h p189 p236
  let n159 : ¬ e159 x := fun p159 => c1768 h p159 p189
  let n155 : ¬ e155 x := fun p155 => c1735 h p155 p189
  let n119 : ¬ e119 x := fun p119 => c1162 h p119 p189
  let n109 : ¬ e109 x := fun p109 => c1045 h p109 p189
  let n79 : ¬ e79 x := fun p79 => c739 h p79 p189
  let n73 : ¬ e73 x := fun p73 => c673 h p73 p189
  let n70 : ¬ e70 x := fun p70 => c627 h p70 p189
  let n64 : ¬ e64 x := fun p64 => c561 h p64 p189
  let n237 : ¬ e237 x := fun p237 => c3592 h n109 n119 n117 n235 n236 n240 n151 n159 n155 n79 p237 n64 n239 n157 n76 n153
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3811 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e239 x) → (¬ e157 x) → e189 x → (¬ e151 x) → (¬ e137 x) → (¬ e49 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n239 n157 p189 n151 n137 n49 n76 n117 n153 n46 =>
  let n240 : ¬ e240 x := fun p240 => c2024 h p189 p240
  let n159 : ¬ e159 x := fun p159 => c1768 h p159 p189
  let n79 : ¬ e79 x := fun p79 => c739 h p79 p189
  let p235 : e235 x := Classical.byContradiction fun n235 => c3810 h n235 n239 n157 p189 n151 n76 n117 n153
  let n58 : ¬ e58 x := fun p58 => c511 h p58 p235
  let n61 : ¬ e61 x := fun p61 => c537 h p61 p235
  let n145 : ¬ e145 x := fun p145 => c1604 h p145 p235
  let n147 : ¬ e147 x := fun p147 => c1626 h p147 p235
  let n229 : ¬ e229 x := fun p229 => c2110 h p229 p235
  let n230 : ¬ e230 x := fun p230 => c2112 h p230 p235
  let n233 : ¬ e233 x := fun p233 => c2120 h p233 p235
  let n234 : ¬ e234 x := fun p234 => c2123 h p234 p235
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c3812 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e52 x) → (¬ e79 x) → (¬ e78 x) → (¬ e43 x) → (¬ e41 x) → e28 x → (¬ e76 x) → (¬ e42 x) → False :=
  fun p239 n52 n79 n78 n43 n41 p28 n76 n42 =>
  let n44 : ¬ e44 x := fun p44 => c121 h p28 p44
  let n40 : ¬ e40 x := fun p40 => c119 h p28 p40
  let n39 : ¬ e39 x := fun p39 => c118 h p28 p39
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n55 : ¬ e55 x := fun p55 => c478 h p55 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c3815 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e235 x) → (¬ e70 x) → (¬ e64 x) → (¬ e239 x) → (¬ e157 x) → e167 x → (¬ e151 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n235 n70 n64 n239 n157 p167 n151 n76 n117 n153 =>
  let n240 : ¬ e240 x := fun p240 => c1820 h p167 p240
  let n238 : ¬ e238 x := fun p238 => c1819 h p167 p238
  let n236 : ¬ e236 x := fun p236 => c1818 h p167 p236
  let n159 : ¬ e159 x := fun p159 => c1762 h p159 p167
  let n155 : ¬ e155 x := fun p155 => c1727 h p155 p167
  let n119 : ¬ e119 x := fun p119 => c1157 h p119 p167
  let n79 : ¬ e79 x := fun p79 => c734 h p79 p167
  let n73 : ¬ e73 x := fun p73 => c668 h p73 p167
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n109 : ¬ e109 x := fun p109 => c3616 h n79 p237 n119 p109 n117
  c3592 h n109 n119 n117 n235 n236 n240 n151 n159 n155 n79 p237 n64 n239 n157 n76 n153

theorem c3817 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e157 x) → e167 x → (¬ e189 x) → (¬ e151 x) → (¬ e191 x) → (¬ e316 x) → (¬ e315 x) → (¬ e153 x) → False :=
  fun p70 n157 p167 n189 n151 n191 n316 n315 n153 =>
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n159 : ¬ e159 x := fun p159 => c1762 h p159 p167
  let n155 : ¬ e155 x := fun p155 => c1727 h p155 p167
  let n193 : ¬ e193 x := fun p193 => c628 h p70 p193
  let n197 : ¬ e197 x := fun p197 => c629 h p70 p197
  let n317 : ¬ e317 x := fun p317 => c634 h p70 p317
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c3819 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → (¬ e145 x) → e64 x → (¬ e157 x) → e167 x → (¬ e189 x) → (¬ e151 x) → (¬ e191 x) → (¬ e309 x) → (¬ e316 x) → (¬ e307 x) → (¬ e177 x) → (¬ e175 x) → (¬ e173 x) → (¬ e137 x) → (¬ e315 x) → (¬ e135 x) → (¬ e308 x) → (¬ e153 x) → False :=
  fun p75 n145 p64 n157 p167 n189 n151 n191 n309 n316 n307 n177 n175 n173 n137 n315 n135 n308 n153 =>
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let n314 : ¬ e314 x := fun p314 => c1833 h p167 p314
  let n310 : ¬ e310 x := fun p310 => c1832 h p167 p310
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n179 : ¬ e179 x := fun p179 => c1812 h p167 p179
  let n159 : ¬ e159 x := fun p159 => c1762 h p159 p167
  let n155 : ¬ e155 x := fun p155 => c1727 h p155 p167
  let n147 : ¬ e147 x := fun p147 => c1622 h p147 p167
  let n143 : ¬ e143 x := fun p143 => c1570 h p143 p167
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let p193 : e193 x := Classical.byContradiction fun n193 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n187 : ¬ e187 x := fun p187 => c2012 h p187 p193
  let n312 : ¬ e312 x := fun p312 => c2060 h p193 p312
  let p313 : e313 x := Classical.byContradiction fun n313 => c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177
  c3731 h p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308

theorem c3824 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e79 x) → (¬ e43 x) → (¬ e41 x) → e28 x → (¬ e76 x) → (¬ e42 x) → False :=
  fun p239 n79 n43 n41 p28 n76 n42 =>
  let n52 : ¬ e52 x := fun p52 => c431 h p52 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  c3812 h p239 n52 n79 n78 n43 n41 p28 n76 n42

theorem c3826 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → e75 x → e64 x → (¬ e52 x) → (¬ e157 x) → (¬ e280 x) → (¬ e276 x) → (¬ e272 x) → (¬ e268 x) → (¬ e208 x) → (¬ e159 x) → (¬ e155 x) → (¬ e143 x) → (¬ e141 x) → (¬ e119 x) → (¬ e111 x) → (¬ e103 x) → (¬ e101 x) → (¬ e95 x) → (¬ e93 x) → (¬ e79 x) → (¬ e115 x) → (¬ e151 x) → (¬ e135 x) → (¬ e43 x) → (¬ e40 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p311 p75 p64 n52 n157 n280 n276 n272 n268 n208 n159 n155 n143 n141 n119 n111 n103 n101 n95 n93 n79 n115 n151 n135 n43 n40 n76 n117 n153 =>
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n219 : ¬ e219 x := fun p219 => c688 h p75 p219
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n278 : ¬ e278 x := fun p278 => c2172 h p278 p311
  let p267 : e267 x := Classical.byContradiction fun n267 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n207 : ¬ e207 x := fun p207 => c2091 h p207 p267
  let n211 : ¬ e211 x := fun p211 => c2097 h p211 p267
  let n212 : ¬ e212 x := fun p212 => c2099 h p212 p267
  let n220 : ¬ e220 x := fun p220 => c1099 h p113 p220
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3827 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → e64 x → (¬ e52 x) → (¬ e157 x) → (¬ e312 x) → (¬ e280 x) → (¬ e276 x) → (¬ e272 x) → (¬ e268 x) → (¬ e208 x) → (¬ e199 x) → (¬ e181 x) → (¬ e159 x) → (¬ e155 x) → (¬ e143 x) → (¬ e141 x) → (¬ e119 x) → (¬ e111 x) → (¬ e103 x) → (¬ e101 x) → (¬ e95 x) → (¬ e93 x) → (¬ e79 x) → (¬ e189 x) → (¬ e115 x) → (¬ e151 x) → (¬ e191 x) → (¬ e316 x) → (¬ e307 x) → (¬ e175 x) → (¬ e173 x) → (¬ e315 x) → (¬ e135 x) → (¬ e43 x) → (¬ e40 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p75 p64 n52 n157 n312 n280 n276 n272 n268 n208 n199 n181 n159 n155 n143 n141 n119 n111 n103 n101 n95 n93 n79 n189 n115 n151 n191 n316 n307 n175 n173 n315 n135 n43 n40 n308 n76 n117 n153 =>
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n311 : ¬ e311 x := fun p311 => c3826 h p311 p75 p64 n52 n157 n280 n276 n272 n268 n208 n159 n155 n143 n141 n119 n111 n103 n101 n95 n93 n79 n115 n151 n135 n43 n40 n76 n117 n153
  let p183 : e183 x := Classical.byContradiction fun n183 => c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n318 : ¬ e318 x := fun p318 => c1991 h p183 p318
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c3828 {x : ℕ → ℤ} (h : OddEvenBad x) : e278 x → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → e165 x → (¬ e307 x) → (¬ e175 x) → (¬ e173 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun p278 n319 n197 n157 p165 n307 n175 n173 n135 n308 =>
  let n312 : ¬ e312 x := fun p312 => c1809 h p165 p312
  let n199 : ¬ e199 x := fun p199 => c1798 h p165 p199
  let n181 : ¬ e181 x := fun p181 => c1796 h p165 p181
  let n159 : ¬ e159 x := fun p159 => c1761 h p159 p165
  let n143 : ¬ e143 x := fun p143 => c1569 h p143 p165
  let n141 : ¬ e141 x := fun p141 => c1520 h p141 p165
  let n183 : ¬ e183 x := fun p183 => c1981 h p183 p278
  let n311 : ¬ e311 x := fun p311 => c2172 h p278 p311
  c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199

theorem c3829 {x : ℕ → ℤ} (h : OddEvenBad x) : e154 x → (¬ e278 x) → e64 x → (¬ e157 x) → (¬ e280 x) → (¬ e276 x) → (¬ e159 x) → (¬ e155 x) → (¬ e119 x) → (¬ e111 x) → (¬ e115 x) → (¬ e151 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p154 n278 p64 n157 n280 n276 n159 n155 n119 n111 n115 n151 n117 n153 =>
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n113 : ¬ e113 x := fun p113 => c1091 h p113 p154
  let n277 : ¬ e277 x := fun p277 => c1723 h p154 p277
  let n279 : ¬ e279 x := fun p279 => c1724 h p154 p279
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3830 {x : ℕ → ℤ} (h : OddEvenBad x) : e158 x → (¬ e75 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e79 x) → (¬ e43 x) → (¬ e41 x) → e28 x → (¬ e76 x) → (¬ e42 x) → False :=
  fun p158 n75 n80 n78 n56 n55 n54 n52 n79 n43 n41 p28 n76 n42 =>
  let n44 : ¬ e44 x := fun p44 => c121 h p28 p44
  let n40 : ¬ e40 x := fun p40 => c119 h p28 p40
  let n39 : ¬ e39 x := fun p39 => c118 h p28 p39
  let n53 : ¬ e53 x := fun p53 => c437 h p53 p158
  let n77 : ¬ e77 x := fun p77 => c705 h p77 p158
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c3832 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e235 x) → (¬ e70 x) → (¬ e64 x) → (¬ e157 x) → (¬ e239 x) → (¬ e240 x) → (¬ e238 x) → (¬ e236 x) → (¬ e159 x) → (¬ e155 x) → (¬ e119 x) → (¬ e79 x) → (¬ e73 x) → (¬ e151 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153 =>
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n109 : ¬ e109 x := fun p109 => c3616 h n79 p237 n119 p109 n117
  c3592 h n109 n119 n117 n235 n236 n240 n151 n159 n155 n79 p237 n64 n239 n157 n76 n153

theorem c3833 {x : ℕ → ℤ} (h : OddEvenBad x) : e235 x → (¬ e157 x) → (¬ e239 x) → (¬ e240 x) → (¬ e159 x) → (¬ e79 x) → (¬ e137 x) → (¬ e49 x) → (¬ e76 x) → (¬ e46 x) → False :=
  fun p235 n157 n239 n240 n159 n79 n137 n49 n76 n46 =>
  let n58 : ¬ e58 x := fun p58 => c511 h p58 p235
  let n61 : ¬ e61 x := fun p61 => c537 h p61 p235
  let n145 : ¬ e145 x := fun p145 => c1604 h p145 p235
  let n147 : ¬ e147 x := fun p147 => c1626 h p147 p235
  let n229 : ¬ e229 x := fun p229 => c2110 h p229 p235
  let n230 : ¬ e230 x := fun p230 => c2112 h p230 p235
  let n233 : ¬ e233 x := fun p233 => c2120 h p233 p235
  let n234 : ¬ e234 x := fun p234 => c2123 h p234 p235
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c3834 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e157 x) → e165 x → (¬ e115 x) → (¬ e151 x) → (¬ e307 x) → (¬ e175 x) → (¬ e173 x) → (¬ e135 x) → (¬ e308 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p70 n157 p165 n115 n151 n307 n175 n173 n135 n308 n117 n153 =>
  let n280 : ¬ e280 x := fun p280 => c1807 h p165 p280
  let n276 : ¬ e276 x := fun p276 => c1806 h p165 p276
  let n159 : ¬ e159 x := fun p159 => c1761 h p159 p165
  let n155 : ¬ e155 x := fun p155 => c1726 h p155 p165
  let n119 : ¬ e119 x := fun p119 => c1156 h p119 p165
  let n111 : ¬ e111 x := fun p111 => c1060 h p111 p165
  let n109 : ¬ e109 x := fun p109 => c621 h p70 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n197 : ¬ e197 x := fun p197 => c629 h p70 p197
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  let p278 : e278 x := Classical.byContradiction fun n278 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  c3828 h p278 n319 n197 n157 p165 n307 n175 n173 n135 n308

theorem c3841 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e157 x) → e127 x → (¬ e117 x) → (¬ e153 x) → False :=
  fun p70 n157 p127 n117 n153 =>
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n159 : ¬ e159 x := fun p159 => c1285 h p127 p159
  let n155 : ¬ e155 x := fun p155 => c1283 h p127 p155
  let n151 : ¬ e151 x := fun p151 => c1281 h p127 p151
  let n119 : ¬ e119 x := fun p119 => c1149 h p119 p127
  let n115 : ¬ e115 x := fun p115 => c1114 h p115 p127
  let n111 : ¬ e111 x := fun p111 => c1049 h p111 p127
  let n109 : ¬ e109 x := fun p109 => c621 h p70 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3845 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → e125 x → (¬ e157 x) → (¬ e115 x) → (¬ e151 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p70 p125 n157 n115 n151 n117 n153 =>
  let n280 : ¬ e280 x := fun p280 => c1269 h p125 p280
  let n278 : ¬ e278 x := fun p278 => c1268 h p125 p278
  let n276 : ¬ e276 x := fun p276 => c1267 h p125 p276
  let n159 : ¬ e159 x := fun p159 => c1255 h p125 p159
  let n155 : ¬ e155 x := fun p155 => c1253 h p125 p155
  let n119 : ¬ e119 x := fun p119 => c1148 h p119 p125
  let n111 : ¬ e111 x := fun p111 => c1048 h p111 p125
  let n109 : ¬ e109 x := fun p109 => c621 h p70 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3847 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → e64 x → (¬ e280 x) → (¬ e278 x) → (¬ e199 x) → (¬ e195 x) → (¬ e159 x) → (¬ e155 x) → (¬ e119 x) → (¬ e111 x) → (¬ e276 x) → (¬ e318 x) → (¬ e191 x) → (¬ e316 x) → (¬ e157 x) → (¬ e189 x) → (¬ e115 x) → (¬ e151 x) → (¬ e315 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p75 p64 n280 n278 n199 n195 n159 n155 n119 n111 n276 n318 n191 n316 n157 n189 n115 n151 n315 n117 n153 =>
  let n275 : ¬ e275 x := fun p275 => c563 h p64 p275
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let p193 : e193 x := Classical.byContradiction fun n193 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  c1095 h p113 p193

theorem c3849 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e280 x) → (¬ e278 x) → (¬ e159 x) → (¬ e155 x) → (¬ e119 x) → (¬ e111 x) → (¬ e276 x) → (¬ e157 x) → (¬ e115 x) → (¬ e151 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153 =>
  let n109 : ¬ e109 x := fun p109 => c621 h p70 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3852 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → (¬ e199 x) → (¬ e318 x) → (¬ e312 x) → e64 x → (¬ e316 x) → (¬ e280 x) → (¬ e278 x) → (¬ e276 x) → (¬ e272 x) → (¬ e268 x) → (¬ e208 x) → (¬ e191 x) → (¬ e159 x) → (¬ e155 x) → (¬ e143 x) → (¬ e141 x) → (¬ e119 x) → (¬ e111 x) → (¬ e103 x) → (¬ e101 x) → (¬ e95 x) → (¬ e93 x) → (¬ e79 x) → (¬ e157 x) → (¬ e189 x) → (¬ e115 x) → (¬ e151 x) → (¬ e307 x) → (¬ e175 x) → (¬ e173 x) → (¬ e315 x) → (¬ e135 x) → (¬ e43 x) → (¬ e40 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p75 n199 n318 n312 p64 n316 n280 n278 n276 n272 n268 n208 n191 n159 n155 n143 n141 n119 n111 n103 n101 n95 n93 n79 n157 n189 n115 n151 n307 n175 n173 n315 n135 n43 n40 n308 n76 n117 n153 =>
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let p195 : e195 x := Classical.byContradiction fun n195 => c3847 h p75 p64 n280 n278 n199 n195 n159 n155 n119 n111 n276 n318 n191 n316 n157 n189 n115 n151 n315 n117 n153
  let p181 : e181 x := Classical.byContradiction fun n181 => c3827 h p75 p64 n52 n157 n312 n280 n276 n272 n268 n208 n199 n181 n159 n155 n143 n141 n119 n111 n103 n101 n95 n93 n79 n189 n115 n151 n191 n316 n307 n175 n173 n315 n135 n43 n40 n308 n76 n117 n153
  c1940 h p181 p195

theorem c3853 {x : ℕ → ℤ} (h : OddEvenBad x) : e53 x → (¬ e102 x) → (¬ e75 x) → (¬ e78 x) → (¬ e54 x) → (¬ e120 x) → (¬ e119 x) → (¬ e104 x) → (¬ e103 x) → (¬ e101 x) → (¬ e96 x) → (¬ e95 x) → (¬ e93 x) → (¬ e39 x) → (¬ e117 x) → (¬ e42 x) → False :=
  fun p53 n102 n75 n78 n54 n120 n119 n104 n103 n101 n96 n95 n93 n39 n117 n42 =>
  let n94 : ¬ e94 x := fun p94 => c434 h p53 p94
  let n118 : ¬ e118 x := fun p118 => c436 h p53 p118
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c3854 {x : ℕ → ℤ} (h : OddEvenBad x) : e142 x → (¬ e52 x) → (¬ e239 x) → (¬ e240 x) → (¬ e232 x) → (¬ e228 x) → (¬ e159 x) → (¬ e143 x) → (¬ e141 x) → (¬ e79 x) → (¬ e55 x) → (¬ e157 x) → (¬ e135 x) → (¬ e43 x) → (¬ e40 x) → (¬ e76 x) → False :=
  fun p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76 =>
  let n227 : ¬ e227 x := fun p227 => c1556 h p142 p227
  let n231 : ¬ e231 x := fun p231 => c1557 h p142 p231
  c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227

theorem c3855 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e80 x) → (¬ e78 x) → (¬ e56 x) → (¬ e54 x) → (¬ e52 x) → (¬ e240 x) → (¬ e232 x) → (¬ e228 x) → (¬ e160 x) → (¬ e159 x) → (¬ e144 x) → (¬ e143 x) → (¬ e141 x) → (¬ e136 x) → (¬ e79 x) → (¬ e55 x) → (¬ e157 x) → (¬ e135 x) → (¬ e43 x) → (¬ e41 x) → e28 x → (¬ e76 x) → (¬ e42 x) → False :=
  fun n75 n80 n78 n56 n54 n52 n240 n232 n228 n160 n159 n144 n143 n141 n136 n79 n55 n157 n135 n43 n41 p28 n76 n42 =>
  let n40 : ¬ e40 x := fun p40 => c119 h p28 p40
  let n239 : ¬ e239 x := fun p239 => c3824 h p239 n79 n43 n41 p28 n76 n42
  let n142 : ¬ e142 x := fun p142 => c3854 h p142 n52 n239 n240 n232 n228 n159 n143 n141 n79 n55 n157 n135 n43 n40 n76
  let n44 : ¬ e44 x := fun p44 => c121 h p28 p44
  let n39 : ¬ e39 x := fun p39 => c118 h p28 p39
  let n158 : ¬ e158 x := fun p158 => c3830 h p158 n75 n80 n78 n56 n55 n54 n52 n79 n43 n41 p28 n76 n42
  let p134 : e134 x := Classical.byContradiction fun n134 => c3624 h n144 n142 n159 n158 n135 n39 n160 n143 n54 n134 n141 n157 n42 n78 n136 n75
  let n227 : ¬ e227 x := fun p227 => c1370 h p134 p227
  let p231 : e231 x := Classical.byContradiction fun n231 => c3627 h n143 n228 n79 n157 n231 n135 n232 n240 n239 n43 n141 n76 n52 n55 n40 n159 n227
  let n53 : ¬ e53 x := fun p53 => c439 h p53 p231
  let n77 : ¬ e77 x := fun p77 => c2606 h p77 p134 p231
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c3860 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → (¬ e157 x) → (¬ e239 x) → (¬ e240 x) → (¬ e234 x) → (¬ e233 x) → (¬ e230 x) → (¬ e229 x) → (¬ e159 x) → (¬ e147 x) → (¬ e145 x) → (¬ e79 x) → (¬ e137 x) → (¬ e49 x) → (¬ e76 x) → (¬ e46 x) → False :=
  fun p64 n157 n239 n240 n234 n233 n230 n229 n159 n147 n145 n79 n137 n49 n76 n46 =>
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n61 : ¬ e61 x := fun p61 => c526 h p61 p64
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c3861 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e239 x) → (¬ e240 x) → (¬ e238 x) → (¬ e236 x) → (¬ e234 x) → (¬ e233 x) → (¬ e230 x) → (¬ e229 x) → (¬ e159 x) → (¬ e155 x) → (¬ e151 x) → (¬ e147 x) → (¬ e145 x) → (¬ e119 x) → (¬ e79 x) → (¬ e73 x) → (¬ e137 x) → (¬ e49 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun n157 n239 n240 n238 n236 n234 n233 n230 n229 n159 n155 n151 n147 n145 n119 n79 n73 n137 n49 n76 n117 n153 n46 =>
  let n235 : ¬ e235 x := fun p235 => c3833 h p235 n157 n239 n240 n159 n79 n137 n49 n76 n46
  let n64 : ¬ e64 x := fun p64 => c3860 h p64 n157 n239 n240 n234 n233 n230 n229 n159 n147 n145 n79 n137 n49 n76 n46
  let p70 : e70 x := Classical.byContradiction fun n70 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  let n58 : ¬ e58 x := fun p58 => c502 h p58 p70
  let n61 : ¬ e61 x := fun p61 => c527 h p61 p70
  c3629 h n234 n229 n76 n239 n137 n58 n230 n49 n240 n61 n46 n233 n79 n157 n145 n159 n147

theorem c3863 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → e64 x → (¬ e157 x) → (¬ e189 x) → (¬ e318 x) → (¬ e316 x) → (¬ e300 x) → (¬ e291 x) → (¬ e288 x) → (¬ e272 x) → (¬ e271 x) → (¬ e268 x) → (¬ e267 x) → (¬ e199 x) → (¬ e195 x) → (¬ e191 x) → (¬ e183 x) → (¬ e181 x) → (¬ e159 x) → (¬ e155 x) → (¬ e151 x) → (¬ e143 x) → (¬ e141 x) → (¬ e119 x) → (¬ e103 x) → (¬ e101 x) → (¬ e95 x) → (¬ e93 x) → (¬ e175 x) → (¬ e173 x) → (¬ e315 x) → (¬ e135 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p75 p64 n157 n189 n318 n316 n300 n291 n288 n272 n271 n268 n267 n199 n195 n191 n183 n181 n159 n155 n151 n143 n141 n119 n103 n101 n95 n93 n175 n173 n315 n135 n117 n153 =>
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n299 : ¬ e299 x := fun p299 => c692 h p75 p299
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let p193 : e193 x := Classical.byContradiction fun n193 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let p280 : e280 x := Classical.byContradiction fun n280 => c3632 h n272 n268 n119 n157 n279 n143 n267 n101 n271 n280 n141 n117 n135 n95 n103 n159 n93
  let n292 : ¬ e292 x := fun p292 => c2058 h p193 p292
  let n287 : ¬ e287 x := fun p287 => c2173 h p280 p287
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c3882 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → (¬ e318 x) → (¬ e316 x) → (¬ e191 x) → e70 x → (¬ e155 x) → (¬ e159 x) → (¬ e189 x) → (¬ e151 x) → (¬ e315 x) → (¬ e157 x) → (¬ e153 x) → False :=
  fun p179 n318 n316 n191 p70 n155 n159 n189 n151 n315 n157 n153 =>
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  let n317 : ¬ e317 x := fun p317 => c634 h p70 p317
  let n197 : ¬ e197 x := fun p197 => c629 h p70 p197
  let n193 : ¬ e193 x := fun p193 => c628 h p70 p193
  let n195 : ¬ e195 x := fun p195 => c1917 h p179 p195
  let n199 : ¬ e199 x := fun p199 => c1919 h p179 p199
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c3883 {x : ℕ → ℤ} (h : OddEvenBad x) : e177 x → (¬ e111 x) → (¬ e276 x) → e70 x → (¬ e115 x) → (¬ e119 x) → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → (¬ e157 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p177 n111 n276 p70 n115 n119 n155 n159 n151 n157 n117 n153 =>
  let n278 : ¬ e278 x := fun p278 => c1909 h p177 p278
  let n280 : ¬ e280 x := fun p280 => c1910 h p177 p280
  c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153

theorem c3899 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e294 x) → (¬ e290 x) → (¬ e99 x) → (¬ e97 x) → (¬ e107 x) → (¬ e105 x) → (¬ e299 x) → (¬ e197 x) → (¬ e185 x) → (¬ e300 x) → (¬ e289 x) → (¬ e199 x) → (¬ e179 x) → (¬ e177 x) → (¬ e119 x) → (¬ e117 x) → False :=
  fun p183 n294 n290 n99 n97 n107 n105 n299 n197 n185 n300 n289 n199 n179 n177 n119 n117 =>
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n293 : ¬ e293 x := fun p293 => c1982 h p183 p293
  c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300

theorem c3902 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e64 x) → (¬ e119 x) → (¬ e115 x) → (¬ e235 x) → (¬ e240 x) → (¬ e159 x) → (¬ e239 x) → (¬ e79 x) → (¬ e155 x) → (¬ e151 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p191 n64 n119 n115 n235 n240 n159 n239 n79 n155 n151 n157 n76 n117 n153 =>
  let n73 : ¬ e73 x := fun p73 => c674 h p73 p191
  let n111 : ¬ e111 x := fun p111 => c1067 h p111 p191
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n238 : ¬ e238 x := fun p238 => c2036 h p191 p238
  let n276 : ¬ e276 x := fun p276 => c2041 h p191 p276
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  let n280 : ¬ e280 x := fun p280 => c2043 h p191 p280
  let p70 : e70 x := Classical.byContradiction fun n70 => c3832 h n235 n70 n64 n157 n239 n240 n238 n236 n159 n155 n119 n79 n73 n151 n76 n117 n153
  c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153

theorem c3907 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → (¬ e189 x) → (¬ e151 x) → (¬ e175 x) → (¬ e127 x) → (¬ e316 x) → (¬ e304 x) → (¬ e315 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → False :=
  fun p159 n189 n151 n175 n127 n316 n304 n315 n135 n303 n308 =>
  let n125 : ¬ e125 x := fun p125 => c1255 h p125 p159
  let n165 : ¬ e165 x := fun p165 => c1761 h p159 p165
  let n167 : ¬ e167 x := fun p167 => c1762 h p159 p167
  let n173 : ¬ e173 x := fun p173 => c1763 h p159 p173
  let n191 : ¬ e191 x := fun p191 => c1769 h p159 p191
  let n307 : ¬ e307 x := fun p307 => c1771 h p159 p307
  c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167

theorem c3913 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e199 x) → (¬ e75 x) → (¬ e60 x) → (¬ e57 x) → (¬ e48 x) → (¬ e45 x) → (¬ e180 x) → (¬ e179 x) → (¬ e178 x) → (¬ e177 x) → (¬ e159 x) → (¬ e78 x) → (¬ e309 x) → (¬ e137 x) → e302 x → (¬ e157 x) → False :=
  fun p183 n199 n75 n60 n57 n48 n45 n180 n179 n178 n177 n159 n78 n309 n137 p302 n157 =>
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n186 : ¬ e186 x := fun p186 => c1968 h p183 p186
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n188 : ¬ e188 x := fun p188 => c1970 h p183 p188
  let n197 : ¬ e197 x := fun p197 => c1973 h p183 p197
  let n200 : ¬ e200 x := fun p200 => c1975 h p183 p200
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let p198 : e198 x := Classical.byContradiction fun n198 => c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200
  c1602 h p145 p198

theorem c3914 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e319 x) → (¬ e181 x) → (¬ e197 x) → (¬ e183 x) → (¬ e199 x) → (¬ e141 x) → e151 x → (¬ e175 x) → (¬ e309 x) → (¬ e137 x) → e302 x → (¬ e157 x) → (¬ e135 x) → (¬ e308 x) → False :=
  fun n319 n181 n197 n183 n199 n141 p151 n175 n309 n137 p302 n157 n135 n308 =>
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n143 : ¬ e143 x := fun p143 => c3787 h p151 p143 n135 n157 n159 n308
  let n307 : ¬ e307 x := fun p307 => c1685 h p151 p307
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n313 : ¬ e313 x := fun p313 => c3731 h p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308
  let p311 : e311 x := Classical.byContradiction fun n311 => c3637 h n311 n143 n319 n307 n175 n308 n312 n173 n181 n159 n141 n157 n197 n183 n135 n199
  let n147 : ¬ e147 x := fun p147 => c1628 h p147 p311
  let n187 : ¬ e187 x := fun p187 => c2017 h p187 p311
  let n145 : ¬ e145 x := fun p145 => c2690 h p145 p302 p311
  let n185 : ¬ e185 x := fun p185 => c2695 h p151 p185 p311
  c3638 h n313 n187 n309 n145 n314 n310 n199 n157 n147 n319 n159 n179 n197 n185 n137 n177

theorem c3915 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e181 x) → (¬ e197 x) → (¬ e183 x) → (¬ e199 x) → (¬ e141 x) → e151 x → (¬ e175 x) → (¬ e309 x) → (¬ e127 x) → (¬ e137 x) → e302 x → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e153 x) → False :=
  fun n181 n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153 =>
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n143 : ¬ e143 x := fun p143 => c3787 h p151 p143 n135 n157 n159 n308
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let p319 : e319 x := Classical.byContradiction fun n319 => c3914 h n319 n181 n197 n183 n199 n141 p151 n175 n309 n137 p302 n157 n135 n308
  let n147 : ¬ e147 x := fun p147 => c1630 h p147 p319
  let n193 : ¬ e193 x := fun p193 => c2062 h p193 p319
  let n195 : ¬ e195 x := fun p195 => c2073 h p195 p319
  let n317 : ¬ e317 x := fun p317 => c2255 h p317 p319
  let p145 : e145 x := Classical.byContradiction fun n145 => c3747 h p319 n143 n145 n147 n318 n314 n312 n306 n304 p151 n153 n125 n165 n303
  let p311 : e311 x := Classical.byContradiction fun n311 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  c2690 h p145 p302 p311

theorem c3916 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e197 x) → (¬ e183 x) → (¬ e199 x) → (¬ e141 x) → e151 x → (¬ e175 x) → (¬ e309 x) → (¬ e127 x) → (¬ e137 x) → e302 x → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e153 x) → False :=
  fun n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153 =>
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let p181 : e181 x := Classical.byContradiction fun n181 => c3915 h n181 n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let n147 : ¬ e147 x := fun p147 => c1623 h p147 p181
  let n313 : ¬ e313 x := fun p313 => c1953 h p181 p313
  let n319 : ¬ e319 x := fun p319 => c1957 h p181 p319
  let n145 : ¬ e145 x := fun p145 => c2684 h p145 p181 p302
  c3742 h p181 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157

theorem c3917 {x : ℕ → ℤ} (h : OddEvenBad x) : e317 x → (¬ e294 x) → (¬ e292 x) → (¬ e181 x) → (¬ e107 x) → (¬ e103 x) → (¬ e101 x) → (¬ e183 x) → e151 x → (¬ e83 x) → (¬ e282 x) → (¬ e81 x) → False :=
  fun p317 n294 n292 n181 n107 n103 n101 n183 p151 n83 n282 n81 =>
  let n281 : ¬ e281 x := fun p281 => c1678 h p151 p281
  let n163 : ¬ e163 x := fun p163 => c1650 h p151 p163
  let n161 : ¬ e161 x := fun p161 => c1648 h p151 p161
  let n105 : ¬ e105 x := fun p105 => c1024 h p105 p317
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  let n291 : ¬ e291 x := fun p291 => c2197 h p291 p317
  let n293 : ¬ e293 x := fun p293 => c2202 h p293 p317
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c3919 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → (¬ e143 x) → (¬ e141 x) → (¬ e167 x) → (¬ e165 x) → (¬ e155 x) → (¬ e125 x) → (¬ e127 x) → e302 x → (¬ e303 x) → (¬ e153 x) → False :=
  fun p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153 =>
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n181 : ¬ e181 x := fun p181 => c1942 h p181 p199
  let n183 : ¬ e183 x := fun p183 => c1974 h p183 p199
  let n193 : ¬ e193 x := fun p193 => c2056 h p193 p199
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let n311 : ¬ e311 x := fun p311 => c2084 h p199 p311
  let n317 : ¬ e317 x := fun p317 => c2086 h p199 p317
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c3921 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → (¬ e141 x) → (¬ e250 x) → e151 x → (¬ e175 x) → (¬ e309 x) → (¬ e127 x) → (¬ e49 x) → (¬ e137 x) → e302 x → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e76 x) → (¬ e153 x) → (¬ e46 x) → False :=
  fun p75 n141 n250 p151 n175 n309 n127 n49 n137 p302 n157 n135 n303 n308 n76 n153 n46 =>
  let n125 : ¬ e125 x := fun p125 => c1251 h p125 p151
  let n155 : ¬ e155 x := fun p155 => c1644 h p151 p155
  let n165 : ¬ e165 x := fun p165 => c1651 h p151 p165
  let n167 : ¬ e167 x := fun p167 => c1652 h p151 p167
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n143 : ¬ e143 x := fun p143 => c3787 h p151 p143 n135 n157 n159 n308
  let n199 : ¬ e199 x := fun p199 => c3919 h p199 n143 n141 n167 n165 n155 n125 n127 p302 n303 n153
  let n307 : ¬ e307 x := fun p307 => c1685 h p151 p307
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n173 : ¬ e173 x := fun p173 => c1655 h p151 p173
  let n79 : ¬ e79 x := fun p79 => c732 h p79 p151
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n259 : ¬ e259 x := fun p259 => c690 h p75 p259
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let p183 : e183 x := Classical.byContradiction fun n183 => c3916 h n197 n183 n199 n141 p151 n175 n309 n127 n137 p302 n157 n135 n303 n308 n153
  let n313 : ¬ e313 x := fun p313 => c3731 h p313 n319 n197 n312 n143 n199 n173 n175 n135 n307 n159 n157 n308
  let n61 : ¬ e61 x := fun p61 => c535 h p61 p183
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let n58 : ¬ e58 x := fun p58 => c506 h p58 p145
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260

theorem c3922 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e199 x) → (¬ e250 x) → (¬ e249 x) → (¬ e179 x) → (¬ e177 x) → (¬ e159 x) → (¬ e79 x) → (¬ e309 x) → (¬ e49 x) → (¬ e137 x) → e302 x → (¬ e157 x) → (¬ e76 x) → (¬ e46 x) → False :=
  fun p183 n199 n250 n249 n179 n177 n159 n79 n309 n49 n137 p302 n157 n76 n46 =>
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n61 : ¬ e61 x := fun p61 => c535 h p61 p183
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n197 : ¬ e197 x := fun p197 => c1973 h p183 p197
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let n58 : ¬ e58 x := fun p58 => c506 h p58 p145
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n259 : ¬ e259 x := fun p259 => c1608 h p145 p259
  c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260

theorem c3925 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → (¬ e199 x) → (¬ e256 x) → (¬ e296 x) → (¬ e295 x) → (¬ e255 x) → (¬ e191 x) → (¬ e189 x) → (¬ e179 x) → (¬ e177 x) → (¬ e159 x) → (¬ e119 x) → (¬ e115 x) → (¬ e111 x) → (¬ e79 x) → (¬ e73 x) → (¬ e309 x) → (¬ e109 x) → (¬ e64 x) → (¬ e137 x) → e302 x → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun p183 n199 n256 n296 n295 n255 n191 n189 n179 n177 n159 n119 n115 n111 n79 n73 n309 n109 n64 n137 p302 n157 n76 n117 =>
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n197 : ¬ e197 x := fun p197 => c1973 h p183 p197
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n299 : ¬ e299 x := fun p299 => c1986 h p183 p299
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let p145 : e145 x := Classical.byContradiction fun n145 => c3741 h p183 n313 n319 n199 n197 n145 n147 n314 n310 n179 n177 n137 n309 n159 n157
  let p113 : e113 x := Classical.byContradiction fun n113 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  let n259 : ¬ e259 x := fun p259 => c1608 h p145 p259
  let n70 : ¬ e70 x := fun p70 => c622 h p70 p113
  c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73

theorem c3930 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e307 x) → (¬ e167 x) → (¬ e165 x) → (¬ e191 x) → (¬ e125 x) → (¬ e155 x) → (¬ e239 x) → (¬ e79 x) → (¬ e127 x) → (¬ e159 x) → (¬ e175 x) → (¬ e151 x) → (¬ e309 x) → (¬ e235 x) → (¬ e109 x) → (¬ e64 x) → (¬ e316 x) → (¬ e304 x) → (¬ e315 x) → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n307 n167 n165 n191 n125 n155 n239 n79 n127 n159 n175 n151 n309 n235 n109 n64 n316 n304 n315 n157 n135 n303 n308 n76 n117 n153 =>
  let n189 : ¬ e189 x := fun p189 => c3810 h n235 n239 n157 p189 n151 n76 n117 n153
  let n115 : ¬ e115 x := fun p115 => c3565 h n308 n307 n309 n303 n315 p115 n135 n151
  let p173 : e173 x := Classical.byContradiction fun n173 => c3636 h n304 n316 n135 n125 n315 n151 n173 n189 n127 n191 n165 n175 n308 n303 n307 n167
  let n73 : ¬ e73 x := fun p73 => c669 h p73 p173
  let n111 : ¬ e111 x := fun p111 => c1063 h p111 p173
  let n119 : ¬ e119 x := fun p119 => c1158 h p119 p173
  let n236 : ¬ e236 x := fun p236 => c1853 h p173 p236
  let n238 : ¬ e238 x := fun p238 => c1854 h p173 p238
  let n240 : ¬ e240 x := fun p240 => c1855 h p173 p240
  let n276 : ¬ e276 x := fun p276 => c1861 h p173 p276
  let n278 : ¬ e278 x := fun p278 => c1862 h p173 p278
  let n280 : ¬ e280 x := fun p280 => c1863 h p173 p280
  let n237 : ¬ e237 x := fun p237 => c3592 h n109 n119 n117 n235 n236 n240 n151 n159 n155 n79 p237 n64 n239 n157 n76 n153
  let p70 : e70 x := Classical.byContradiction fun n70 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  c3849 h p70 n280 n278 n159 n155 n119 n111 n276 n157 n115 n151 n117 n153

theorem c3931 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e195 x) → (¬ e191 x) → (¬ e197 x) → (¬ e155 x) → (¬ e189 x) → (¬ e199 x) → (¬ e159 x) → (¬ e151 x) → (¬ e318 x) → (¬ e316 x) → (¬ e315 x) → (¬ e157 x) → (¬ e153 x) → False :=
  fun p70 n195 n191 n197 n155 n189 n199 n159 n151 n318 n316 n315 n157 n153 =>
  let n193 : ¬ e193 x := fun p193 => c628 h p70 p193
  let n317 : ¬ e317 x := fun p317 => c634 h p70 p317
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c3932 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e70 x) → (¬ e165 x) → (¬ e191 x) → (¬ e125 x) → (¬ e155 x) → (¬ e239 x) → (¬ e79 x) → (¬ e127 x) → (¬ e159 x) → (¬ e175 x) → (¬ e151 x) → (¬ e309 x) → (¬ e235 x) → (¬ e109 x) → (¬ e64 x) → (¬ e316 x) → (¬ e304 x) → (¬ e315 x) → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun n70 n165 n191 n125 n155 n239 n79 n127 n159 n175 n151 n309 n235 n109 n64 n316 n304 n315 n157 n135 n303 n308 n76 n117 n153 =>
  let n167 : ¬ e167 x := fun p167 => c3815 h n235 n70 n64 n239 n157 p167 n151 n76 n117 n153
  let p307 : e307 x := Classical.byContradiction fun n307 => c3930 h n307 n167 n165 n191 n125 n155 n239 n79 n127 n159 n175 n151 n309 n235 n109 n64 n316 n304 n315 n157 n135 n303 n308 n76 n117 n153
  let n73 : ¬ e73 x := fun p73 => c676 h p73 p307
  let n119 : ¬ e119 x := fun p119 => c1165 h p119 p307
  let n236 : ¬ e236 x := fun p236 => c2126 h p236 p307
  let n238 : ¬ e238 x := fun p238 => c2135 h p238 p307
  let n240 : ¬ e240 x := fun p240 => c2138 h p240 p307
  let n237 : ¬ e237 x := fun p237 => c3579 h p307 n135 n119 n117 n159 p237 n157
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3935 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e155 x) → (¬ e239 x) → (¬ e79 x) → (¬ e159 x) → (¬ e151 x) → (¬ e235 x) → (¬ e64 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p191 n155 n239 n79 n159 n151 n235 n64 n157 n76 n117 n153 =>
  let n115 : ¬ e115 x := fun p115 => c1130 h p115 p191
  let n119 : ¬ e119 x := fun p119 => c1163 h p119 p191
  let n240 : ¬ e240 x := fun p240 => c2037 h p191 p240
  c3902 h p191 n64 n119 n115 n235 n240 n159 n239 n79 n155 n151 n157 n76 n117 n153

theorem c3936 {x : ℕ → ℤ} (h : OddEvenBad x) : e125 x → (¬ e155 x) → (¬ e239 x) → (¬ e79 x) → (¬ e159 x) → (¬ e151 x) → (¬ e235 x) → (¬ e109 x) → (¬ e64 x) → (¬ e157 x) → (¬ e76 x) → (¬ e117 x) → (¬ e153 x) → False :=
  fun p125 n155 n239 n79 n159 n151 n235 n109 n64 n157 n76 n117 n153 =>
  let n73 : ¬ e73 x := fun p73 => c658 h p73 p125
  let n115 : ¬ e115 x := fun p115 => c1113 h p115 p125
  let n119 : ¬ e119 x := fun p119 => c1148 h p119 p125
  let n236 : ¬ e236 x := fun p236 => c1262 h p125 p236
  let n238 : ¬ e238 x := fun p238 => c1263 h p125 p238
  let n240 : ¬ e240 x := fun p240 => c1264 h p125 p240
  let n70 : ¬ e70 x := fun p70 => c3845 h p70 p125 n157 n115 n151 n117 n153
  let n237 : ¬ e237 x := fun p237 => c3592 h n109 n119 n117 n235 n236 n240 n151 n159 n155 n79 p237 n64 n239 n157 n76 n153
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3937 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e70 x) → (¬ e191 x) → (¬ e153 x) → (¬ e125 x) → (¬ e155 x) → (¬ e239 x) → (¬ e79 x) → (¬ e127 x) → (¬ e159 x) → (¬ e175 x) → (¬ e151 x) → (¬ e309 x) → (¬ e235 x) → (¬ e109 x) → (¬ e64 x) → (¬ e316 x) → (¬ e304 x) → (¬ e315 x) → (¬ e157 x) → (¬ e135 x) → (¬ e303 x) → (¬ e308 x) → (¬ e76 x) → (¬ e117 x) → False :=
  fun n70 n191 n153 n125 n155 n239 n79 n127 n159 n175 n151 n309 n235 n109 n64 n316 n304 n315 n157 n135 n303 n308 n76 n117 =>
  let p165 : e165 x := Classical.byContradiction fun n165 => c3932 h n70 n165 n191 n125 n155 n239 n79 n127 n159 n175 n151 n309 n235 n109 n64 n316 n304 n315 n157 n135 n303 n308 n76 n117 n153
  let n73 : ¬ e73 x := fun p73 => c667 h p73 p165
  let n119 : ¬ e119 x := fun p119 => c1156 h p119 p165
  let n236 : ¬ e236 x := fun p236 => c1801 h p165 p236
  let n238 : ¬ e238 x := fun p238 => c1802 h p165 p238
  let n240 : ¬ e240 x := fun p240 => c1803 h p165 p240
  let n237 : ¬ e237 x := fun p237 => c3592 h n109 n119 n117 n235 n236 n240 n151 n159 n155 n79 p237 n64 n239 n157 n76 n153
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3966 {x : ℕ → ℤ} (h : OddEvenBad x) : e158 x → (¬ e75 x) → e64 x → (¬ e79 x) → e41 x → (¬ e76 x) → (¬ e46 x) → False :=
  fun p158 n75 p64 n79 p41 n76 n46 =>
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n61 : ¬ e61 x := fun p61 => c526 h p61 p64
  let n60 : ¬ e60 x := fun p60 => c518 h p60 p64
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n57 : ¬ e57 x := fun p57 => c493 h p57 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  let n49 : ¬ e49 x := fun p49 => c249 h p41 p49
  let n48 : ¬ e48 x := fun p48 => c248 h p41 p48
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n59 : ¬ e59 x := fun p59 => c515 h p59 p158
  let n77 : ¬ e77 x := fun p77 => c705 h p77 p158
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c3973 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e154 x) → (¬ e160 x) → (¬ e156 x) → (¬ e152 x) → e64 x → (¬ e155 x) → (¬ e159 x) → (¬ e79 x) → (¬ e151 x) → (¬ e157 x) → e41 x → (¬ e76 x) → (¬ e153 x) → (¬ e46 x) → (¬ e63 x) → False :=
  fun n75 n154 n160 n156 n152 p64 n155 n159 n79 n151 n157 p41 n76 n153 n46 n63 =>
  let n78 : ¬ e78 x := fun p78 => c555 h p64 p78
  let n72 : ¬ e72 x := fun p72 => c553 h p64 p72
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n150 : ¬ e150 x := fun p150 => c261 h p41 p150
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n158 : ¬ e158 x := fun p158 => c3966 h p158 n75 p64 n79 p41 n76 n46
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c3984 {x : ℕ → ℤ} (h : OddEvenBad x) : e167 x → e239 x → (¬ e111 x) → (¬ e75 x) → (¬ e119 x) → (¬ e159 x) → (¬ e115 x) → (¬ e151 x) → (¬ e157 x) → (¬ e135 x) → e41 x → (¬ e117 x) → (¬ e153 x) → (¬ e63 x) → False :=
  fun p167 p239 n111 n75 n119 n159 n115 n151 n157 n135 p41 n117 n153 n63 =>
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  let n141 : ¬ e141 x := fun p141 => c1536 h p141 p239
  let n118 : ¬ e118 x := fun p118 => c1145 h p118 p239
  let n114 : ¬ e114 x := fun p114 => c1109 h p114 p239
  let n113 : ¬ e113 x := fun p113 => c1101 h p113 p239
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n69 : ¬ e69 x := fun p69 => c619 h p69 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n134 : ¬ e134 x := fun p134 => c260 h p41 p134
  let n110 : ¬ e110 x := fun p110 => c259 h p41 p110
  let n66 : ¬ e66 x := fun p66 => c252 h p41 p66
  let n72 : ¬ e72 x := fun p72 => c653 h p72 p167
  let n112 : ¬ e112 x := fun p112 => c1083 h p112 p167
  let n116 : ¬ e116 x := fun p116 => c1136 h p116 p167
  let n120 : ¬ e120 x := fun p120 => c1180 h p120 p167
  let n143 : ¬ e143 x := fun p143 => c1570 h p143 p167
  let n109 : ¬ e109 x := fun p109 => c3710 h p167 n141 n143 n135 n158 n134 n66 n54 n75 n78 n159 n153 n151 n157 p109
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120


end Erdos789.Ten
