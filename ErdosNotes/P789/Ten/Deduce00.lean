import ErdosNotes.P789.Ten.Order

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c2729 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e95 x) → (¬ e101 x) → (¬ e117 x) → e320 x → False :=
  fun p121 n95 n101 n117 p320 =>
  let n300 : ¬ e300 x := fun p300 => c2207 h p300 p320
  let n299 : ¬ e299 x := fun p299 => c2205 h p299 p320
  let n292 : ¬ e292 x := fun p292 => c2200 h p292 p320
  let n291 : ¬ e291 x := fun p291 => c2198 h p291 p320
  let n288 : ¬ e288 x := fun p288 => c2191 h p288 p320
  let n287 : ¬ e287 x := fun p287 => c2185 h p287 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n93 : ¬ e93 x := fun p93 => c799 h p93 p121
  let n103 : ¬ e103 x := fun p103 => c969 h p103 p121
  let n119 : ¬ e119 x := fun p119 => c1146 h p119 p121
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c2731 {x : ℕ → ℤ} (h : OddEvenBad x) : e137 x → (¬ e75 x) → e320 x → False :=
  fun p137 n75 p320 =>
  let n200 : ¬ e200 x := fun p200 => c2089 h p200 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n198 : ¬ e198 x := fun p198 => c2080 h p198 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n184 : ¬ e184 x := fun p184 => c2002 h p184 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n182 : ¬ e182 x := fun p182 => c1966 h p182 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n176 : ¬ e176 x := fun p176 => c1898 h p176 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n174 : ¬ e174 x := fun p174 => c1866 h p174 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n39 : ¬ e39 x := fun p39 => c193 h p39 p137
  let n42 : ¬ e42 x := fun p42 => c286 h p42 p137
  let n51 : ¬ e51 x := fun p51 => c406 h p51 p137
  let n54 : ¬ e54 x := fun p54 => c451 h p54 p137
  let n78 : ¬ e78 x := fun p78 => c712 h p78 p137
  c32 h n39 n173 n174 n42 n175 n176 n51 n181 n182 n54 n183 n184 n75 n197 n198 n78 n199 n200

theorem c2732 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e101 x) → (¬ e117 x) → e320 x → False :=
  fun p121 n101 n117 p320 =>
  let n95 : ¬ e95 x := fun p95 => c853 h p95 p121
  c2729 h p121 n95 n101 n117 p320

theorem c2735 {x : ℕ → ℤ} (h : OddEvenBad x) : e139 x → e320 x → False :=
  fun p139 p320 =>
  let n316 : ¬ e316 x := fun p316 => c2254 h p316 p320
  let n315 : ¬ e315 x := fun p315 => c2253 h p315 p320
  let n308 : ¬ e308 x := fun p308 => c2246 h p308 p320
  let n307 : ¬ e307 x := fun p307 => c2239 h p307 p320
  let n304 : ¬ e304 x := fun p304 => c2232 h p304 p320
  let n303 : ¬ e303 x := fun p303 => c2224 h p303 p320
  let n191 : ¬ e191 x := fun p191 => c2051 h p191 p320
  let n189 : ¬ e189 x := fun p189 => c2029 h p189 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n167 : ¬ e167 x := fun p167 => c1835 h p167 p320
  let n165 : ¬ e165 x := fun p165 => c1810 h p165 p320
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n149 : ¬ e149 x := fun p149 => c1468 h p139 p149
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316

theorem c2736 {x : ℕ → ℤ} (h : OddEvenBad x) : e133 x → (¬ e75 x) → e320 x → False :=
  fun p133 n75 p320 =>
  let n200 : ¬ e200 x := fun p200 => c2089 h p200 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n198 : ¬ e198 x := fun p198 => c2080 h p198 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n184 : ¬ e184 x := fun p184 => c2002 h p184 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n182 : ¬ e182 x := fun p182 => c1966 h p182 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n176 : ¬ e176 x := fun p176 => c1898 h p176 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n174 : ¬ e174 x := fun p174 => c1866 h p174 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n39 : ¬ e39 x := fun p39 => c192 h p39 p133
  let n42 : ¬ e42 x := fun p42 => c284 h p42 p133
  let n51 : ¬ e51 x := fun p51 => c405 h p51 p133
  let n54 : ¬ e54 x := fun p54 => c449 h p54 p133
  let n78 : ¬ e78 x := fun p78 => c710 h p78 p133
  c32 h n39 n173 n174 n42 n175 n176 n51 n181 n182 n54 n183 n184 n75 n197 n198 n78 n199 n200

theorem c2738 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e279 x) → (¬ e277 x) → (¬ e275 x) → (¬ e157 x) → (¬ e149 x) → (¬ e113 x) → (¬ e109 x) → (¬ e153 x) → (¬ e117 x) → False :=
  fun p135 n279 n277 n275 n157 n149 n113 n109 n153 n117 =>
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n276 : ¬ e276 x := fun p276 => c1425 h p135 p276
  let n278 : ¬ e278 x := fun p278 => c1426 h p135 p278
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280

theorem c2740 {x : ℕ → ℤ} (h : OddEvenBad x) : e101 x → (¬ e135 x) → e320 x → False :=
  fun p101 n135 p320 =>
  let n139 : ¬ e139 x := fun p139 => c2735 h p139 p320
  let n310 : ¬ e310 x := fun p310 => c2250 h p310 p320
  let n309 : ¬ e309 x := fun p309 => c2248 h p309 p320
  let n308 : ¬ e308 x := fun p308 => c2246 h p308 p320
  let n307 : ¬ e307 x := fun p307 => c2239 h p307 p320
  let n302 : ¬ e302 x := fun p302 => c2220 h p302 p320
  let n301 : ¬ e301 x := fun p301 => c2211 h p301 p320
  let n179 : ¬ e179 x := fun p179 => c1933 h p179 p320
  let n177 : ¬ e177 x := fun p177 => c1913 h p177 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n163 : ¬ e163 x := fun p163 => c1794 h p163 p320
  let n161 : ¬ e161 x := fun p161 => c1789 h p161 p320
  let n109 : ¬ e109 x := fun p109 => c921 h p101 p109
  let n113 : ¬ e113 x := fun p113 => c922 h p101 p113
  let n117 : ¬ e117 x := fun p117 => c923 h p101 p117
  let n121 : ¬ e121 x := fun p121 => c924 h p101 p121
  let n133 : ¬ e133 x := fun p133 => c926 h p101 p133
  let n137 : ¬ e137 x := fun p137 => c927 h p101 p137
  let n149 : ¬ e149 x := fun p149 => c930 h p101 p149
  let n153 : ¬ e153 x := fun p153 => c931 h p101 p153
  let n157 : ¬ e157 x := fun p157 => c932 h p101 p157
  let n275 : ¬ e275 x := fun p275 => c940 h p101 p275
  let n277 : ¬ e277 x := fun p277 => c941 h p101 p277
  let n279 : ¬ e279 x := fun p279 => c942 h p101 p279
  let p123 : e123 x := Classical.byContradiction fun n123 => c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310
  let n111 : ¬ e111 x := fun p111 => c1047 h p111 p123
  let n115 : ¬ e115 x := fun p115 => c1112 h p115 p123
  let n119 : ¬ e119 x := fun p119 => c1147 h p119 p123
  let n151 : ¬ e151 x := fun p151 => c1219 h p123 p151
  let n155 : ¬ e155 x := fun p155 => c1221 h p123 p155
  let n159 : ¬ e159 x := fun p159 => c1223 h p123 p159
  let n276 : ¬ e276 x := fun p276 => c1241 h p123 p276
  let n278 : ¬ e278 x := fun p278 => c1242 h p123 p278
  let n280 : ¬ e280 x := fun p280 => c1243 h p123 p280
  c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280

theorem c2743 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e133 x) → (¬ e103 x) → (¬ e149 x) → (¬ e151 x) → (¬ e119 x) → (¬ e117 x) → (¬ e135 x) → e320 x → False :=
  fun p123 n133 n103 n149 n151 n119 n117 n135 p320 =>
  let n101 : ¬ e101 x := fun p101 => c2740 h p101 n135 p320
  let n316 : ¬ e316 x := fun p316 => c2254 h p316 p320
  let n315 : ¬ e315 x := fun p315 => c2253 h p315 p320
  let n308 : ¬ e308 x := fun p308 => c2246 h p308 p320
  let n307 : ¬ e307 x := fun p307 => c2239 h p307 p320
  let n304 : ¬ e304 x := fun p304 => c2232 h p304 p320
  let n303 : ¬ e303 x := fun p303 => c2224 h p303 p320
  let n300 : ¬ e300 x := fun p300 => c2207 h p300 p320
  let n299 : ¬ e299 x := fun p299 => c2205 h p299 p320
  let n292 : ¬ e292 x := fun p292 => c2200 h p292 p320
  let n291 : ¬ e291 x := fun p291 => c2198 h p291 p320
  let n288 : ¬ e288 x := fun p288 => c2191 h p288 p320
  let n287 : ¬ e287 x := fun p287 => c2185 h p287 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n191 : ¬ e191 x := fun p191 => c2051 h p191 p320
  let n189 : ¬ e189 x := fun p189 => c2029 h p189 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n167 : ¬ e167 x := fun p167 => c1835 h p167 p320
  let n165 : ¬ e165 x := fun p165 => c1810 h p165 p320
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n127 : ¬ e127 x := fun p127 => c1212 h p123 p127
  let p93 : e93 x := Classical.byContradiction fun n93 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let p125 : e125 x := Classical.byContradiction fun n125 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  c800 h p93 p125

theorem c2744 {x : ℕ → ℤ} (h : OddEvenBad x) : e137 x → (¬ e103 x) → (¬ e119 x) → (¬ e117 x) → (¬ e101 x) → e320 x → False :=
  fun p137 n103 n119 n117 n101 p320 =>
  let n300 : ¬ e300 x := fun p300 => c2207 h p300 p320
  let n299 : ¬ e299 x := fun p299 => c2205 h p299 p320
  let n292 : ¬ e292 x := fun p292 => c2200 h p292 p320
  let n291 : ¬ e291 x := fun p291 => c2198 h p291 p320
  let n288 : ¬ e288 x := fun p288 => c2191 h p288 p320
  let n287 : ¬ e287 x := fun p287 => c2185 h p287 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n93 : ¬ e93 x := fun p93 => c803 h p93 p137
  let n95 : ¬ e95 x := fun p95 => c859 h p95 p137
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c2745 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e133 x) → (¬ e103 x) → (¬ e149 x) → (¬ e151 x) → (¬ e119 x) → (¬ e117 x) → (¬ e135 x) → e320 x → False :=
  fun n133 n103 n149 n151 n119 n117 n135 p320 =>
  let n101 : ¬ e101 x := fun p101 => c2740 h p101 n135 p320
  let n137 : ¬ e137 x := fun p137 => c2744 h p137 n103 n119 n117 n101 p320
  let n121 : ¬ e121 x := fun p121 => c2732 h p121 n101 n117 p320
  let n139 : ¬ e139 x := fun p139 => c2735 h p139 p320
  let n310 : ¬ e310 x := fun p310 => c2250 h p310 p320
  let n309 : ¬ e309 x := fun p309 => c2248 h p309 p320
  let n308 : ¬ e308 x := fun p308 => c2246 h p308 p320
  let n307 : ¬ e307 x := fun p307 => c2239 h p307 p320
  let n302 : ¬ e302 x := fun p302 => c2220 h p302 p320
  let n301 : ¬ e301 x := fun p301 => c2211 h p301 p320
  let n179 : ¬ e179 x := fun p179 => c1933 h p179 p320
  let n177 : ¬ e177 x := fun p177 => c1913 h p177 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n163 : ¬ e163 x := fun p163 => c1794 h p163 p320
  let n161 : ¬ e161 x := fun p161 => c1789 h p161 p320
  let n123 : ¬ e123 x := fun p123 => c2743 h p123 n133 n103 n149 n151 n119 n117 n135 p320
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2746 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e103 x) → (¬ e149 x) → (¬ e151 x) → (¬ e119 x) → (¬ e117 x) → (¬ e135 x) → e320 x → False :=
  fun n103 n149 n151 n119 n117 n135 p320 =>
  let n101 : ¬ e101 x := fun p101 => c2740 h p101 n135 p320
  let n300 : ¬ e300 x := fun p300 => c2207 h p300 p320
  let n299 : ¬ e299 x := fun p299 => c2205 h p299 p320
  let n292 : ¬ e292 x := fun p292 => c2200 h p292 p320
  let n291 : ¬ e291 x := fun p291 => c2198 h p291 p320
  let n288 : ¬ e288 x := fun p288 => c2191 h p288 p320
  let n287 : ¬ e287 x := fun p287 => c2185 h p287 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let p133 : e133 x := Classical.byContradiction fun n133 => c2745 h n133 n103 n149 n151 n119 n117 n135 p320
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c2747 {x : ℕ → ℤ} (h : OddEvenBad x) : e103 x → (¬ e121 x) → (¬ e135 x) → e320 x → False :=
  fun p103 n121 n135 p320 =>
  let n139 : ¬ e139 x := fun p139 => c2735 h p139 p320
  let n310 : ¬ e310 x := fun p310 => c2250 h p310 p320
  let n309 : ¬ e309 x := fun p309 => c2248 h p309 p320
  let n308 : ¬ e308 x := fun p308 => c2246 h p308 p320
  let n307 : ¬ e307 x := fun p307 => c2239 h p307 p320
  let n302 : ¬ e302 x := fun p302 => c2220 h p302 p320
  let n301 : ¬ e301 x := fun p301 => c2211 h p301 p320
  let n179 : ¬ e179 x := fun p179 => c1933 h p179 p320
  let n177 : ¬ e177 x := fun p177 => c1913 h p177 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n163 : ¬ e163 x := fun p163 => c1794 h p163 p320
  let n161 : ¬ e161 x := fun p161 => c1789 h p161 p320
  let n123 : ¬ e123 x := fun p123 => c970 h p103 p123
  let n133 : ¬ e133 x := fun p133 => c973 h p103 p133
  let n137 : ¬ e137 x := fun p137 => c975 h p103 p137
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2748 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e119 x) → (¬ e117 x) → (¬ e135 x) → e320 x → False :=
  fun p123 n119 n117 n135 p320 =>
  let n101 : ¬ e101 x := fun p101 => c2740 h p101 n135 p320
  let n121 : ¬ e121 x := fun p121 => c2732 h p121 n101 n117 p320
  let n103 : ¬ e103 x := fun p103 => c2747 h p103 n121 n135 p320
  let n300 : ¬ e300 x := fun p300 => c2207 h p300 p320
  let n299 : ¬ e299 x := fun p299 => c2205 h p299 p320
  let n292 : ¬ e292 x := fun p292 => c2200 h p292 p320
  let n291 : ¬ e291 x := fun p291 => c2198 h p291 p320
  let n288 : ¬ e288 x := fun p288 => c2191 h p288 p320
  let n287 : ¬ e287 x := fun p287 => c2185 h p287 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n95 : ¬ e95 x := fun p95 => c854 h p95 p123
  let n151 : ¬ e151 x := fun p151 => c1219 h p123 p151
  let p93 : e93 x := Classical.byContradiction fun n93 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let p149 : e149 x := Classical.byContradiction fun n149 => c2746 h n103 n149 n151 n119 n117 n135 p320
  c804 h p93 p149

theorem c2749 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e119 x) → (¬ e117 x) → (¬ e135 x) → e320 x → False :=
  fun n119 n117 n135 p320 =>
  let n101 : ¬ e101 x := fun p101 => c2740 h p101 n135 p320
  let n121 : ¬ e121 x := fun p121 => c2732 h p121 n101 n117 p320
  let n103 : ¬ e103 x := fun p103 => c2747 h p103 n121 n135 p320
  let n139 : ¬ e139 x := fun p139 => c2735 h p139 p320
  let n310 : ¬ e310 x := fun p310 => c2250 h p310 p320
  let n309 : ¬ e309 x := fun p309 => c2248 h p309 p320
  let n308 : ¬ e308 x := fun p308 => c2246 h p308 p320
  let n307 : ¬ e307 x := fun p307 => c2239 h p307 p320
  let n302 : ¬ e302 x := fun p302 => c2220 h p302 p320
  let n301 : ¬ e301 x := fun p301 => c2211 h p301 p320
  let n300 : ¬ e300 x := fun p300 => c2207 h p300 p320
  let n299 : ¬ e299 x := fun p299 => c2205 h p299 p320
  let n292 : ¬ e292 x := fun p292 => c2200 h p292 p320
  let n291 : ¬ e291 x := fun p291 => c2198 h p291 p320
  let n288 : ¬ e288 x := fun p288 => c2191 h p288 p320
  let n287 : ¬ e287 x := fun p287 => c2185 h p287 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n179 : ¬ e179 x := fun p179 => c1933 h p179 p320
  let n177 : ¬ e177 x := fun p177 => c1913 h p177 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n163 : ¬ e163 x := fun p163 => c1794 h p163 p320
  let n161 : ¬ e161 x := fun p161 => c1789 h p161 p320
  let n137 : ¬ e137 x := fun p137 => c2744 h p137 n103 n119 n117 n101 p320
  let n123 : ¬ e123 x := fun p123 => c2748 h p123 n119 n117 n135 p320
  let p133 : e133 x := Classical.byContradiction fun n133 => c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310
  let n93 : ¬ e93 x := fun p93 => c802 h p93 p133
  let n95 : ¬ e95 x := fun p95 => c857 h p95 p133
  c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300

theorem c2750 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e117 x) → (¬ e135 x) → e320 x → False :=
  fun n117 n135 p320 =>
  let n101 : ¬ e101 x := fun p101 => c2740 h p101 n135 p320
  let n139 : ¬ e139 x := fun p139 => c2735 h p139 p320
  let n310 : ¬ e310 x := fun p310 => c2250 h p310 p320
  let n309 : ¬ e309 x := fun p309 => c2248 h p309 p320
  let n308 : ¬ e308 x := fun p308 => c2246 h p308 p320
  let n307 : ¬ e307 x := fun p307 => c2239 h p307 p320
  let n302 : ¬ e302 x := fun p302 => c2220 h p302 p320
  let n301 : ¬ e301 x := fun p301 => c2211 h p301 p320
  let n179 : ¬ e179 x := fun p179 => c1933 h p179 p320
  let n177 : ¬ e177 x := fun p177 => c1913 h p177 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n163 : ¬ e163 x := fun p163 => c1794 h p163 p320
  let n161 : ¬ e161 x := fun p161 => c1789 h p161 p320
  let n121 : ¬ e121 x := fun p121 => c2732 h p121 n101 n117 p320
  let p119 : e119 x := Classical.byContradiction fun n119 => c2749 h n119 n117 n135 p320
  let n123 : ¬ e123 x := fun p123 => c1147 h p119 p123
  let n133 : ¬ e133 x := fun p133 => c1150 h p119 p133
  let n137 : ¬ e137 x := fun p137 => c1152 h p119 p137
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2752 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → e117 x → e320 x → False :=
  fun p121 p117 p320 =>
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n51 : ¬ e51 x := fun p51 => c403 h p51 p117
  let n196 : ¬ e196 x := fun p196 => c2076 h p196 p320
  let n195 : ¬ e195 x := fun p195 => c2074 h p195 p320
  let n194 : ¬ e194 x := fun p194 => c2064 h p194 p320
  let n193 : ¬ e193 x := fun p193 => c2063 h p193 p320
  let n184 : ¬ e184 x := fun p184 => c2002 h p184 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n182 : ¬ e182 x := fun p182 => c1966 h p182 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n168 : ¬ e168 x := fun p168 => c1838 h p168 p320
  let n167 : ¬ e167 x := fun p167 => c1835 h p167 p320
  let n166 : ¬ e166 x := fun p166 => c1811 h p166 p320
  let n165 : ¬ e165 x := fun p165 => c1810 h p165 p320
  let n27 : ¬ e27 x := fun p27 => c113 h p27 p121
  let n30 : ¬ e30 x := fun p30 => c138 h p30 p121
  c31 h n27 n165 n166 n30 n167 n168 n51 n181 n182 n54 n183 n184 n69 n193 n194 n72 n195 n196

theorem c2753 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e135 x) → e320 x → False :=
  fun n135 p320 =>
  let n139 : ¬ e139 x := fun p139 => c2735 h p139 p320
  let n310 : ¬ e310 x := fun p310 => c2250 h p310 p320
  let n309 : ¬ e309 x := fun p309 => c2248 h p309 p320
  let n308 : ¬ e308 x := fun p308 => c2246 h p308 p320
  let n307 : ¬ e307 x := fun p307 => c2239 h p307 p320
  let n302 : ¬ e302 x := fun p302 => c2220 h p302 p320
  let n301 : ¬ e301 x := fun p301 => c2211 h p301 p320
  let n196 : ¬ e196 x := fun p196 => c2076 h p196 p320
  let n195 : ¬ e195 x := fun p195 => c2074 h p195 p320
  let n194 : ¬ e194 x := fun p194 => c2064 h p194 p320
  let n193 : ¬ e193 x := fun p193 => c2063 h p193 p320
  let n188 : ¬ e188 x := fun p188 => c2021 h p188 p320
  let n187 : ¬ e187 x := fun p187 => c2019 h p187 p320
  let n186 : ¬ e186 x := fun p186 => c2011 h p186 p320
  let n185 : ¬ e185 x := fun p185 => c2009 h p185 p320
  let n184 : ¬ e184 x := fun p184 => c2002 h p184 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n182 : ¬ e182 x := fun p182 => c1966 h p182 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n179 : ¬ e179 x := fun p179 => c1933 h p179 p320
  let n177 : ¬ e177 x := fun p177 => c1913 h p177 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n172 : ¬ e172 x := fun p172 => c1844 h p172 p320
  let n171 : ¬ e171 x := fun p171 => c1843 h p171 p320
  let n170 : ¬ e170 x := fun p170 => c1841 h p170 p320
  let n169 : ¬ e169 x := fun p169 => c1840 h p169 p320
  let n168 : ¬ e168 x := fun p168 => c1838 h p168 p320
  let n167 : ¬ e167 x := fun p167 => c1835 h p167 p320
  let n166 : ¬ e166 x := fun p166 => c1811 h p166 p320
  let n165 : ¬ e165 x := fun p165 => c1810 h p165 p320
  let n163 : ¬ e163 x := fun p163 => c1794 h p163 p320
  let n161 : ¬ e161 x := fun p161 => c1789 h p161 p320
  let p117 : e117 x := Classical.byContradiction fun n117 => c2750 h n117 n135 p320
  let n51 : ¬ e51 x := fun p51 => c403 h p51 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n60 : ¬ e60 x := fun p60 => c521 h p60 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let n137 : ¬ e137 x := fun p137 => c2731 h p137 n75 p320
  let n133 : ¬ e133 x := fun p133 => c2736 h p133 n75 p320
  let n121 : ¬ e121 x := fun p121 => c2752 h p121 p117 p320
  let p123 : e123 x := Classical.byContradiction fun n123 => c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310
  let n30 : ¬ e30 x := fun p30 => c139 h p30 p123
  let p27 : e27 x := Classical.byContradiction fun n27 => c31 h n27 n165 n166 n30 n167 n168 n51 n181 n182 n54 n183 n184 n69 n193 n194 n72 n195 n196
  let n33 : ¬ e33 x := fun p33 => c110 h p27 p33
  let n36 : ¬ e36 x := fun p36 => c111 h p27 p36
  c33 h n33 n169 n170 n36 n171 n172 n57 n185 n186 n60 n187 n188 n69 n193 n194 n72 n195 n196

theorem c2754 {x : ℕ → ℤ} (h : OddEvenBad x) : e117 x → e320 x → False :=
  fun p117 p320 =>
  let n306 : ¬ e306 x := fun p306 => c2236 h p306 p320
  let n301 : ¬ e301 x := fun p301 => c2211 h p301 p320
  let n304 : ¬ e304 x := fun p304 => c2232 h p304 p320
  let n305 : ¬ e305 x := fun p305 => c2233 h p305 p320
  let n169 : ¬ e169 x := fun p169 => c1840 h p169 p320
  let p135 : e135 x := Classical.byContradiction fun n135 => c2753 h n135 p320
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n163 : ¬ e163 x := fun p163 => c1794 h p163 p320
  let n167 : ¬ e167 x := fun p167 => c1835 h p167 p320
  let n127 : ¬ e127 x := fun p127 => c1275 h p127 p135
  let n303 : ¬ e303 x := fun p303 => c2224 h p303 p320
  let n165 : ¬ e165 x := fun p165 => c1810 h p165 p320
  let n125 : ¬ e125 x := fun p125 => c1246 h p125 p135
  let n302 : ¬ e302 x := fun p302 => c2220 h p302 p320
  let n161 : ¬ e161 x := fun p161 => c1789 h p161 p320
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n171 : ¬ e171 x := fun p171 => c1843 h p171 p320
  let n129 : ¬ e129 x := fun p129 => c1306 h p129 p135
  let p131 : e131 x := Classical.byContradiction fun n131 => c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306
  let n36 : ¬ e36 x := fun p36 => c166 h p36 p131
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n200 : ¬ e200 x := fun p200 => c2089 h p200 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n198 : ¬ e198 x := fun p198 => c2080 h p198 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n196 : ¬ e196 x := fun p196 => c2076 h p196 p320
  let n195 : ¬ e195 x := fun p195 => c2074 h p195 p320
  let n194 : ¬ e194 x := fun p194 => c2064 h p194 p320
  let n193 : ¬ e193 x := fun p193 => c2063 h p193 p320
  let n188 : ¬ e188 x := fun p188 => c2021 h p188 p320
  let n187 : ¬ e187 x := fun p187 => c2019 h p187 p320
  let n186 : ¬ e186 x := fun p186 => c2011 h p186 p320
  let n185 : ¬ e185 x := fun p185 => c2009 h p185 p320
  let n184 : ¬ e184 x := fun p184 => c2002 h p184 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n182 : ¬ e182 x := fun p182 => c1966 h p182 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n176 : ¬ e176 x := fun p176 => c1898 h p176 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n174 : ¬ e174 x := fun p174 => c1866 h p174 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n172 : ¬ e172 x := fun p172 => c1844 h p172 p320
  let n170 : ¬ e170 x := fun p170 => c1841 h p170 p320
  let n51 : ¬ e51 x := fun p51 => c403 h p51 p117
  let n57 : ¬ e57 x := fun p57 => c496 h p57 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n75 : ¬ e75 x := fun p75 => c685 h p75 p117
  let p33 : e33 x := Classical.byContradiction fun n33 => c33 h n33 n169 n170 n36 n171 n172 n57 n185 n186 n60 n187 n188 n69 n193 n194 n72 n195 n196
  let p39 : e39 x := Classical.byContradiction fun n39 => c32 h n39 n173 n174 n42 n175 n176 n51 n181 n182 n54 n183 n184 n75 n197 n198 n78 n199 n200
  c158 h p33 p39

theorem c2755 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e69 x) → e320 x → False :=
  fun p39 n69 p320 =>
  let n117 : ¬ e117 x := fun p117 => c2754 h p117 p320
  let n306 : ¬ e306 x := fun p306 => c2236 h p306 p320
  let n301 : ¬ e301 x := fun p301 => c2211 h p301 p320
  let n304 : ¬ e304 x := fun p304 => c2232 h p304 p320
  let n305 : ¬ e305 x := fun p305 => c2233 h p305 p320
  let n169 : ¬ e169 x := fun p169 => c1840 h p169 p320
  let p135 : e135 x := Classical.byContradiction fun n135 => c2753 h n135 p320
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n163 : ¬ e163 x := fun p163 => c1794 h p163 p320
  let n167 : ¬ e167 x := fun p167 => c1835 h p167 p320
  let n127 : ¬ e127 x := fun p127 => c1275 h p127 p135
  let n303 : ¬ e303 x := fun p303 => c2224 h p303 p320
  let n165 : ¬ e165 x := fun p165 => c1810 h p165 p320
  let n125 : ¬ e125 x := fun p125 => c1246 h p125 p135
  let n302 : ¬ e302 x := fun p302 => c2220 h p302 p320
  let n161 : ¬ e161 x := fun p161 => c1789 h p161 p320
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n171 : ¬ e171 x := fun p171 => c1843 h p171 p320
  let n129 : ¬ e129 x := fun p129 => c1306 h p129 p135
  let p131 : e131 x := Classical.byContradiction fun n131 => c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306
  let n36 : ¬ e36 x := fun p36 => c166 h p36 p131
  let n280 : ¬ e280 x := fun p280 => c1427 h p135 p280
  let n278 : ¬ e278 x := fun p278 => c1426 h p135 p278
  let n276 : ¬ e276 x := fun p276 => c1425 h p135 p276
  let n275 : ¬ e275 x := fun p275 => c1424 h p135 p275
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n149 : ¬ e149 x := fun p149 => c1381 h p135 p149
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n115 : ¬ e115 x := fun p115 => c1116 h p115 p135
  let n111 : ¬ e111 x := fun p111 => c1053 h p111 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n300 : ¬ e300 x := fun p300 => c2207 h p300 p320
  let n299 : ¬ e299 x := fun p299 => c2205 h p299 p320
  let n292 : ¬ e292 x := fun p292 => c2200 h p292 p320
  let n291 : ¬ e291 x := fun p291 => c2198 h p291 p320
  let n288 : ¬ e288 x := fun p288 => c2191 h p288 p320
  let n287 : ¬ e287 x := fun p287 => c2185 h p287 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n196 : ¬ e196 x := fun p196 => c2076 h p196 p320
  let n195 : ¬ e195 x := fun p195 => c2074 h p195 p320
  let n194 : ¬ e194 x := fun p194 => c2064 h p194 p320
  let n193 : ¬ e193 x := fun p193 => c2063 h p193 p320
  let n188 : ¬ e188 x := fun p188 => c2021 h p188 p320
  let n187 : ¬ e187 x := fun p187 => c2019 h p187 p320
  let n186 : ¬ e186 x := fun p186 => c2011 h p186 p320
  let n185 : ¬ e185 x := fun p185 => c2009 h p185 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n172 : ¬ e172 x := fun p172 => c1844 h p172 p320
  let n170 : ¬ e170 x := fun p170 => c1841 h p170 p320
  let n33 : ¬ e33 x := fun p33 => c158 h p33 p39
  let n93 : ¬ e93 x := fun p93 => c185 h p39 p93
  let n109 : ¬ e109 x := fun p109 => c188 h p39 p109
  let p57 : e57 x := Classical.byContradiction fun n57 => c33 h n33 n169 n170 n36 n171 n172 n57 n185 n186 n60 n187 n188 n69 n193 n194 n72 n195 n196
  let p101 : e101 x := Classical.byContradiction fun n101 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n153 : ¬ e153 x := fun p153 => c497 h p57 p153
  let n157 : ¬ e157 x := fun p157 => c498 h p57 p157
  let n113 : ¬ e113 x := fun p113 => c922 h p101 p113
  let n277 : ¬ e277 x := fun p277 => c941 h p101 p277
  let n279 : ¬ e279 x := fun p279 => c942 h p101 p279
  c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280

theorem c2756 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e69 x) → (¬ e51 x) → e320 x → False :=
  fun n69 n51 p320 =>
  let n306 : ¬ e306 x := fun p306 => c2236 h p306 p320
  let n301 : ¬ e301 x := fun p301 => c2211 h p301 p320
  let n304 : ¬ e304 x := fun p304 => c2232 h p304 p320
  let n305 : ¬ e305 x := fun p305 => c2233 h p305 p320
  let n169 : ¬ e169 x := fun p169 => c1840 h p169 p320
  let p135 : e135 x := Classical.byContradiction fun n135 => c2753 h n135 p320
  let n121 : ¬ e121 x := fun p121 => c1192 h p121 p135
  let n163 : ¬ e163 x := fun p163 => c1794 h p163 p320
  let n167 : ¬ e167 x := fun p167 => c1835 h p167 p320
  let n127 : ¬ e127 x := fun p127 => c1275 h p127 p135
  let n303 : ¬ e303 x := fun p303 => c2224 h p303 p320
  let n165 : ¬ e165 x := fun p165 => c1810 h p165 p320
  let n125 : ¬ e125 x := fun p125 => c1246 h p125 p135
  let n302 : ¬ e302 x := fun p302 => c2220 h p302 p320
  let n161 : ¬ e161 x := fun p161 => c1789 h p161 p320
  let n123 : ¬ e123 x := fun p123 => c1214 h p123 p135
  let n171 : ¬ e171 x := fun p171 => c1843 h p171 p320
  let n129 : ¬ e129 x := fun p129 => c1306 h p129 p135
  let p131 : e131 x := Classical.byContradiction fun n131 => c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306
  let n36 : ¬ e36 x := fun p36 => c166 h p36 p131
  let n78 : ¬ e78 x := fun p78 => c711 h p78 p135
  let n72 : ¬ e72 x := fun p72 => c647 h p72 p135
  let n60 : ¬ e60 x := fun p60 => c522 h p60 p135
  let n54 : ¬ e54 x := fun p54 => c450 h p54 p135
  let n42 : ¬ e42 x := fun p42 => c285 h p42 p135
  let n200 : ¬ e200 x := fun p200 => c2089 h p200 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n198 : ¬ e198 x := fun p198 => c2080 h p198 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n196 : ¬ e196 x := fun p196 => c2076 h p196 p320
  let n195 : ¬ e195 x := fun p195 => c2074 h p195 p320
  let n194 : ¬ e194 x := fun p194 => c2064 h p194 p320
  let n193 : ¬ e193 x := fun p193 => c2063 h p193 p320
  let n188 : ¬ e188 x := fun p188 => c2021 h p188 p320
  let n187 : ¬ e187 x := fun p187 => c2019 h p187 p320
  let n186 : ¬ e186 x := fun p186 => c2011 h p186 p320
  let n185 : ¬ e185 x := fun p185 => c2009 h p185 p320
  let n184 : ¬ e184 x := fun p184 => c2002 h p184 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n182 : ¬ e182 x := fun p182 => c1966 h p182 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n176 : ¬ e176 x := fun p176 => c1898 h p176 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n174 : ¬ e174 x := fun p174 => c1866 h p174 p320
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n172 : ¬ e172 x := fun p172 => c1844 h p172 p320
  let n170 : ¬ e170 x := fun p170 => c1841 h p170 p320
  let n168 : ¬ e168 x := fun p168 => c1838 h p168 p320
  let n166 : ¬ e166 x := fun p166 => c1811 h p166 p320
  let n39 : ¬ e39 x := fun p39 => c2755 h p39 n69 p320
  let p75 : e75 x := Classical.byContradiction fun n75 => c32 h n39 n173 n174 n42 n175 n176 n51 n181 n182 n54 n183 n184 n75 n197 n198 n78 n199 n200
  let n57 : ¬ e57 x := fun p57 => c494 h p57 p75
  let p33 : e33 x := Classical.byContradiction fun n33 => c33 h n33 n169 n170 n36 n171 n172 n57 n185 n186 n60 n187 n188 n69 n193 n194 n72 n195 n196
  let n27 : ¬ e27 x := fun p27 => c110 h p27 p33
  let n30 : ¬ e30 x := fun p30 => c133 h p30 p33
  c31 h n27 n165 n166 n30 n167 n168 n51 n181 n182 n54 n183 n184 n69 n193 n194 n72 n195 n196

theorem c2757 {x : ℕ → ℤ} (h : OddEvenBad x) : e69 x → e320 x → False :=
  fun p69 p320 =>
  let n117 : ¬ e117 x := fun p117 => c2754 h p117 p320
  let p135 : e135 x := Classical.byContradiction fun n135 => c2753 h n135 p320
  let n275 : ¬ e275 x := fun p275 => c1424 h p135 p275
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n235 : ¬ e235 x := fun p235 => c1415 h p135 p235
  let n159 : ¬ e159 x := fun p159 => c1387 h p135 p159
  let n155 : ¬ e155 x := fun p155 => c1385 h p135 p155
  let n151 : ¬ e151 x := fun p151 => c1383 h p135 p151
  let n149 : ¬ e149 x := fun p149 => c1381 h p135 p149
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n67 : ¬ e67 x := fun p67 => c588 h p67 p135
  let n64 : ¬ e64 x := fun p64 => c552 h p64 p69
  let n76 : ¬ e76 x := fun p76 => c610 h p69 p76
  let n109 : ¬ e109 x := fun p109 => c611 h p69 p109
  let n113 : ¬ e113 x := fun p113 => c612 h p69 p113
  let n153 : ¬ e153 x := fun p153 => c615 h p69 p153
  let n157 : ¬ e157 x := fun p157 => c616 h p69 p157
  let n237 : ¬ e237 x := fun p237 => c618 h p69 p237
  let n239 : ¬ e239 x := fun p239 => c619 h p69 p239
  let p70 : e70 x := Classical.byContradiction fun n70 => c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117

theorem c2758 {x : ℕ → ℤ} (h : OddEvenBad x) : e320 x → False :=
  fun p320 =>
  let n173 : ¬ e173 x := fun p173 => c1865 h p173 p320
  let n175 : ¬ e175 x := fun p175 => c1892 h p175 p320
  let n181 : ¬ e181 x := fun p181 => c1958 h p181 p320
  let n183 : ¬ e183 x := fun p183 => c1993 h p183 p320
  let n197 : ¬ e197 x := fun p197 => c2079 h p197 p320
  let n199 : ¬ e199 x := fun p199 => c2087 h p199 p320
  let n287 : ¬ e287 x := fun p287 => c2185 h p287 p320
  let n288 : ¬ e288 x := fun p288 => c2191 h p288 p320
  let n291 : ¬ e291 x := fun p291 => c2198 h p291 p320
  let n292 : ¬ e292 x := fun p292 => c2200 h p292 p320
  let n299 : ¬ e299 x := fun p299 => c2205 h p299 p320
  let n300 : ¬ e300 x := fun p300 => c2207 h p300 p320
  let p135 : e135 x := Classical.byContradiction fun n135 => c2753 h n135 p320
  let n95 : ¬ e95 x := fun p95 => c858 h p95 p135
  let n103 : ¬ e103 x := fun p103 => c974 h p103 p135
  let n119 : ¬ e119 x := fun p119 => c1151 h p119 p135
  let n149 : ¬ e149 x := fun p149 => c1381 h p135 p149
  let n275 : ¬ e275 x := fun p275 => c1424 h p135 p275
  let n117 : ¬ e117 x := fun p117 => c2754 h p117 p320
  let n69 : ¬ e69 x := fun p69 => c2757 h p69 p320
  let p51 : e51 x := Classical.byContradiction fun n51 => c2756 h n69 n51 p320
  let n93 : ¬ e93 x := fun p93 => c401 h p51 p93
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let p101 : e101 x := Classical.byContradiction fun n101 => c71 h n93 n173 n287 n95 n175 n288 n101 n181 n291 n103 n183 n292 n117 n197 n299 n119 n199 n300
  let n113 : ¬ e113 x := fun p113 => c922 h p101 p113
  let n277 : ¬ e277 x := fun p277 => c941 h p101 p277
  let n279 : ¬ e279 x := fun p279 => c942 h p101 p279
  c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117

theorem c2759 {x : ℕ → ℤ} (h : OddEvenBad x) : e301 x → (¬ e308 x) → e111 x → (¬ e303 x) → (¬ e165 x) → (¬ e167 x) → (¬ e175 x) → (¬ e189 x) → (¬ e135 x) → (¬ e151 x) → e51 x → False :=
  fun p301 n308 p111 n303 n165 n167 n175 n189 n135 n151 p51 =>
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n304 : ¬ e304 x := fun p304 => c2208 h p301 p304
  let n316 : ¬ e316 x := fun p316 => c2210 h p301 p316
  c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316

theorem c2764 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e199 x) → (¬ e195 x) → (¬ e316 x) → (¬ e308 x) → e115 x → e70 x → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → e51 x → False :=
  fun n199 n195 n316 n308 p115 p70 n155 n159 n151 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n191 : ¬ e191 x := fun p191 => c1130 h p115 p191
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n167 : ¬ e167 x := fun p167 => c1124 h p115 p167
  let n165 : ¬ e165 x := fun p165 => c1123 h p115 p165
  let n127 : ¬ e127 x := fun p127 => c1114 h p115 p127
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n135 : ¬ e135 x := fun p135 => c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  let n317 : ¬ e317 x := fun p317 => c634 h p70 p317
  let n193 : ¬ e193 x := fun p193 => c628 h p70 p193
  let n189 : ¬ e189 x := fun p189 => c627 h p70 p189
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let p318 : e318 x := Classical.byContradiction fun n318 => c82 h n149 n189 n315 n151 n191 n316 n153 n193 n317 n155 n195 n318 n157 n197 n319 n159 n199 n320
  let n181 : ¬ e181 x := fun p181 => c1956 h p181 p318
  let n183 : ¬ e183 x := fun p183 => c1991 h p183 p318
  let n304 : ¬ e304 x := fun p304 => c2231 h p304 p318
  let p303 : e303 x := Classical.byContradiction fun n303 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  let n311 : ¬ e311 x := fun p311 => c2222 h p303 p311
  let n312 : ¬ e312 x := fun p312 => c2223 h p303 p312
  c79 h n133 n173 n307 n135 n175 n308 n141 n181 n311 n143 n183 n312 n157 n197 n319 n159 n199 n320

theorem c2765 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → (¬ e316 x) → (¬ e308 x) → e115 x → e70 x → (¬ e151 x) → e51 x → False :=
  fun p199 n316 n308 p115 p70 n151 p51 =>
  let n191 : ¬ e191 x := fun p191 => c1130 h p115 p191
  let n179 : ¬ e179 x := fun p179 => c1128 h p115 p179
  let n177 : ¬ e177 x := fun p177 => c1127 h p115 p177
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n167 : ¬ e167 x := fun p167 => c1124 h p115 p167
  let n165 : ¬ e165 x := fun p165 => c1123 h p115 p165
  let n139 : ¬ e139 x := fun p139 => c1118 h p115 p139
  let n127 : ¬ e127 x := fun p127 => c1114 h p115 p127
  let n123 : ¬ e123 x := fun p123 => c1112 h p115 p123
  let n121 : ¬ e121 x := fun p121 => c1111 h p115 p121
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n135 : ¬ e135 x := fun p135 => c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117
  let n189 : ¬ e189 x := fun p189 => c627 h p70 p189
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n303 : ¬ e303 x := fun p303 => c2081 h p199 p303
  let n309 : ¬ e309 x := fun p309 => c2083 h p199 p309
  let p304 : e304 x := Classical.byContradiction fun n304 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2766 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e309 x) → (¬ e308 x) → e115 x → (¬ e135 x) → e51 x → False :=
  fun p304 n309 n308 p115 n135 p51 =>
  let n179 : ¬ e179 x := fun p179 => c1128 h p115 p179
  let n177 : ¬ e177 x := fun p177 => c1127 h p115 p177
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n139 : ¬ e139 x := fun p139 => c1118 h p115 p139
  let n123 : ¬ e123 x := fun p123 => c1112 h p115 p123
  let n121 : ¬ e121 x := fun p121 => c1111 h p115 p121
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n163 : ¬ e163 x := fun p163 => c1791 h p163 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2767 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e316 x) → (¬ e308 x) → e115 x → e70 x → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → e51 x → False :=
  fun n316 n308 p115 p70 n155 n159 n151 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n191 : ¬ e191 x := fun p191 => c1130 h p115 p191
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n167 : ¬ e167 x := fun p167 => c1124 h p115 p167
  let n165 : ¬ e165 x := fun p165 => c1123 h p115 p165
  let n127 : ¬ e127 x := fun p127 => c1114 h p115 p127
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n135 : ¬ e135 x := fun p135 => c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  let n189 : ¬ e189 x := fun p189 => c627 h p70 p189
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n199 : ¬ e199 x := fun p199 => c2765 h p199 n316 n308 p115 p70 n151 p51
  let p195 : e195 x := Classical.byContradiction fun n195 => c2764 h n199 n195 n316 n308 p115 p70 n155 n159 n151 p51
  let n181 : ¬ e181 x := fun p181 => c1940 h p181 p195
  let n183 : ¬ e183 x := fun p183 => c1972 h p183 p195
  let n309 : ¬ e309 x := fun p309 => c2070 h p195 p309
  let n311 : ¬ e311 x := fun p311 => c2071 h p195 p311
  let n304 : ¬ e304 x := fun p304 => c2766 h p304 n309 n308 p115 n135 p51
  let p303 : e303 x := Classical.byContradiction fun n303 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  let n312 : ¬ e312 x := fun p312 => c2223 h p303 p312
  c79 h n133 n173 n307 n135 n175 n308 n141 n181 n311 n143 n183 n312 n157 n197 n319 n159 n199 n320

theorem c2768 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → e115 x → e70 x → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → e51 x → False :=
  fun n308 p115 p70 n155 n159 n151 p51 =>
  let n179 : ¬ e179 x := fun p179 => c1128 h p115 p179
  let n177 : ¬ e177 x := fun p177 => c1127 h p115 p177
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n139 : ¬ e139 x := fun p139 => c1118 h p115 p139
  let n123 : ¬ e123 x := fun p123 => c1112 h p115 p123
  let n121 : ¬ e121 x := fun p121 => c1111 h p115 p121
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n135 : ¬ e135 x := fun p135 => c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let p316 : e316 x := Classical.byContradiction fun n316 => c2767 h n316 n308 p115 p70 n155 n159 n151 p51
  let n161 : ¬ e161 x := fun p161 => c1788 h p161 p316
  let n163 : ¬ e163 x := fun p163 => c1793 h p163 p316
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let n309 : ¬ e309 x := fun p309 => c2247 h p309 p316
  let n310 : ¬ e310 x := fun p310 => c2249 h p310 p316
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2769 {x : ℕ → ℤ} (h : OddEvenBad x) : e15 x → (¬ e11 x) → (¬ e10 x) → (¬ e13 x) → False :=
  fun p15 n11 n10 n13 =>
  let n6 : ¬ e6 x := fun p6 => c90 h p6 p15
  let n7 : ¬ e7 x := fun p7 => c92 h p7 p15
  let n9 : ¬ e9 x := fun p9 => c95 h p9 p15
  let n12 : ¬ e12 x := fun p12 => c97 h p12 p15
  let p2 : e2 x := Classical.byContradiction fun n2 => c3 h n2 n6 n10 n11 n12
  let n1 : ¬ e1 x := fun p1 => c83 h p1 p2
  let n3 : ¬ e3 x := fun p3 => c84 h p2 p3
  let p8 : e8 x := Classical.byContradiction fun n8 => c2 h n1 n6 n7 n8 n9
  let p14 : e14 x := Classical.byContradiction fun n14 => c4 h n3 n7 n10 n13 n14
  c94 h p8 p14

theorem c2770 {x : ℕ → ℤ} (h : OddEvenBad x) : e14 x → (¬ e11 x) → (¬ e10 x) → (¬ e13 x) → False :=
  fun p14 n11 n10 n13 =>
  let n15 : ¬ e15 x := fun p15 => c2769 h p15 n11 n10 n13
  let n8 : ¬ e8 x := fun p8 => c94 h p8 p14
  let n12 : ¬ e12 x := fun p12 => c96 h p12 p14
  let p4 : e4 x := Classical.byContradiction fun n4 => c5 h n4 n8 n11 n13 n15
  let n2 : ¬ e2 x := fun p2 => c85 h p2 p4
  let n6 : ¬ e6 x := fun p6 => c87 h p4 p6
  c3 h n2 n6 n10 n11 n12

theorem c2771 {x : ℕ → ℤ} (h : OddEvenBad x) : e4 x → (¬ e12 x) → (¬ e11 x) → (¬ e10 x) → False :=
  fun p4 n12 n11 n10 =>
  let n2 : ¬ e2 x := fun p2 => c85 h p2 p4
  let n6 : ¬ e6 x := fun p6 => c87 h p4 p6
  c3 h n2 n6 n10 n11 n12

theorem c2772 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e12 x) → (¬ e11 x) → (¬ e10 x) → (¬ e13 x) → False :=
  fun n12 n11 n10 n13 =>
  let n14 : ¬ e14 x := fun p14 => c2770 h p14 n11 n10 n13
  let n15 : ¬ e15 x := fun p15 => c2769 h p15 n11 n10 n13
  let n4 : ¬ e4 x := fun p4 => c2771 h p4 n12 n11 n10
  let p8 : e8 x := Classical.byContradiction fun n8 => c5 h n4 n8 n11 n13 n15
  let n6 : ¬ e6 x := fun p6 => c89 h p6 p8
  let n7 : ¬ e7 x := fun p7 => c91 h p7 p8
  let p2 : e2 x := Classical.byContradiction fun n2 => c3 h n2 n6 n10 n11 n12
  let p3 : e3 x := Classical.byContradiction fun n3 => c4 h n3 n7 n10 n13 n14
  c84 h p2 p3

theorem c2773 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e11 x) → (¬ e10 x) → (¬ e13 x) → False :=
  fun n11 n10 n13 =>
  let n15 : ¬ e15 x := fun p15 => c2769 h p15 n11 n10 n13
  let n14 : ¬ e14 x := fun p14 => c2770 h p14 n11 n10 n13
  let p12 : e12 x := Classical.byContradiction fun n12 => c2772 h n12 n11 n10 n13
  let n8 : ¬ e8 x := fun p8 => c93 h p8 p12
  let p4 : e4 x := Classical.byContradiction fun n4 => c5 h n4 n8 n11 n13 n15
  let n3 : ¬ e3 x := fun p3 => c86 h p3 p4
  let n7 : ¬ e7 x := fun p7 => c88 h p4 p7
  c4 h n3 n7 n10 n13 n14

theorem c2774 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → (¬ e296 x) → (¬ e95 x) → (¬ e111 x) → e308 x → (¬ e191 x) → (¬ e175 x) → (¬ e167 x) → (¬ e165 x) → (¬ e189 x) → e51 x → False :=
  fun p11 n296 n95 n111 p308 n191 n175 n167 n165 n189 p51 =>
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n93 : ¬ e93 x := fun p93 => c401 h p51 p93
  let n85 : ¬ e85 x := fun p85 => c2302 h p11 p85 p308
  let n87 : ¬ e87 x := fun p87 => c2303 h p11 p87 p308
  c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296

theorem c2775 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e296 x) → (¬ e95 x) → (¬ e111 x) → (¬ e13 x) → e308 x → (¬ e191 x) → (¬ e175 x) → (¬ e167 x) → (¬ e165 x) → (¬ e189 x) → e51 x → False :=
  fun n296 n95 n111 n13 p308 n191 n175 n167 n165 n189 p51 =>
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n93 : ¬ e93 x := fun p93 => c401 h p51 p93
  let n11 : ¬ e11 x := fun p11 => c2774 h p11 n296 n95 n111 p308 n191 n175 n167 n165 n189 p51
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let n85 : ¬ e85 x := fun p85 => c2273 h p10 p85 p308
  let n87 : ¬ e87 x := fun p87 => c2274 h p10 p87 p308
  c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296

theorem c2776 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → (¬ e268 x) → (¬ e264 x) → (¬ e95 x) → (¬ e111 x) → (¬ e276 x) → e308 x → (¬ e127 x) → e70 x → (¬ e151 x) → e51 x → False :=
  fun p10 n268 n264 n95 n111 n276 p308 n127 p70 n151 p51 =>
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n135 : ¬ e135 x := fun p135 => c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n93 : ¬ e93 x := fun p93 => c401 h p51 p93
  let n85 : ¬ e85 x := fun p85 => c2273 h p10 p85 p308
  let n87 : ¬ e87 x := fun p87 => c2274 h p10 p87 p308
  let n263 : ¬ e263 x := fun p263 => c2290 h p10 p263 p308
  let n267 : ¬ e267 x := fun p267 => c2291 h p10 p267 p308
  c60 h n85 n125 n263 n87 n127 n264 n93 n133 n267 n95 n135 n268 n109 n149 n275 n111 n151 n276

theorem c2777 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e34 x) → (¬ e171 x) → (¬ e111 x) → (¬ e276 x) → (¬ e13 x) → e308 x → (¬ e191 x) → (¬ e175 x) → (¬ e167 x) → (¬ e165 x) → (¬ e127 x) → e70 x → (¬ e151 x) → e51 x → False :=
  fun n95 n34 n171 n111 n276 n13 p308 n191 n175 n167 n165 n127 p70 n151 p51 =>
  let n285 : ¬ e285 x := fun p285 => c2181 h p285 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n245 : ¬ e245 x := fun p245 => c2146 h p245 p308
  let n244 : ¬ e244 x := fun p244 => c2145 h p244 p308
  let n243 : ¬ e243 x := fun p243 => c2143 h p243 p308
  let n242 : ¬ e242 x := fun p242 => c2142 h p242 p308
  let n241 : ¬ e241 x := fun p241 => c2141 h p241 p308
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n189 : ¬ e189 x := fun p189 => c627 h p70 p189
  let p296 : e296 x := Classical.byContradiction fun n296 => c2775 h n296 n95 n111 n13 p308 n191 n175 n167 n165 n189 p51
  let n246 : ¬ e246 x := fun p246 => c2148 h p246 p296
  let n286 : ¬ e286 x := fun p286 => c2183 h p286 p296
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n268 : ¬ e268 x := fun p268 => c2725 h p268 p296 p308
  let n10 : ¬ e10 x := fun p10 => c2776 h p10 n268 n264 n95 n111 n276 p308 n127 p70 n151 p51
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n22 : ¬ e22 x := fun p22 => c2293 h p11 p22 p308
  let n25 : ¬ e25 x := fun p25 => c2294 h p11 p25 p308
  let n28 : ¬ e28 x := fun p28 => c2295 h p11 p28 p308
  let n31 : ¬ e31 x := fun p31 => c2298 h p11 p31 p308
  let n85 : ¬ e85 x := fun p85 => c2302 h p11 p85 p308
  let n87 : ¬ e87 x := fun p87 => c2303 h p11 p87 p308
  let p37 : e37 x := Classical.byContradiction fun n37 => c50 h n22 n161 n241 n25 n163 n242 n28 n165 n243 n31 n167 n244 n34 n169 n245 n37 n171 n246
  let n81 : ¬ e81 x := fun p81 => c167 h p37 p81
  let n83 : ¬ e83 x := fun p83 => c168 h p37 p83
  let n89 : ¬ e89 x := fun p89 => c169 h p37 p89
  let n91 : ¬ e91 x := fun p91 => c170 h p37 p91
  c66 h n81 n161 n281 n83 n163 n282 n85 n165 n283 n87 n167 n284 n89 n169 n285 n91 n171 n286

theorem c2778 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e13 x) → e308 x → False :=
  fun p95 n13 p308 =>
  let n10 : ¬ e10 x := fun p10 => c2277 h p10 p95 p308
  let n11 : ¬ e11 x := fun p11 => c2306 h p11 p95 p308
  c2773 h n11 n10 n13

theorem c2779 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e276 x) → (¬ e13 x) → e308 x → (¬ e191 x) → (¬ e175 x) → (¬ e167 x) → (¬ e165 x) → (¬ e127 x) → e70 x → (¬ e151 x) → e51 x → False :=
  fun n111 n276 n13 p308 n191 n175 n167 n165 n127 p70 n151 p51 =>
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let n189 : ¬ e189 x := fun p189 => c627 h p70 p189
  let p296 : e296 x := Classical.byContradiction fun n296 => c2775 h n296 n95 n111 n13 p308 n191 n175 n167 n165 n189 p51
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n268 : ¬ e268 x := fun p268 => c2725 h p268 p296 p308
  let n10 : ¬ e10 x := fun p10 => c2776 h p10 n268 n264 n95 n111 n276 p308 n127 p70 n151 p51
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n34 : ¬ e34 x := fun p34 => c2299 h p11 p34 p308
  let n171 : ¬ e171 x := fun p171 => c2313 h p11 p171 p308
  c2777 h n95 n34 n171 n111 n276 n13 p308 n191 n175 n167 n165 n127 p70 n151 p51

theorem c2780 {x : ℕ → ℤ} (h : OddEvenBad x) : e111 x → (¬ e95 x) → (¬ e289 x) → (¬ e288 x) → (¬ e287 x) → (¬ e285 x) → (¬ e284 x) → (¬ e283 x) → (¬ e282 x) → (¬ e281 x) → (¬ e169 x) → (¬ e163 x) → (¬ e161 x) → (¬ e179 x) → (¬ e177 x) → (¬ e175 x) → (¬ e167 x) → (¬ e165 x) → e51 x → False :=
  fun p111 n95 n289 n288 n287 n285 n284 n283 n282 n281 n169 n163 n161 n179 n177 n175 n167 n165 p51 =>
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n93 : ¬ e93 x := fun p93 => c401 h p51 p93
  let n81 : ¬ e81 x := fun p81 => c761 h p81 p111
  let n83 : ¬ e83 x := fun p83 => c765 h p83 p111
  let n85 : ¬ e85 x := fun p85 => c770 h p85 p111
  let n87 : ¬ e87 x := fun p87 => c776 h p87 p111
  let n89 : ¬ e89 x := fun p89 => c782 h p89 p111
  let n91 : ¬ e91 x := fun p91 => c783 h p91 p111
  let n97 : ¬ e97 x := fun p97 => c906 h p97 p111
  let n99 : ¬ e99 x := fun p99 => c911 h p99 p111
  let n171 : ¬ e171 x := fun p171 => c1062 h p111 p171
  let p286 : e286 x := Classical.byContradiction fun n286 => c66 h n81 n161 n281 n83 n163 n282 n85 n165 n283 n87 n167 n284 n89 n169 n285 n91 n171 n286
  let p290 : e290 x := Classical.byContradiction fun n290 => c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290
  c2182 h p286 p290

theorem c2781 {x : ℕ → ℤ} (h : OddEvenBad x) : e115 x → e70 x → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → e51 x → False :=
  fun p115 p70 n155 n159 n151 p51 =>
  let n189 : ¬ e189 x := fun p189 => c627 h p70 p189
  let n127 : ¬ e127 x := fun p127 => c1114 h p115 p127
  let n165 : ¬ e165 x := fun p165 => c1123 h p115 p165
  let n167 : ¬ e167 x := fun p167 => c1124 h p115 p167
  let n175 : ¬ e175 x := fun p175 => c1126 h p115 p175
  let n177 : ¬ e177 x := fun p177 => c1127 h p115 p177
  let n179 : ¬ e179 x := fun p179 => c1128 h p115 p179
  let n191 : ¬ e191 x := fun p191 => c1130 h p115 p191
  let p308 : e308 x := Classical.byContradiction fun n308 => c2768 h n308 p115 p70 n155 n159 n151 p51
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
  let n13 : ¬ e13 x := fun p13 => c2329 h p13 p115 p308
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let n111 : ¬ e111 x := fun p111 => c2780 h p111 n95 n289 n288 n287 n285 n284 n283 n282 n281 n169 n163 n161 n179 n177 n175 n167 n165 p51
  let p296 : e296 x := Classical.byContradiction fun n296 => c2775 h n296 n95 n111 n13 p308 n191 n175 n167 n165 n189 p51
  let p276 : e276 x := Classical.byContradiction fun n276 => c2779 h n111 n276 n13 p308 n191 n175 n167 n165 n127 p70 n151 p51
  c2169 h p276 p296

theorem c2782 {x : ℕ → ℤ} (h : OddEvenBad x) : e276 x → (¬ e111 x) → (¬ e13 x) → e308 x → (¬ e189 x) → e51 x → False :=
  fun p276 n111 n13 p308 n189 p51 =>
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n191 : ¬ e191 x := fun p191 => c2041 h p191 p276
  let n296 : ¬ e296 x := fun p296 => c2169 h p276 p296
  c2775 h n296 n95 n111 n13 p308 n191 n175 n167 n165 n189 p51

theorem c2783 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e276 x) → (¬ e111 x) → e70 x → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → e51 x → False :=
  fun p191 n276 n111 p70 n155 n159 n151 p51 =>
  let n115 : ¬ e115 x := fun p115 => c2781 h p115 p70 n155 n159 n151 p51
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n119 : ¬ e119 x := fun p119 => c1163 h p119 p191
  let n278 : ¬ e278 x := fun p278 => c2042 h p191 p278
  let n280 : ¬ e280 x := fun p280 => c2043 h p191 p280
  c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280

theorem c2784 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e13 x) → e308 x → e70 x → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → e51 x → False :=
  fun n111 n13 p308 p70 n155 n159 n151 p51 =>
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n115 : ¬ e115 x := fun p115 => c2781 h p115 p70 n155 n159 n151 p51
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n189 : ¬ e189 x := fun p189 => c627 h p70 p189
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n276 : ¬ e276 x := fun p276 => c2782 h p276 n111 n13 p308 n189 p51
  let n191 : ¬ e191 x := fun p191 => c2783 h p191 n276 n111 p70 n155 n159 n151 p51
  let p127 : e127 x := Classical.byContradiction fun n127 => c2779 h n111 n276 n13 p308 n191 n175 n167 n165 n127 p70 n151 p51
  let n119 : ¬ e119 x := fun p119 => c1149 h p119 p127
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280

theorem c2785 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e13 x) → e308 x → e70 x → (¬ e155 x) → (¬ e159 x) → (¬ e151 x) → e51 x → False :=
  fun n13 p308 p70 n155 n159 n151 p51 =>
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
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let p111 : e111 x := Classical.byContradiction fun n111 => c2784 h n111 n13 p308 p70 n155 n159 n151 p51
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  c2780 h p111 n95 n289 n288 n287 n285 n284 n283 n282 n281 n169 n163 n161 n179 n177 n175 n167 n165 p51

theorem c2786 {x : ℕ → ℤ} (h : OddEvenBad x) : e111 x → (¬ e179 x) → e308 x → e51 x → False :=
  fun p111 n179 p308 p51 =>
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
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n95 : ¬ e95 x := fun p95 => c851 h p95 p111
  c2780 h p111 n95 n289 n288 n287 n285 n284 n283 n282 n281 n169 n163 n161 n179 n177 n175 n167 n165 p51

theorem c2787 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → e13 x → e308 x → e51 x → False :=
  fun n95 p13 p308 p51 =>
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n111 : ¬ e111 x := fun p111 => c2786 h p111 n179 p308 p51
  let n191 : ¬ e191 x := fun p191 => c2346 h p13 p191 p308
  let n99 : ¬ e99 x := fun p99 => c2325 h p13 p99 p308
  let n97 : ¬ e97 x := fun p97 => c2324 h p13 p97 p308
  let n87 : ¬ e87 x := fun p87 => c2321 h p13 p87 p308
  let n85 : ¬ e85 x := fun p85 => c2320 h p13 p85 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n93 : ¬ e93 x := fun p93 => c401 h p51 p93
  let p290 : e290 x := Classical.byContradiction fun n290 => c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  c2193 h p290 p296

theorem c2791 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → (¬ e187 x) → (¬ e183 x) → (¬ e121 x) → (¬ e123 x) → e308 x → (¬ e141 x) → False :=
  fun p155 n187 n183 n121 n123 p308 n141 =>
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n143 : ¬ e143 x := fun p143 => c1566 h p143 p155
  let n145 : ¬ e145 x := fun p145 => c1596 h p145 p155
  let n147 : ¬ e147 x := fun p147 => c1620 h p147 p155
  let n181 : ¬ e181 x := fun p181 => c1732 h p155 p181
  let n185 : ¬ e185 x := fun p185 => c1733 h p155 p185
  let n311 : ¬ e311 x := fun p311 => c1740 h p155 p311
  let n313 : ¬ e313 x := fun p313 => c1741 h p155 p313
  c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314

theorem c2793 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e185 x) → (¬ e147 x) → (¬ e313 x) → (¬ e311 x) → (¬ e181 x) → (¬ e143 x) → (¬ e187 x) → (¬ e183 x) → (¬ e121 x) → e13 x → e308 x → (¬ e141 x) → False :=
  fun n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141 =>
  let n123 : ¬ e123 x := fun p123 => c2331 h p13 p123 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n107 : ¬ e107 x := fun p107 => c2327 h p13 p107 p308
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let p145 : e145 x := Classical.byContradiction fun n145 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  let n101 : ¬ e101 x := fun p101 => c929 h p101 p145
  let n105 : ¬ e105 x := fun p105 => c1019 h p105 p145
  let n293 : ¬ e293 x := fun p293 => c1610 h p145 p293
  let n292 : ¬ e292 x := fun p292 => c2339 h p13 p145 p292
  let n294 : ¬ e294 x := fun p294 => c2340 h p13 p145 p294
  let n291 : ¬ e291 x := fun p291 => c2688 h p145 p291 p308
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c2797 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e185 x) → (¬ e139 x) → (¬ e159 x) → (¬ e187 x) → (¬ e319 x) → (¬ e179 x) → e308 x → e51 x → False :=
  fun p143 n185 n139 n159 n187 n319 n179 p308 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n309 : ¬ e309 x := fun p309 => c2240 h p308 p309
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n147 : ¬ e147 x := fun p147 => c1562 h p143 p147
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let n199 : ¬ e199 x := fun p199 => c2683 h p143 p199 p308
  c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320

theorem c2811 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → e13 x → e308 x → e51 x → False :=
  fun p155 p13 p308 p51 =>
  let p95 : e95 x := Classical.byContradiction fun n95 => c2787 h n95 p13 p308 p51
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n111 : ¬ e111 x := fun p111 => c2786 h p111 n179 p308 p51
  let n191 : ¬ e191 x := fun p191 => c2346 h p13 p191 p308
  let n123 : ¬ e123 x := fun p123 => c2331 h p13 p123 p308
  let n119 : ¬ e119 x := fun p119 => c2330 h p13 p119 p308
  let n99 : ¬ e99 x := fun p99 => c2325 h p13 p99 p308
  let n97 : ¬ e97 x := fun p97 => c2324 h p13 p97 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n107 : ¬ e107 x := fun p107 => c2327 h p13 p107 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n185 : ¬ e185 x := fun p185 => c1733 h p155 p185
  let n187 : ¬ e187 x := fun p187 => c1734 h p155 p187
  let p183 : e183 x := Classical.byContradiction fun n183 => c2791 h p155 n187 n183 n121 n123 p308 n141
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n293 : ¬ e293 x := fun p293 => c1982 h p183 p293
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n299 : ¬ e299 x := fun p299 => c1986 h p183 p299
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n105 : ¬ e105 x := fun p105 => c2641 h p105 p183 p308
  let n113 : ¬ e113 x := fun p113 => c2647 h p113 p183 p308
  let p296 : e296 x := Classical.byContradiction fun n296 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  let p290 : e290 x := Classical.byContradiction fun n290 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  c2193 h p290 p296

theorem c2812 {x : ℕ → ℤ} (h : OddEvenBad x) : e183 x → e13 x → e308 x → e51 x → False :=
  fun p183 p13 p308 p51 =>
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n111 : ¬ e111 x := fun p111 => c2786 h p111 n179 p308 p51
  let n191 : ¬ e191 x := fun p191 => c2346 h p13 p191 p308
  let n119 : ¬ e119 x := fun p119 => c2330 h p13 p119 p308
  let n99 : ¬ e99 x := fun p99 => c2325 h p13 p99 p308
  let n97 : ¬ e97 x := fun p97 => c2324 h p13 p97 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n107 : ¬ e107 x := fun p107 => c2327 h p13 p107 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n293 : ¬ e293 x := fun p293 => c1982 h p183 p293
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n299 : ¬ e299 x := fun p299 => c1986 h p183 p299
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n105 : ¬ e105 x := fun p105 => c2641 h p105 p183 p308
  let n113 : ¬ e113 x := fun p113 => c2647 h p113 p183 p308
  let p296 : e296 x := Classical.byContradiction fun n296 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  let p290 : e290 x := Classical.byContradiction fun n290 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  c2193 h p290 p296

theorem c2813 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e317 x) → (¬ e185 x) → (¬ e199 x) → (¬ e193 x) → (¬ e195 x) → (¬ e187 x) → e13 x → e308 x → e51 x → False :=
  fun p143 n317 n185 n199 n193 n195 n187 p13 p308 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n155 : ¬ e155 x := fun p155 => c2811 h p155 p13 p308 p51
  let n191 : ¬ e191 x := fun p191 => c2346 h p13 p191 p308
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n316 : ¬ e316 x := fun p316 => c2244 h p308 p316
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n159 : ¬ e159 x := fun p159 => c1568 h p143 p159
  let n319 : ¬ e319 x := fun p319 => c1583 h p143 p319
  let p139 : e139 x := Classical.byContradiction fun n139 => c2797 h p143 n185 n139 n159 n187 n319 n179 p308 p51
  let p151 : e151 x := Classical.byContradiction fun n151 => c82 h n149 n189 n315 n151 n191 n316 n153 n193 n317 n155 n195 n318 n157 n197 n319 n159 n199 n320
  c1470 h p139 p151

theorem c2814 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → (¬ e143 x) → (¬ e264 x) → (¬ e113 x) → e13 x → e308 x → e51 x → False :=
  fun p311 n143 n264 n113 p13 p308 p51 =>
  let n155 : ¬ e155 x := fun p155 => c2811 h p155 p13 p308 p51
  let n263 : ¬ e263 x := fun p263 => c2350 h p13 p263 p308
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n87 : ¬ e87 x := fun p87 => c2321 h p13 p87 p308
  let n85 : ¬ e85 x := fun p85 => c2320 h p13 p85 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n101 : ¬ e101 x := fun p101 => c946 h p101 p311
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n272 : ¬ e272 x := fun p272 => c2167 h p272 p311
  let n278 : ¬ e278 x := fun p278 => c2172 h p278 p311
  let n277 : ¬ e277 x := fun p277 => c2727 h p277 p308 p311
  c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278

theorem c2816 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e311 x) → (¬ e181 x) → (¬ e185 x) → (¬ e193 x) → (¬ e195 x) → (¬ e187 x) → e13 x → e308 x → e51 x → False :=
  fun n143 n311 n181 n185 n193 n195 n187 p13 p308 p51 =>
  let n183 : ¬ e183 x := fun p183 => c2812 h p183 p13 p308 p51
  let n155 : ¬ e155 x := fun p155 => c2811 h p155 p13 p308 p51
  let p95 : e95 x := Classical.byContradiction fun n95 => c2787 h n95 p13 p308 p51
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n123 : ¬ e123 x := fun p123 => c2331 h p13 p123 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let p317 : e317 x := Classical.byContradiction fun n317 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n145 : ¬ e145 x := fun p145 => c1612 h p145 p317
  let n147 : ¬ e147 x := fun p147 => c1629 h p147 p317
  let n313 : ¬ e313 x := fun p313 => c2252 h p313 p317
  c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314

theorem c2817 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e185 x) → (¬ e199 x) → (¬ e193 x) → (¬ e195 x) → (¬ e187 x) → e13 x → e308 x → e51 x → False :=
  fun p143 n185 n199 n193 n195 n187 p13 p308 p51 =>
  let n317 : ¬ e317 x := fun p317 => c1582 h p143 p317
  c2813 h p143 n317 n185 n199 n193 n195 n187 p13 p308 p51

theorem c2818 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → (¬ e143 x) → e13 x → e308 x → e51 x → False :=
  fun p311 n143 p13 p308 p51 =>
  let p95 : e95 x := Classical.byContradiction fun n95 => c2787 h n95 p13 p308 p51
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n261 : ¬ e261 x := fun p261 => c2349 h p13 p261 p308
  let n123 : ¬ e123 x := fun p123 => c2331 h p13 p123 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n107 : ¬ e107 x := fun p107 => c2327 h p13 p107 p308
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n101 : ¬ e101 x := fun p101 => c946 h p101 p311
  let n147 : ¬ e147 x := fun p147 => c1628 h p147 p311
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n272 : ¬ e272 x := fun p272 => c2167 h p272 p311
  let n274 : ¬ e274 x := fun p274 => c2168 h p274 p311
  let n113 : ¬ e113 x := fun p113 => c2651 h p113 p308 p311
  let n105 : ¬ e105 x := fun p105 => c2643 h p105 p308 p311
  let n145 : ¬ e145 x := fun p145 => c2691 h p145 p308 p311
  let n273 : ¬ e273 x := fun p273 => c2726 h p273 p308 p311
  let p264 : e264 x := Classical.byContradiction fun n264 => c2814 h p311 n143 n264 n113 p13 p308 p51
  let p262 : e262 x := Classical.byContradiction fun n262 => c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274
  c2153 h p262 p264

theorem c2819 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e185 x) → (¬ e199 x) → (¬ e193 x) → (¬ e195 x) → (¬ e187 x) → e13 x → e308 x → e51 x → False :=
  fun n185 n199 n193 n195 n187 p13 p308 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n155 : ¬ e155 x := fun p155 => c2811 h p155 p13 p308 p51
  let n191 : ¬ e191 x := fun p191 => c2346 h p13 p191 p308
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n316 : ¬ e316 x := fun p316 => c2244 h p308 p316
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n309 : ¬ e309 x := fun p309 => c2240 h p308 p309
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n143 : ¬ e143 x := fun p143 => c2817 h p143 n185 n199 n193 n195 n187 p13 p308 p51
  let n311 : ¬ e311 x := fun p311 => c2818 h p311 n143 p13 p308 p51
  let p181 : e181 x := Classical.byContradiction fun n181 => c2816 h n143 n311 n181 n185 n193 n195 n187 p13 p308 p51
  let n147 : ¬ e147 x := fun p147 => c1623 h p147 p181
  let n159 : ¬ e159 x := fun p159 => c1767 h p159 p181
  let n313 : ¬ e313 x := fun p313 => c1953 h p181 p313
  let n317 : ¬ e317 x := fun p317 => c1955 h p181 p317
  let n319 : ¬ e319 x := fun p319 => c1957 h p181 p319
  let n145 : ¬ e145 x := fun p145 => c2685 h p145 p181 p308
  let p139 : e139 x := Classical.byContradiction fun n139 => c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320
  let p151 : e151 x := Classical.byContradiction fun n151 => c82 h n149 n189 n315 n151 n191 n316 n153 n193 n317 n155 n195 n318 n157 n197 n319 n159 n199 n320
  c1470 h p139 p151

theorem c2820 {x : ℕ → ℤ} (h : OddEvenBad x) : e185 x → (¬ e193 x) → (¬ e195 x) → e13 x → e308 x → e51 x → False :=
  fun p185 n193 n195 p13 p308 p51 =>
  let n183 : ¬ e183 x := fun p183 => c2812 h p183 p13 p308 p51
  let n155 : ¬ e155 x := fun p155 => c2811 h p155 p13 p308 p51
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n143 : ¬ e143 x := fun p143 => c1574 h p143 p185
  let n181 : ¬ e181 x := fun p181 => c1935 h p181 p185
  let n317 : ¬ e317 x := fun p317 => c2008 h p185 p317
  let n311 : ¬ e311 x := fun p311 => c2818 h p311 n143 p13 p308 p51
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c2821 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e185 x) → (¬ e193 x) → e51 x → (¬ e195 x) → (¬ e187 x) → e13 x → e308 x → False :=
  fun n185 n193 p51 n195 n187 p13 p308 =>
  let p199 : e199 x := Classical.byContradiction fun n199 => c2819 h n185 n199 n193 n195 n187 p13 p308 p51
  let n181 : ¬ e181 x := fun p181 => c1942 h p181 p199
  let n311 : ¬ e311 x := fun p311 => c2084 h p199 p311
  let n143 : ¬ e143 x := fun p143 => c2683 h p143 p199 p308
  c2816 h n143 n311 n181 n185 n193 n195 n187 p13 p308 p51

theorem c2822 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e193 x) → (¬ e195 x) → (¬ e187 x) → e13 x → e308 x → e51 x → False :=
  fun n193 n195 n187 p13 p308 p51 =>
  let n185 : ¬ e185 x := fun p185 => c2820 h p185 n193 n195 p13 p308 p51
  c2821 h n185 n193 p51 n195 n187 p13 p308

theorem c2823 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e187 x) → e13 x → e308 x → e51 x → False :=
  fun p193 n187 p13 p308 p51 =>
  let n183 : ¬ e183 x := fun p183 => c2812 h p183 p13 p308 p51
  let p95 : e95 x := Classical.byContradiction fun n95 => c2787 h n95 p13 p308 p51
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n123 : ¬ e123 x := fun p123 => c2331 h p13 p123 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n107 : ¬ e107 x := fun p107 => c2327 h p13 p107 p308
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n101 : ¬ e101 x := fun p101 => c937 h p101 p193
  let n105 : ¬ e105 x := fun p105 => c1023 h p105 p193
  let n143 : ¬ e143 x := fun p143 => c1576 h p143 p193
  let n145 : ¬ e145 x := fun p145 => c1600 h p145 p193
  let n147 : ¬ e147 x := fun p147 => c1625 h p147 p193
  let n181 : ¬ e181 x := fun p181 => c1939 h p181 p193
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n292 : ¬ e292 x := fun p292 => c2058 h p193 p292
  let n294 : ¬ e294 x := fun p294 => c2059 h p193 p294
  let n311 : ¬ e311 x := fun p311 => c2818 h p311 n143 p13 p308 p51
  let p313 : e313 x := Classical.byContradiction fun n313 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  let n291 : ¬ e291 x := fun p291 => c2196 h p291 p313
  let n293 : ¬ e293 x := fun p293 => c2201 h p293 p313
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c2824 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e187 x) → e13 x → e308 x → e51 x → False :=
  fun n187 p13 p308 p51 =>
  let n183 : ¬ e183 x := fun p183 => c2812 h p183 p13 p308 p51
  let p95 : e95 x := Classical.byContradiction fun n95 => c2787 h n95 p13 p308 p51
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n193 : ¬ e193 x := fun p193 => c2823 h p193 n187 p13 p308 p51
  let p195 : e195 x := Classical.byContradiction fun n195 => c2822 h n193 n195 n187 p13 p308 p51
  let n181 : ¬ e181 x := fun p181 => c1940 h p181 p195
  let n185 : ¬ e185 x := fun p185 => c2004 h p185 p195
  let n311 : ¬ e311 x := fun p311 => c2071 h p195 p311
  let n313 : ¬ e313 x := fun p313 => c2072 h p195 p313
  let n143 : ¬ e143 x := fun p143 => c2682 h p143 p195 p308
  let n147 : ¬ e147 x := fun p147 => c2692 h p147 p195 p308
  c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141

theorem c2825 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e308 x → e51 x → False :=
  fun p13 p308 p51 =>
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n127 : ¬ e127 x := fun p127 => c2333 h p13 p127 p308
  let n155 : ¬ e155 x := fun p155 => c2811 h p155 p13 p308 p51
  let n183 : ¬ e183 x := fun p183 => c2812 h p183 p13 p308 p51
  let p187 : e187 x := Classical.byContradiction fun n187 => c2824 h n187 p13 p308 p51
  let n181 : ¬ e181 x := fun p181 => c1937 h p181 p187
  let n193 : ¬ e193 x := fun p193 => c2012 h p187 p193
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n311 : ¬ e311 x := fun p311 => c2017 h p187 p311
  let n317 : ¬ e317 x := fun p317 => c2018 h p187 p317
  let n143 : ¬ e143 x := fun p143 => c2680 h p143 p187 p308
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c2826 {x : ℕ → ℤ} (h : OddEvenBad x) : e187 x → e308 x → e51 x → False :=
  fun p187 p308 p51 =>
  let n13 : ¬ e13 x := fun p13 => c2825 h p13 p308 p51
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n303 : ¬ e303 x := fun p303 => c2221 h p303 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n155 : ¬ e155 x := fun p155 => c1734 h p155 p187
  let n181 : ¬ e181 x := fun p181 => c1937 h p181 p187
  let n183 : ¬ e183 x := fun p183 => c1969 h p183 p187
  let n193 : ¬ e193 x := fun p193 => c2012 h p187 p193
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n311 : ¬ e311 x := fun p311 => c2017 h p187 p311
  let n317 : ¬ e317 x := fun p317 => c2018 h p187 p317
  let n143 : ¬ e143 x := fun p143 => c2680 h p143 p187 p308
  let p127 : e127 x := Classical.byContradiction fun n127 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n67 : ¬ e67 x := fun p67 => c586 h p67 p127
  let n73 : ¬ e73 x := fun p73 => c659 h p73 p127
  let n79 : ¬ e79 x := fun p79 => c726 h p79 p127
  let n151 : ¬ e151 x := fun p151 => c1281 h p127 p151
  let n159 : ¬ e159 x := fun p159 => c1285 h p127 p159
  let n236 : ¬ e236 x := fun p236 => c1293 h p127 p236
  let n238 : ¬ e238 x := fun p238 => c1294 h p127 p238
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let p70 : e70 x := Classical.byContradiction fun n70 => c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240
  c2785 h n13 p308 p70 n155 n159 n151 p51

theorem c2828 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → (¬ e183 x) → (¬ e187 x) → e308 x → (¬ e141 x) → False :=
  fun p155 n183 n187 p308 n141 =>
  let n121 : ¬ e121 x := fun p121 => c1199 h p121 p155
  let n123 : ¬ e123 x := fun p123 => c1221 h p123 p155
  c2791 h p155 n187 n183 n121 n123 p308 n141

theorem c2829 {x : ℕ → ℤ} (h : OddEvenBad x) : e123 x → (¬ e70 x) → (¬ e155 x) → e51 x → False :=
  fun p123 n70 n155 p51 =>
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n67 : ¬ e67 x := fun p67 => c584 h p67 p123
  let n73 : ¬ e73 x := fun p73 => c657 h p73 p123
  let n79 : ¬ e79 x := fun p79 => c724 h p79 p123
  let n151 : ¬ e151 x := fun p151 => c1219 h p123 p151
  let n159 : ¬ e159 x := fun p159 => c1223 h p123 p159
  let n236 : ¬ e236 x := fun p236 => c1234 h p123 p236
  let n238 : ¬ e238 x := fun p238 => c1235 h p123 p238
  let n240 : ¬ e240 x := fun p240 => c1236 h p123 p240
  c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240

theorem c2831 {x : ℕ → ℤ} (h : OddEvenBad x) : e121 x → (¬ e155 x) → (¬ e70 x) → e51 x → False :=
  fun p121 n155 n70 p51 =>
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n67 : ¬ e67 x := fun p67 => c583 h p67 p121
  let n73 : ¬ e73 x := fun p73 => c656 h p73 p121
  let n79 : ¬ e79 x := fun p79 => c723 h p79 p121
  let n151 : ¬ e151 x := fun p151 => c1198 h p121 p151
  let n159 : ¬ e159 x := fun p159 => c1200 h p121 p159
  let n236 : ¬ e236 x := fun p236 => c1204 h p121 p236
  let n238 : ¬ e238 x := fun p238 => c1205 h p121 p238
  let n240 : ¬ e240 x := fun p240 => c1206 h p121 p240
  c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240

theorem c2839 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → (¬ e87 x) → (¬ e85 x) → (¬ e81 x) → (¬ e83 x) → e296 x → e308 x → False :=
  fun p11 n87 n85 n81 n83 p296 p308 =>
  let n286 : ¬ e286 x := fun p286 => c2183 h p286 p296
  let n246 : ¬ e246 x := fun p246 => c2148 h p246 p296
  let n285 : ¬ e285 x := fun p285 => c2181 h p285 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n245 : ¬ e245 x := fun p245 => c2146 h p245 p308
  let n244 : ¬ e244 x := fun p244 => c2145 h p244 p308
  let n243 : ¬ e243 x := fun p243 => c2143 h p243 p308
  let n242 : ¬ e242 x := fun p242 => c2142 h p242 p308
  let n241 : ¬ e241 x := fun p241 => c2141 h p241 p308
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n22 : ¬ e22 x := fun p22 => c2293 h p11 p22 p308
  let n25 : ¬ e25 x := fun p25 => c2294 h p11 p25 p308
  let n28 : ¬ e28 x := fun p28 => c2295 h p11 p28 p308
  let n31 : ¬ e31 x := fun p31 => c2298 h p11 p31 p308
  let n34 : ¬ e34 x := fun p34 => c2299 h p11 p34 p308
  let n171 : ¬ e171 x := fun p171 => c2313 h p11 p171 p308
  let p37 : e37 x := Classical.byContradiction fun n37 => c50 h n22 n161 n241 n25 n163 n242 n28 n165 n243 n31 n167 n244 n34 n169 n245 n37 n171 n246
  let n89 : ¬ e89 x := fun p89 => c169 h p37 p89
  let n91 : ¬ e91 x := fun p91 => c170 h p37 p91
  c66 h n81 n161 n281 n83 n163 n282 n85 n165 n283 n87 n167 n284 n89 n169 n285 n91 n171 n286

theorem c2841 {x : ℕ → ℤ} (h : OddEvenBad x) : e87 x → (¬ e13 x) → e308 x → False :=
  fun p87 n13 p308 =>
  let n10 : ¬ e10 x := fun p10 => c2274 h p10 p87 p308
  let n11 : ¬ e11 x := fun p11 => c2303 h p11 p87 p308
  c2773 h n11 n10 n13

theorem c2842 {x : ℕ → ℤ} (h : OddEvenBad x) : e85 x → (¬ e13 x) → e308 x → False :=
  fun p85 n13 p308 =>
  let n10 : ¬ e10 x := fun p10 => c2273 h p10 p85 p308
  let n11 : ¬ e11 x := fun p11 => c2302 h p11 p85 p308
  c2773 h n11 n10 n13

theorem c2843 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e159 x → e308 x → e51 x → False :=
  fun p10 p159 p308 p51 =>
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n179 : ¬ e179 x := fun p179 => c1766 h p159 p179
  let n111 : ¬ e111 x := fun p111 => c2786 h p111 n179 p308 p51
  let n13 : ¬ e13 x := fun p13 => c2825 h p13 p308 p51
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let n191 : ¬ e191 x := fun p191 => c1769 h p159 p191
  let p296 : e296 x := Classical.byContradiction fun n296 => c2775 h n296 n95 n111 n13 p308 n191 n175 n167 n165 n189 p51
  let n268 : ¬ e268 x := fun p268 => c2725 h p268 p296 p308
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n276 : ¬ e276 x := fun p276 => c2782 h p276 n111 n13 p308 n189 p51
  let n151 : ¬ e151 x := fun p151 => c1646 h p151 p159
  let n135 : ¬ e135 x := fun p135 => c1387 h p135 p159
  let n127 : ¬ e127 x := fun p127 => c1285 h p127 p159
  let n85 : ¬ e85 x := fun p85 => c2842 h p85 n13 p308
  let n87 : ¬ e87 x := fun p87 => c2841 h p87 n13 p308
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n93 : ¬ e93 x := fun p93 => c401 h p51 p93
  let n263 : ¬ e263 x := fun p263 => c2290 h p10 p263 p308
  let n267 : ¬ e267 x := fun p267 => c2291 h p10 p267 p308
  let n275 : ¬ e275 x := fun p275 => c2292 h p10 p275 p308
  c60 h n85 n125 n263 n87 n127 n264 n93 n133 n267 n95 n135 n268 n109 n149 n275 n111 n151 n276

theorem c2844 {x : ℕ → ℤ} (h : OddEvenBad x) : e81 x → (¬ e171 x) → (¬ e34 x) → (¬ e25 x) → (¬ e246 x) → e308 x → False :=
  fun p81 n171 n34 n25 n246 p308 =>
  let n245 : ¬ e245 x := fun p245 => c2146 h p245 p308
  let n244 : ¬ e244 x := fun p244 => c2145 h p244 p308
  let n243 : ¬ e243 x := fun p243 => c2143 h p243 p308
  let n242 : ¬ e242 x := fun p242 => c2142 h p242 p308
  let n241 : ¬ e241 x := fun p241 => c2141 h p241 p308
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n22 : ¬ e22 x := fun p22 => c104 h p22 p81
  let n28 : ¬ e28 x := fun p28 => c122 h p28 p81
  let n31 : ¬ e31 x := fun p31 => c149 h p31 p81
  let n37 : ¬ e37 x := fun p37 => c167 h p37 p81
  c50 h n22 n161 n241 n25 n163 n242 n28 n165 n243 n31 n167 n244 n34 n169 n245 n37 n171 n246

theorem c2845 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → e308 x → e51 x → False :=
  fun p159 p308 p51 =>
  let n13 : ¬ e13 x := fun p13 => c2825 h p13 p308 p51
  let n85 : ¬ e85 x := fun p85 => c2842 h p85 n13 p308
  let n87 : ¬ e87 x := fun p87 => c2841 h p87 n13 p308
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let n245 : ¬ e245 x := fun p245 => c2146 h p245 p308
  let n244 : ¬ e244 x := fun p244 => c2145 h p244 p308
  let n243 : ¬ e243 x := fun p243 => c2143 h p243 p308
  let n242 : ¬ e242 x := fun p242 => c2142 h p242 p308
  let n241 : ¬ e241 x := fun p241 => c2141 h p241 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n179 : ¬ e179 x := fun p179 => c1766 h p159 p179
  let n191 : ¬ e191 x := fun p191 => c1769 h p159 p191
  let n111 : ¬ e111 x := fun p111 => c2786 h p111 n179 p308 p51
  let p296 : e296 x := Classical.byContradiction fun n296 => c2775 h n296 n95 n111 n13 p308 n191 n175 n167 n165 n189 p51
  let n246 : ¬ e246 x := fun p246 => c2148 h p246 p296
  let n10 : ¬ e10 x := fun p10 => c2843 h p10 p159 p308 p51
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n25 : ¬ e25 x := fun p25 => c2294 h p11 p25 p308
  let n34 : ¬ e34 x := fun p34 => c2299 h p11 p34 p308
  let n171 : ¬ e171 x := fun p171 => c2313 h p11 p171 p308
  let n81 : ¬ e81 x := fun p81 => c2844 h p81 n171 n34 n25 n246 p308
  let n22 : ¬ e22 x := fun p22 => c2293 h p11 p22 p308
  let n28 : ¬ e28 x := fun p28 => c2295 h p11 p28 p308
  let n31 : ¬ e31 x := fun p31 => c2298 h p11 p31 p308
  let p83 : e83 x := Classical.byContradiction fun n83 => c2839 h p11 n87 n85 n81 n83 p296 p308
  let p37 : e37 x := Classical.byContradiction fun n37 => c50 h n22 n161 n241 n25 n163 n242 n28 n165 n243 n31 n167 n244 n34 n169 n245 n37 n171 n246
  c168 h p37 p83

theorem c2847 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → e183 x → e308 x → e51 x → False :=
  fun p155 p183 p308 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n159 : ¬ e159 x := fun p159 => c2845 h p159 p308 p51
  let n187 : ¬ e187 x := fun p187 => c2826 h p187 p308 p51
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n309 : ¬ e309 x := fun p309 => c2240 h p308 p309
  let n177 : ¬ e177 x := fun p177 => c1911 h p177 p308
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n139 : ¬ e139 x := fun p139 => c1472 h p139 p155
  let n145 : ¬ e145 x := fun p145 => c1596 h p145 p155
  let n179 : ¬ e179 x := fun p179 => c1731 h p155 p179
  c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320

theorem c2851 {x : ℕ → ℤ} (h : OddEvenBad x) : e296 x → e151 x → (¬ e13 x) → e308 x → False :=
  fun p296 p151 n13 p308 =>
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n85 : ¬ e85 x := fun p85 => c2842 h p85 n13 p308
  let n87 : ¬ e87 x := fun p87 => c2841 h p87 n13 p308
  let n245 : ¬ e245 x := fun p245 => c2146 h p245 p308
  let n244 : ¬ e244 x := fun p244 => c2145 h p244 p308
  let n243 : ¬ e243 x := fun p243 => c2143 h p243 p308
  let n242 : ¬ e242 x := fun p242 => c2142 h p242 p308
  let n241 : ¬ e241 x := fun p241 => c2141 h p241 p308
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n246 : ¬ e246 x := fun p246 => c2148 h p246 p296
  let n10 : ¬ e10 x := fun p10 => c2287 h p10 p151 p296
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n22 : ¬ e22 x := fun p22 => c2293 h p11 p22 p308
  let n25 : ¬ e25 x := fun p25 => c2294 h p11 p25 p308
  let n28 : ¬ e28 x := fun p28 => c2295 h p11 p28 p308
  let n31 : ¬ e31 x := fun p31 => c2298 h p11 p31 p308
  let n34 : ¬ e34 x := fun p34 => c2299 h p11 p34 p308
  let p37 : e37 x := Classical.byContradiction fun n37 => c50 h n22 n161 n241 n25 n163 n242 n28 n165 n243 n31 n167 n244 n34 n169 n245 n37 n171 n246
  let n81 : ¬ e81 x := fun p81 => c2844 h p81 n171 n34 n25 n246 p308
  let n83 : ¬ e83 x := fun p83 => c168 h p37 p83
  c2839 h p11 n87 n85 n81 n83 p296 p308

theorem c2852 {x : ℕ → ℤ} (h : OddEvenBad x) : e151 x → e308 x → e51 x → False :=
  fun p151 p308 p51 =>
  let n13 : ¬ e13 x := fun p13 => c2825 h p13 p308 p51
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n296 : ¬ e296 x := fun p296 => c2851 h p296 p151 n13 p308
  let n111 : ¬ e111 x := fun p111 => c1057 h p111 p151
  c2775 h n296 n95 n111 n13 p308 n191 n175 n167 n165 n189 p51

theorem c2854 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e155 x) → e308 x → e51 x → False :=
  fun p191 n155 p308 p51 =>
  let n151 : ¬ e151 x := fun p151 => c2852 h p151 p308 p51
  let n159 : ¬ e159 x := fun p159 => c2845 h p159 p308 p51
  let n13 : ¬ e13 x := fun p13 => c2825 h p13 p308 p51
  let n70 : ¬ e70 x := fun p70 => c2785 h n13 p308 p70 n155 n159 n151 p51
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n67 : ¬ e67 x := fun p67 => c599 h p67 p191
  let n73 : ¬ e73 x := fun p73 => c674 h p73 p191
  let n79 : ¬ e79 x := fun p79 => c740 h p79 p191
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n238 : ¬ e238 x := fun p238 => c2036 h p191 p238
  let n240 : ¬ e240 x := fun p240 => c2037 h p191 p240
  c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240

theorem c2856 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → (¬ e268 x) → (¬ e264 x) → (¬ e111 x) → (¬ e135 x) → (¬ e127 x) → e308 x → e51 x → False :=
  fun p10 n268 n264 n111 n135 n127 p308 p51 =>
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n13 : ¬ e13 x := fun p13 => c2825 h p13 p308 p51
  let n276 : ¬ e276 x := fun p276 => c2782 h p276 n111 n13 p308 n189 p51
  let n151 : ¬ e151 x := fun p151 => c2852 h p151 p308 p51
  let n85 : ¬ e85 x := fun p85 => c2842 h p85 n13 p308
  let n87 : ¬ e87 x := fun p87 => c2841 h p87 n13 p308
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n93 : ¬ e93 x := fun p93 => c401 h p51 p93
  let n263 : ¬ e263 x := fun p263 => c2290 h p10 p263 p308
  let n267 : ¬ e267 x := fun p267 => c2291 h p10 p267 p308
  let n275 : ¬ e275 x := fun p275 => c2292 h p10 p275 p308
  c60 h n85 n125 n263 n87 n127 n264 n93 n133 n267 n95 n135 n268 n109 n149 n275 n111 n151 n276

theorem c2857 {x : ℕ → ℤ} (h : OddEvenBad x) : e67 x → (¬ e191 x) → e308 x → e51 x → False :=
  fun p67 n191 p308 p51 =>
  let n13 : ¬ e13 x := fun p13 => c2825 h p13 p308 p51
  let n85 : ¬ e85 x := fun p85 => c2842 h p85 n13 p308
  let n87 : ¬ e87 x := fun p87 => c2841 h p87 n13 p308
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let n245 : ¬ e245 x := fun p245 => c2146 h p245 p308
  let n244 : ¬ e244 x := fun p244 => c2145 h p244 p308
  let n243 : ¬ e243 x := fun p243 => c2143 h p243 p308
  let n242 : ¬ e242 x := fun p242 => c2142 h p242 p308
  let n241 : ¬ e241 x := fun p241 => c2141 h p241 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n111 : ¬ e111 x := fun p111 => c2786 h p111 n179 p308 p51
  let p296 : e296 x := Classical.byContradiction fun n296 => c2775 h n296 n95 n111 n13 p308 n191 n175 n167 n165 n189 p51
  let n246 : ¬ e246 x := fun p246 => c2148 h p246 p296
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n268 : ¬ e268 x := fun p268 => c2725 h p268 p296 p308
  let n10 : ¬ e10 x := fun p10 => c2856 h p10 n268 n264 n111 n135 n127 p308 p51
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n22 : ¬ e22 x := fun p22 => c2293 h p11 p22 p308
  let n25 : ¬ e25 x := fun p25 => c2294 h p11 p25 p308
  let n28 : ¬ e28 x := fun p28 => c2295 h p11 p28 p308
  let n31 : ¬ e31 x := fun p31 => c2298 h p11 p31 p308
  let n34 : ¬ e34 x := fun p34 => c2299 h p11 p34 p308
  let n171 : ¬ e171 x := fun p171 => c2313 h p11 p171 p308
  let p37 : e37 x := Classical.byContradiction fun n37 => c50 h n22 n161 n241 n25 n163 n242 n28 n165 n243 n31 n167 n244 n34 n169 n245 n37 n171 n246
  let n81 : ¬ e81 x := fun p81 => c2844 h p81 n171 n34 n25 n246 p308
  let n83 : ¬ e83 x := fun p83 => c168 h p37 p83
  c2839 h p11 n87 n85 n81 n83 p296 p308

theorem c2858 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e296 x → (¬ e85 x) → (¬ e87 x) → e308 x → False :=
  fun p11 p296 n85 n87 p308 =>
  let n246 : ¬ e246 x := fun p246 => c2148 h p246 p296
  let n245 : ¬ e245 x := fun p245 => c2146 h p245 p308
  let n244 : ¬ e244 x := fun p244 => c2145 h p244 p308
  let n243 : ¬ e243 x := fun p243 => c2143 h p243 p308
  let n242 : ¬ e242 x := fun p242 => c2142 h p242 p308
  let n241 : ¬ e241 x := fun p241 => c2141 h p241 p308
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n22 : ¬ e22 x := fun p22 => c2293 h p11 p22 p308
  let n25 : ¬ e25 x := fun p25 => c2294 h p11 p25 p308
  let n28 : ¬ e28 x := fun p28 => c2295 h p11 p28 p308
  let n31 : ¬ e31 x := fun p31 => c2298 h p11 p31 p308
  let n34 : ¬ e34 x := fun p34 => c2299 h p11 p34 p308
  let n171 : ¬ e171 x := fun p171 => c2313 h p11 p171 p308
  let p37 : e37 x := Classical.byContradiction fun n37 => c50 h n22 n161 n241 n25 n163 n242 n28 n165 n243 n31 n167 n244 n34 n169 n245 n37 n171 n246
  let n81 : ¬ e81 x := fun p81 => c2844 h p81 n171 n34 n25 n246 p308
  let n83 : ¬ e83 x := fun p83 => c168 h p37 p83
  c2839 h p11 n87 n85 n81 n83 p296 p308

theorem c2859 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → (¬ e155 x) → e308 x → e51 x → False :=
  fun p135 n155 p308 p51 =>
  let n191 : ¬ e191 x := fun p191 => c2854 h p191 n155 p308 p51
  let n67 : ¬ e67 x := fun p67 => c2857 h p67 n191 p308 p51
  let n151 : ¬ e151 x := fun p151 => c2852 h p151 p308 p51
  let n159 : ¬ e159 x := fun p159 => c2845 h p159 p308 p51
  let n13 : ¬ e13 x := fun p13 => c2825 h p13 p308 p51
  let n70 : ¬ e70 x := fun p70 => c2785 h n13 p308 p70 n155 n159 n151 p51
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240

theorem c2860 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → (¬ e155 x) → e308 x → e51 x → False :=
  fun n111 n155 p308 p51 =>
  let n135 : ¬ e135 x := fun p135 => c2859 h p135 n155 p308 p51
  let n191 : ¬ e191 x := fun p191 => c2854 h p191 n155 p308 p51
  let n13 : ¬ e13 x := fun p13 => c2825 h p13 p308 p51
  let n85 : ¬ e85 x := fun p85 => c2842 h p85 n13 p308
  let n87 : ¬ e87 x := fun p87 => c2841 h p87 n13 p308
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let n189 : ¬ e189 x := fun p189 => c2028 h p189 p308
  let n175 : ¬ e175 x := fun p175 => c1889 h p175 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let p296 : e296 x := Classical.byContradiction fun n296 => c2775 h n296 n95 n111 n13 p308 n191 n175 n167 n165 n189 p51
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n268 : ¬ e268 x := fun p268 => c2725 h p268 p296 p308
  let n11 : ¬ e11 x := fun p11 => c2858 h p11 p296 n85 n87 p308
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let n127 : ¬ e127 x := fun p127 => c2280 h p10 p127 p308
  c2856 h p10 n268 n264 n111 n135 n127 p308 p51

theorem c2861 {x : ℕ → ℤ} (h : OddEvenBad x) : e111 x → e308 x → e51 x → False :=
  fun p111 p308 p51 =>
  let n13 : ¬ e13 x := fun p13 => c2825 h p13 p308 p51
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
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
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n167 : ¬ e167 x := fun p167 => c1831 h p167 p308
  let n165 : ¬ e165 x := fun p165 => c1808 h p165 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  c2780 h p111 n95 n289 n288 n287 n285 n284 n283 n282 n281 n169 n163 n161 n179 n177 n175 n167 n165 p51

theorem c2862 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e51 x → False :=
  fun p308 p51 =>
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n187 : ¬ e187 x := fun p187 => c2826 h p187 p308 p51
  let n111 : ¬ e111 x := fun p111 => c2861 h p111 p308 p51
  let p155 : e155 x := Classical.byContradiction fun n155 => c2860 h n111 n155 p308 p51
  let p183 : e183 x := Classical.byContradiction fun n183 => c2828 h p155 n183 n187 p308 n141
  c2847 h p155 p183 p308 p51

theorem c2864 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e161 x) → (¬ e163 x) → e155 x → e51 x → False :=
  fun p304 n161 n163 p155 p51 =>
  let n309 : ¬ e309 x := fun p309 => c1739 h p155 p309
  let n179 : ¬ e179 x := fun p179 => c1731 h p155 p179
  let n177 : ¬ e177 x := fun p177 => c1730 h p155 p177
  let n175 : ¬ e175 x := fun p175 => c1729 h p155 p175
  let n139 : ¬ e139 x := fun p139 => c1472 h p139 p155
  let n135 : ¬ e135 x := fun p135 => c1385 h p135 p155
  let n123 : ¬ e123 x := fun p123 => c1221 h p123 p155
  let n121 : ¬ e121 x := fun p121 => c1199 h p121 p155
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2865 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e161 x) → (¬ e163 x) → e155 x → e51 x → False :=
  fun n161 n163 p155 p51 =>
  let n309 : ¬ e309 x := fun p309 => c1739 h p155 p309
  let n303 : ¬ e303 x := fun p303 => c1737 h p155 p303
  let n191 : ¬ e191 x := fun p191 => c1736 h p155 p191
  let n189 : ¬ e189 x := fun p189 => c1735 h p155 p189
  let n179 : ¬ e179 x := fun p179 => c1731 h p155 p179
  let n177 : ¬ e177 x := fun p177 => c1730 h p155 p177
  let n175 : ¬ e175 x := fun p175 => c1729 h p155 p175
  let n167 : ¬ e167 x := fun p167 => c1727 h p155 p167
  let n165 : ¬ e165 x := fun p165 => c1726 h p155 p165
  let n151 : ¬ e151 x := fun p151 => c1644 h p151 p155
  let n139 : ¬ e139 x := fun p139 => c1472 h p139 p155
  let n135 : ¬ e135 x := fun p135 => c1385 h p135 p155
  let n127 : ¬ e127 x := fun p127 => c1283 h p127 p155
  let n123 : ¬ e123 x := fun p123 => c1221 h p123 p155
  let n121 : ¬ e121 x := fun p121 => c1199 h p121 p155
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n304 : ¬ e304 x := fun p304 => c2864 h p304 n161 n163 p155 p51
  let p316 : e316 x := Classical.byContradiction fun n316 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let n310 : ¬ e310 x := fun p310 => c2249 h p310 p316
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2866 {x : ℕ → ℤ} (h : OddEvenBad x) : e161 x → e155 x → e51 x → False :=
  fun p161 p155 p51 =>
  let n303 : ¬ e303 x := fun p303 => c1737 h p155 p303
  let n191 : ¬ e191 x := fun p191 => c1736 h p155 p191
  let n189 : ¬ e189 x := fun p189 => c1735 h p155 p189
  let n175 : ¬ e175 x := fun p175 => c1729 h p155 p175
  let n167 : ¬ e167 x := fun p167 => c1727 h p155 p167
  let n165 : ¬ e165 x := fun p165 => c1726 h p155 p165
  let n151 : ¬ e151 x := fun p151 => c1644 h p151 p155
  let n135 : ¬ e135 x := fun p135 => c1385 h p135 p155
  let n127 : ¬ e127 x := fun p127 => c1283 h p127 p155
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n304 : ¬ e304 x := fun p304 => c1786 h p161 p304
  let n316 : ¬ e316 x := fun p316 => c1788 h p161 p316
  c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316

theorem c2867 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → e51 x → False :=
  fun p155 p51 =>
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n127 : ¬ e127 x := fun p127 => c1283 h p127 p155
  let n135 : ¬ e135 x := fun p135 => c1385 h p135 p155
  let n151 : ¬ e151 x := fun p151 => c1644 h p151 p155
  let n165 : ¬ e165 x := fun p165 => c1726 h p155 p165
  let n167 : ¬ e167 x := fun p167 => c1727 h p155 p167
  let n175 : ¬ e175 x := fun p175 => c1729 h p155 p175
  let n189 : ¬ e189 x := fun p189 => c1735 h p155 p189
  let n191 : ¬ e191 x := fun p191 => c1736 h p155 p191
  let n303 : ¬ e303 x := fun p303 => c1737 h p155 p303
  let n161 : ¬ e161 x := fun p161 => c2866 h p161 p155 p51
  let p163 : e163 x := Classical.byContradiction fun n163 => c2865 h n161 n163 p155 p51
  let n304 : ¬ e304 x := fun p304 => c1791 h p163 p304
  let n316 : ¬ e316 x := fun p316 => c1793 h p163 p316
  c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316

theorem c2868 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e175 x) → e163 x → e51 x → False :=
  fun p303 n175 p163 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n151 : ¬ e151 x := fun p151 => c1650 h p151 p163
  let n135 : ¬ e135 x := fun p135 => c1390 h p135 p163
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n67 : ¬ e67 x := fun p67 => c600 h p67 p303
  let n73 : ¬ e73 x := fun p73 => c675 h p73 p303
  let n79 : ¬ e79 x := fun p79 => c741 h p79 p303
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  let n159 : ¬ e159 x := fun p159 => c1770 h p159 p303
  let n181 : ¬ e181 x := fun p181 => c1951 h p181 p303
  let n183 : ¬ e183 x := fun p183 => c1988 h p183 p303
  let n199 : ¬ e199 x := fun p199 => c2081 h p199 p303
  let n236 : ¬ e236 x := fun p236 => c2125 h p236 p303
  let n238 : ¬ e238 x := fun p238 => c2134 h p238 p303
  let n240 : ¬ e240 x := fun p240 => c2137 h p240 p303
  let n311 : ¬ e311 x := fun p311 => c2222 h p303 p311
  let n312 : ¬ e312 x := fun p312 => c2223 h p303 p312
  let p70 : e70 x := Classical.byContradiction fun n70 => c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240
  let p319 : e319 x := Classical.byContradiction fun n319 => c79 h n133 n173 n307 n135 n175 n308 n141 n181 n311 n143 n183 n312 n157 n197 n319 n159 n199 n320
  c635 h p70 p319

theorem c2869 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → (¬ e151 x) → e51 x → False :=
  fun p189 n151 p51 =>
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n67 : ¬ e67 x := fun p67 => c598 h p67 p189
  let n70 : ¬ e70 x := fun p70 => c627 h p70 p189
  let n73 : ¬ e73 x := fun p73 => c673 h p73 p189
  let n79 : ¬ e79 x := fun p79 => c739 h p79 p189
  let n159 : ¬ e159 x := fun p159 => c1768 h p159 p189
  let n236 : ¬ e236 x := fun p236 => c2022 h p189 p236
  let n238 : ¬ e238 x := fun p238 => c2023 h p189 p238
  let n240 : ¬ e240 x := fun p240 => c2024 h p189 p240
  c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240

theorem c2870 {x : ℕ → ℤ} (h : OddEvenBad x) : e127 x → (¬ e151 x) → (¬ e111 x) → e51 x → False :=
  fun p127 n151 n111 p51 =>
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n67 : ¬ e67 x := fun p67 => c586 h p67 p127
  let n73 : ¬ e73 x := fun p73 => c659 h p73 p127
  let n79 : ¬ e79 x := fun p79 => c726 h p79 p127
  let n115 : ¬ e115 x := fun p115 => c1114 h p115 p127
  let n119 : ¬ e119 x := fun p119 => c1149 h p119 p127
  let n159 : ¬ e159 x := fun p159 => c1285 h p127 p159
  let n236 : ¬ e236 x := fun p236 => c1293 h p127 p236
  let n238 : ¬ e238 x := fun p238 => c1294 h p127 p238
  let n240 : ¬ e240 x := fun p240 => c1295 h p127 p240
  let n276 : ¬ e276 x := fun p276 => c1300 h p127 p276
  let n278 : ¬ e278 x := fun p278 => c1301 h p127 p278
  let n280 : ¬ e280 x := fun p280 => c1302 h p127 p280
  let p70 : e70 x := Classical.byContradiction fun n70 => c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280

theorem c2871 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e175 x) → (¬ e127 x) → e163 x → (¬ e165 x) → (¬ e167 x) → e51 x → False :=
  fun n175 n127 p163 n165 n167 p51 =>
  let n151 : ¬ e151 x := fun p151 => c1650 h p151 p163
  let n189 : ¬ e189 x := fun p189 => c2869 h p189 n151 p51
  let n316 : ¬ e316 x := fun p316 => c1793 h p163 p316
  let n304 : ¬ e304 x := fun p304 => c1791 h p163 p304
  let n191 : ¬ e191 x := fun p191 => c1790 h p163 p191
  let n135 : ¬ e135 x := fun p135 => c1390 h p135 p163
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n303 : ¬ e303 x := fun p303 => c2868 h p303 n175 p163 p51
  c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316

theorem c2872 {x : ℕ → ℤ} (h : OddEvenBad x) : e163 x → (¬ e165 x) → (¬ e167 x) → (¬ e111 x) → e51 x → False :=
  fun p163 n165 n167 n111 p51 =>
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n151 : ¬ e151 x := fun p151 => c1650 h p151 p163
  let n127 : ¬ e127 x := fun p127 => c2870 h p127 n151 n111 p51
  let p175 : e175 x := Classical.byContradiction fun n175 => c2871 h n175 n127 p163 n165 n167 p51
  let n67 : ¬ e67 x := fun p67 => c595 h p67 p175
  let n73 : ¬ e73 x := fun p73 => c670 h p73 p175
  let n79 : ¬ e79 x := fun p79 => c736 h p79 p175
  let n115 : ¬ e115 x := fun p115 => c1126 h p115 p175
  let n119 : ¬ e119 x := fun p119 => c1159 h p119 p175
  let n159 : ¬ e159 x := fun p159 => c1764 h p159 p175
  let n236 : ¬ e236 x := fun p236 => c1875 h p175 p236
  let n238 : ¬ e238 x := fun p238 => c1876 h p175 p238
  let n240 : ¬ e240 x := fun p240 => c1877 h p175 p240
  let n276 : ¬ e276 x := fun p276 => c1881 h p175 p276
  let n278 : ¬ e278 x := fun p278 => c1882 h p175 p278
  let n280 : ¬ e280 x := fun p280 => c1883 h p175 p280
  let p70 : e70 x := Classical.byContradiction fun n70 => c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280

theorem c2873 {x : ℕ → ℤ} (h : OddEvenBad x) : e175 x → (¬ e111 x) → e51 x → False :=
  fun p175 n111 p51 =>
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n67 : ¬ e67 x := fun p67 => c595 h p67 p175
  let n73 : ¬ e73 x := fun p73 => c670 h p73 p175
  let n79 : ¬ e79 x := fun p79 => c736 h p79 p175
  let n115 : ¬ e115 x := fun p115 => c1126 h p115 p175
  let n119 : ¬ e119 x := fun p119 => c1159 h p119 p175
  let n151 : ¬ e151 x := fun p151 => c1657 h p151 p175
  let n159 : ¬ e159 x := fun p159 => c1764 h p159 p175
  let n236 : ¬ e236 x := fun p236 => c1875 h p175 p236
  let n238 : ¬ e238 x := fun p238 => c1876 h p175 p238
  let n240 : ¬ e240 x := fun p240 => c1877 h p175 p240
  let n276 : ¬ e276 x := fun p276 => c1881 h p175 p276
  let n278 : ¬ e278 x := fun p278 => c1882 h p175 p278
  let n280 : ¬ e280 x := fun p280 => c1883 h p175 p280
  let p70 : e70 x := Classical.byContradiction fun n70 => c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280

theorem c2874 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → e70 x → (¬ e159 x) → (¬ e175 x) → e51 x → False :=
  fun p303 p70 n159 n175 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n135 : ¬ e135 x := fun p135 => c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n143 : ¬ e143 x := fun p143 => c1578 h p143 p303
  let n181 : ¬ e181 x := fun p181 => c1951 h p181 p303
  let n183 : ¬ e183 x := fun p183 => c1988 h p183 p303
  let n199 : ¬ e199 x := fun p199 => c2081 h p199 p303
  let n311 : ¬ e311 x := fun p311 => c2222 h p303 p311
  let n312 : ¬ e312 x := fun p312 => c2223 h p303 p312
  c79 h n133 n173 n307 n135 n175 n308 n141 n181 n311 n143 n183 n312 n157 n197 n319 n159 n199 n320

theorem c2875 {x : ℕ → ℤ} (h : OddEvenBad x) : e280 x → e199 x → e304 x → (¬ e135 x) → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p280 p199 p304 n135 n163 n175 p51 =>
  let n121 : ¬ e121 x := fun p121 => c2661 h p121 p199 p304
  let n309 : ¬ e309 x := fun p309 => c2083 h p199 p309
  let n179 : ¬ e179 x := fun p179 => c1919 h p179 p199
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n123 : ¬ e123 x := fun p123 => c1243 h p123 p280
  let n139 : ¬ e139 x := fun p139 => c1502 h p139 p280
  let n177 : ¬ e177 x := fun p177 => c1910 h p177 p280
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2876 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → e304 x → (¬ e276 x) → e70 x → (¬ e159 x) → (¬ e151 x) → (¬ e163 x) → (¬ e111 x) → e51 x → False :=
  fun p199 p304 n276 p70 n159 n151 n163 n111 p51 =>
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n135 : ¬ e135 x := fun p135 => c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n115 : ¬ e115 x := fun p115 => c2781 h p115 p70 n155 n159 n151 p51
  let n175 : ¬ e175 x := fun p175 => c2873 h p175 n111 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n179 : ¬ e179 x := fun p179 => c1919 h p179 p199
  let n309 : ¬ e309 x := fun p309 => c2083 h p199 p309
  let n278 : ¬ e278 x := fun p278 => c2536 h p70 p199 p278
  let n121 : ¬ e121 x := fun p121 => c2661 h p121 p199 p304
  let n280 : ¬ e280 x := fun p280 => c2875 h p280 p199 p304 n135 n163 n175 p51
  let p119 : e119 x := Classical.byContradiction fun n119 => c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280
  let n123 : ¬ e123 x := fun p123 => c1147 h p119 p123
  let n139 : ¬ e139 x := fun p139 => c1153 h p119 p139
  let n177 : ¬ e177 x := fun p177 => c1160 h p119 p177
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2877 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e316 x) → (¬ e276 x) → e70 x → (¬ e159 x) → (¬ e151 x) → (¬ e165 x) → (¬ e167 x) → (¬ e111 x) → e51 x → False :=
  fun n316 n276 p70 n159 n151 n165 n167 n111 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n191 : ¬ e191 x := fun p191 => c2783 h p191 n276 n111 p70 n155 n159 n151 p51
  let n175 : ¬ e175 x := fun p175 => c2873 h p175 n111 p51
  let n303 : ¬ e303 x := fun p303 => c2874 h p303 p70 n159 n175 p51
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n135 : ¬ e135 x := fun p135 => c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  let n317 : ¬ e317 x := fun p317 => c634 h p70 p317
  let n193 : ¬ e193 x := fun p193 => c628 h p70 p193
  let n127 : ¬ e127 x := fun p127 => c2870 h p127 n151 n111 p51
  let n189 : ¬ e189 x := fun p189 => c2869 h p189 n151 p51
  let n163 : ¬ e163 x := fun p163 => c2872 h p163 n165 n167 n111 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let p304 : e304 x := Classical.byContradiction fun n304 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  let n312 : ¬ e312 x := fun p312 => c2228 h p304 p312
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  let n199 : ¬ e199 x := fun p199 => c2876 h p199 p304 n276 p70 n159 n151 n163 n111 p51
  let p195 : e195 x := Classical.byContradiction fun n195 => c82 h n149 n189 n315 n151 n191 n316 n153 n193 n317 n155 n195 n318 n157 n197 n319 n159 n199 n320
  let n181 : ¬ e181 x := fun p181 => c1940 h p181 p195
  let n311 : ¬ e311 x := fun p311 => c2071 h p195 p311
  let n143 : ¬ e143 x := fun p143 => c2681 h p143 p195 p304
  let p183 : e183 x := Classical.byContradiction fun n183 => c79 h n133 n173 n307 n135 n175 n308 n141 n181 n311 n143 n183 n312 n157 n197 n319 n159 n199 n320
  c1972 h p183 p195

theorem c2878 {x : ℕ → ℤ} (h : OddEvenBad x) : e119 x → e316 x → (¬ e135 x) → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p119 p316 n135 n163 n175 p51 =>
  let n310 : ¬ e310 x := fun p310 => c2249 h p310 p316
  let n309 : ¬ e309 x := fun p309 => c2247 h p309 p316
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  let n179 : ¬ e179 x := fun p179 => c1931 h p179 p316
  let n177 : ¬ e177 x := fun p177 => c1912 h p177 p316
  let n161 : ¬ e161 x := fun p161 => c1788 h p161 p316
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n121 : ¬ e121 x := fun p121 => c1146 h p119 p121
  let n123 : ¬ e123 x := fun p123 => c1147 h p119 p123
  let n139 : ¬ e139 x := fun p139 => c1153 h p119 p139
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2879 {x : ℕ → ℤ} (h : OddEvenBad x) : e280 x → e316 x → (¬ e135 x) → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p280 p316 n135 n163 n175 p51 =>
  let n310 : ¬ e310 x := fun p310 => c2249 h p310 p316
  let n309 : ¬ e309 x := fun p309 => c2247 h p309 p316
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  let n179 : ¬ e179 x := fun p179 => c1931 h p179 p316
  let n177 : ¬ e177 x := fun p177 => c1912 h p177 p316
  let n161 : ¬ e161 x := fun p161 => c1788 h p161 p316
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n121 : ¬ e121 x := fun p121 => c1211 h p121 p280
  let n123 : ¬ e123 x := fun p123 => c1243 h p123 p280
  let n139 : ¬ e139 x := fun p139 => c1502 h p139 p280
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2880 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e276 x) → e70 x → (¬ e159 x) → (¬ e151 x) → (¬ e165 x) → (¬ e167 x) → (¬ e111 x) → e51 x → False :=
  fun n276 p70 n159 n151 n165 n167 n111 p51 =>
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n135 : ¬ e135 x := fun p135 => c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n115 : ¬ e115 x := fun p115 => c2781 h p115 p70 n155 n159 n151 p51
  let n163 : ¬ e163 x := fun p163 => c2872 h p163 n165 n167 n111 p51
  let n175 : ¬ e175 x := fun p175 => c2873 h p175 n111 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let p316 : e316 x := Classical.byContradiction fun n316 => c2877 h n316 n276 p70 n159 n151 n165 n167 n111 p51
  let n161 : ¬ e161 x := fun p161 => c1788 h p161 p316
  let n177 : ¬ e177 x := fun p177 => c1912 h p177 p316
  let n179 : ¬ e179 x := fun p179 => c1931 h p179 p316
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let n309 : ¬ e309 x := fun p309 => c2247 h p309 p316
  let n310 : ¬ e310 x := fun p310 => c2249 h p310 p316
  let n119 : ¬ e119 x := fun p119 => c2878 h p119 p316 n135 n163 n175 p51
  let n280 : ¬ e280 x := fun p280 => c2879 h p280 p316 n135 n163 n175 p51
  let p278 : e278 x := Classical.byContradiction fun n278 => c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280
  let n121 : ¬ e121 x := fun p121 => c1210 h p121 p278
  let n123 : ¬ e123 x := fun p123 => c1242 h p123 p278
  let n139 : ¬ e139 x := fun p139 => c1501 h p139 p278
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2881 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e309 x) → (¬ e301 x) → (¬ e179 x) → (¬ e177 x) → (¬ e139 x) → (¬ e123 x) → (¬ e121 x) → (¬ e135 x) → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p316 n309 n301 n179 n177 n139 n123 n121 n135 n163 n175 p51 =>
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n161 : ¬ e161 x := fun p161 => c1788 h p161 p316
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let n310 : ¬ e310 x := fun p310 => c2249 h p310 p316
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2882 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e159 x) → (¬ e151 x) → (¬ e165 x) → (¬ e167 x) → (¬ e111 x) → e51 x → False :=
  fun p70 n159 n151 n165 n167 n111 p51 =>
  let n127 : ¬ e127 x := fun p127 => c2870 h p127 n151 n111 p51
  let n189 : ¬ e189 x := fun p189 => c2869 h p189 n151 p51
  let n163 : ¬ e163 x := fun p163 => c2872 h p163 n165 n167 n111 p51
  let n175 : ¬ e175 x := fun p175 => c2873 h p175 n111 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n135 : ¬ e135 x := fun p135 => c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117
  let n303 : ¬ e303 x := fun p303 => c2874 h p303 p70 n159 n175 p51
  let p276 : e276 x := Classical.byContradiction fun n276 => c2880 h n276 p70 n159 n151 n165 n167 n111 p51
  let n121 : ¬ e121 x := fun p121 => c1209 h p121 p276
  let n123 : ¬ e123 x := fun p123 => c1241 h p123 p276
  let n139 : ¬ e139 x := fun p139 => c1500 h p139 p276
  let n177 : ¬ e177 x := fun p177 => c1908 h p177 p276
  let n179 : ¬ e179 x := fun p179 => c1927 h p179 p276
  let n191 : ¬ e191 x := fun p191 => c2041 h p191 p276
  let n301 : ¬ e301 x := fun p301 => c2170 h p276 p301
  let n309 : ¬ e309 x := fun p309 => c2171 h p276 p309
  let n316 : ¬ e316 x := fun p316 => c2881 h p316 n309 n301 n179 n177 n139 n123 n121 n135 n163 n175 p51
  let p304 : e304 x := Classical.byContradiction fun n304 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2883 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e70 x) → (¬ e159 x) → (¬ e67 x) → (¬ e151 x) → e51 x → False :=
  fun p303 n70 n159 n67 n151 p51 =>
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n73 : ¬ e73 x := fun p73 => c675 h p73 p303
  let n79 : ¬ e79 x := fun p79 => c741 h p79 p303
  let n236 : ¬ e236 x := fun p236 => c2125 h p236 p303
  let n238 : ¬ e238 x := fun p238 => c2134 h p238 p303
  let n240 : ¬ e240 x := fun p240 => c2137 h p240 p303
  c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240

theorem c2884 {x : ℕ → ℤ} (h : OddEvenBad x) : e73 x → e304 x → (¬ e135 x) → (¬ e70 x) → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p73 p304 n135 n70 n163 n175 p51 =>
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n121 : ¬ e121 x := fun p121 => c2831 h p121 n155 n70 p51
  let n123 : ¬ e123 x := fun p123 => c2829 h p123 n70 n155 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n139 : ¬ e139 x := fun p139 => c663 h p73 p139
  let n177 : ¬ e177 x := fun p177 => c671 h p73 p177
  let n179 : ¬ e179 x := fun p179 => c672 h p73 p179
  let n309 : ¬ e309 x := fun p309 => c677 h p73 p309
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2885 {x : ℕ → ℤ} (h : OddEvenBad x) : e79 x → e304 x → (¬ e135 x) → (¬ e70 x) → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p79 p304 n135 n70 n163 n175 p51 =>
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n121 : ¬ e121 x := fun p121 => c2831 h p121 n155 n70 p51
  let n123 : ¬ e123 x := fun p123 => c2829 h p123 n70 n155 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n139 : ¬ e139 x := fun p139 => c730 h p79 p139
  let n177 : ¬ e177 x := fun p177 => c737 h p79 p177
  let n179 : ¬ e179 x := fun p179 => c738 h p79 p179
  let n309 : ¬ e309 x := fun p309 => c743 h p79 p309
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2886 {x : ℕ → ℤ} (h : OddEvenBad x) : e236 x → e304 x → (¬ e135 x) → (¬ e70 x) → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p236 p304 n135 n70 n163 n175 p51 =>
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n121 : ¬ e121 x := fun p121 => c2831 h p121 n155 n70 p51
  let n123 : ¬ e123 x := fun p123 => c2829 h p123 n70 n155 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n139 : ¬ e139 x := fun p139 => c1494 h p139 p236
  let n177 : ¬ e177 x := fun p177 => c1903 h p177 p236
  let n179 : ¬ e179 x := fun p179 => c1921 h p179 p236
  let n309 : ¬ e309 x := fun p309 => c2127 h p236 p309
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2887 {x : ℕ → ℤ} (h : OddEvenBad x) : e238 x → e304 x → (¬ e135 x) → (¬ e70 x) → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p238 p304 n135 n70 n163 n175 p51 =>
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n121 : ¬ e121 x := fun p121 => c2831 h p121 n155 n70 p51
  let n123 : ¬ e123 x := fun p123 => c2829 h p123 n70 n155 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n139 : ¬ e139 x := fun p139 => c1495 h p139 p238
  let n177 : ¬ e177 x := fun p177 => c1904 h p177 p238
  let n179 : ¬ e179 x := fun p179 => c1922 h p179 p238
  let n309 : ¬ e309 x := fun p309 => c2136 h p238 p309
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2888 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e135 x) → (¬ e70 x) → (¬ e159 x) → (¬ e67 x) → (¬ e151 x) → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p304 n135 n70 n159 n67 n151 n163 n175 p51 =>
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n121 : ¬ e121 x := fun p121 => c2831 h p121 n155 n70 p51
  let n123 : ¬ e123 x := fun p123 => c2829 h p123 n70 n155 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  let n73 : ¬ e73 x := fun p73 => c2884 h p73 p304 n135 n70 n163 n175 p51
  let n79 : ¬ e79 x := fun p79 => c2885 h p79 p304 n135 n70 n163 n175 p51
  let n236 : ¬ e236 x := fun p236 => c2886 h p236 p304 n135 n70 n163 n175 p51
  let n238 : ¬ e238 x := fun p238 => c2887 h p238 p304 n135 n70 n163 n175 p51
  let p240 : e240 x := Classical.byContradiction fun n240 => c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240
  let n139 : ¬ e139 x := fun p139 => c1496 h p139 p240
  let n177 : ¬ e177 x := fun p177 => c1905 h p177 p240
  let n179 : ¬ e179 x := fun p179 => c1923 h p179 p240
  let n309 : ¬ e309 x := fun p309 => c2139 h p240 p309
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2889 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e70 x) → (¬ e159 x) → (¬ e67 x) → (¬ e151 x) → e51 x → False :=
  fun p191 n70 n159 n67 n151 p51 =>
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n73 : ¬ e73 x := fun p73 => c674 h p73 p191
  let n79 : ¬ e79 x := fun p79 => c740 h p79 p191
  let n236 : ¬ e236 x := fun p236 => c2035 h p191 p236
  let n238 : ¬ e238 x := fun p238 => c2036 h p191 p238
  let n240 : ¬ e240 x := fun p240 => c2037 h p191 p240
  c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240

theorem c2890 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e135 x) → (¬ e70 x) → (¬ e159 x) → (¬ e67 x) → (¬ e127 x) → (¬ e151 x) → (¬ e163 x) → (¬ e165 x) → (¬ e167 x) → (¬ e175 x) → e51 x → False :=
  fun n135 n70 n159 n67 n127 n151 n163 n165 n167 n175 p51 =>
  let n191 : ¬ e191 x := fun p191 => c2889 h p191 n70 n159 n67 n151 p51
  let n303 : ¬ e303 x := fun p303 => c2883 h p303 n70 n159 n67 n151 p51
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n121 : ¬ e121 x := fun p121 => c2831 h p121 n155 n70 p51
  let n123 : ¬ e123 x := fun p123 => c2829 h p123 n70 n155 p51
  let n189 : ¬ e189 x := fun p189 => c2869 h p189 n151 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n304 : ¬ e304 x := fun p304 => c2888 h p304 n135 n70 n159 n67 n151 n163 n175 p51
  let p316 : e316 x := Classical.byContradiction fun n316 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  let n161 : ¬ e161 x := fun p161 => c1788 h p161 p316
  let n177 : ¬ e177 x := fun p177 => c1912 h p177 p316
  let n179 : ¬ e179 x := fun p179 => c1931 h p179 p316
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let n306 : ¬ e306 x := fun p306 => c2235 h p306 p316
  let n309 : ¬ e309 x := fun p309 => c2247 h p309 p316
  let p139 : e139 x := Classical.byContradiction fun n139 => c2881 h p316 n309 n301 n179 n177 n139 n123 n121 n135 n163 n175 p51
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306

theorem c2891 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e159 x) → (¬ e67 x) → (¬ e151 x) → (¬ e165 x) → (¬ e167 x) → (¬ e111 x) → e51 x → False :=
  fun n159 n67 n151 n165 n167 n111 p51 =>
  let n127 : ¬ e127 x := fun p127 => c2870 h p127 n151 n111 p51
  let n163 : ¬ e163 x := fun p163 => c2872 h p163 n165 n167 n111 p51
  let n175 : ¬ e175 x := fun p175 => c2873 h p175 n111 p51
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n70 : ¬ e70 x := fun p70 => c2882 h p70 n159 n151 n165 n167 n111 p51
  let p135 : e135 x := Classical.byContradiction fun n135 => c2890 h n135 n70 n159 n67 n127 n151 n163 n165 n167 n175 p51
  let n73 : ¬ e73 x := fun p73 => c661 h p73 p135
  let n79 : ¬ e79 x := fun p79 => c728 h p79 p135
  let n236 : ¬ e236 x := fun p236 => c1416 h p135 p236
  let n238 : ¬ e238 x := fun p238 => c1417 h p135 p238
  let n240 : ¬ e240 x := fun p240 => c1418 h p135 p240
  c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240

theorem c2892 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → e159 x → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p316 p159 n163 n175 p51 =>
  let n309 : ¬ e309 x := fun p309 => c1772 h p159 p309
  let n179 : ¬ e179 x := fun p179 => c1766 h p159 p179
  let n177 : ¬ e177 x := fun p177 => c1765 h p159 p177
  let n139 : ¬ e139 x := fun p139 => c1474 h p139 p159
  let n135 : ¬ e135 x := fun p135 => c1387 h p135 p159
  let n123 : ¬ e123 x := fun p123 => c1223 h p123 p159
  let n121 : ¬ e121 x := fun p121 => c1200 h p121 p159
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  c2881 h p316 n309 n301 n179 n177 n139 n123 n121 n135 n163 n175 p51

theorem c2893 {x : ℕ → ℤ} (h : OddEvenBad x) : e159 x → (¬ e127 x) → (¬ e151 x) → (¬ e163 x) → (¬ e165 x) → (¬ e167 x) → (¬ e175 x) → e51 x → False :=
  fun p159 n127 n151 n163 n165 n167 n175 p51 =>
  let n189 : ¬ e189 x := fun p189 => c2869 h p189 n151 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n121 : ¬ e121 x := fun p121 => c1200 h p121 p159
  let n123 : ¬ e123 x := fun p123 => c1223 h p123 p159
  let n135 : ¬ e135 x := fun p135 => c1387 h p135 p159
  let n139 : ¬ e139 x := fun p139 => c1474 h p139 p159
  let n177 : ¬ e177 x := fun p177 => c1765 h p159 p177
  let n179 : ¬ e179 x := fun p179 => c1766 h p159 p179
  let n191 : ¬ e191 x := fun p191 => c1769 h p159 p191
  let n303 : ¬ e303 x := fun p303 => c1770 h p159 p303
  let n309 : ¬ e309 x := fun p309 => c1772 h p159 p309
  let n316 : ¬ e316 x := fun p316 => c2892 h p316 p159 n163 n175 p51
  let p304 : e304 x := Classical.byContradiction fun n304 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2894 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e309 x) → (¬ e179 x) → (¬ e177 x) → (¬ e139 x) → (¬ e135 x) → (¬ e121 x) → (¬ e123 x) → (¬ e163 x) → (¬ e175 x) → e51 x → False :=
  fun p304 n309 n179 n177 n139 n135 n121 n123 n163 n175 p51 =>
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2895 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e151 x) → (¬ e165 x) → (¬ e167 x) → (¬ e111 x) → e51 x → False :=
  fun n151 n165 n167 n111 p51 =>
  let n163 : ¬ e163 x := fun p163 => c2872 h p163 n165 n167 n111 p51
  let n175 : ¬ e175 x := fun p175 => c2873 h p175 n111 p51
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n189 : ¬ e189 x := fun p189 => c2869 h p189 n151 p51
  let n127 : ¬ e127 x := fun p127 => c2870 h p127 n151 n111 p51
  let n159 : ¬ e159 x := fun p159 => c2893 h p159 n127 n151 n163 n165 n167 n175 p51
  let n70 : ¬ e70 x := fun p70 => c2882 h p70 n159 n151 n165 n167 n111 p51
  let p67 : e67 x := Classical.byContradiction fun n67 => c2891 h n159 n67 n151 n165 n167 n111 p51
  let n123 : ¬ e123 x := fun p123 => c2829 h p123 n70 n155 p51
  let n121 : ¬ e121 x := fun p121 => c2831 h p121 n155 n70 p51
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n309 : ¬ e309 x := fun p309 => c602 h p67 p309
  let n304 : ¬ e304 x := fun p304 => c2894 h p304 n309 n179 n177 n139 n135 n121 n123 n163 n175 p51
  let p316 : e316 x := Classical.byContradiction fun n316 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  c2881 h p316 n309 n301 n179 n177 n139 n123 n121 n135 n163 n175 p51

theorem c2896 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e302 x) → (¬ e309 x) → (¬ e305 x) → (¬ e303 x) → (¬ e301 x) → (¬ e179 x) → (¬ e177 x) → (¬ e171 x) → (¬ e169 x) → (¬ e161 x) → (¬ e139 x) → (¬ e135 x) → (¬ e131 x) → (¬ e129 x) → (¬ e127 x) → (¬ e123 x) → (¬ e121 x) → (¬ e163 x) → (¬ e165 x) → (¬ e167 x) → (¬ e175 x) → e51 x → False :=
  fun n302 n309 n305 n303 n301 n179 n177 n171 n169 n161 n139 n135 n131 n129 n127 n123 n121 n163 n165 n167 n175 p51 =>
  let n304 : ¬ e304 x := fun p304 => c2894 h p304 n309 n179 n177 n139 n135 n121 n123 n163 n175 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let p310 : e310 x := Classical.byContradiction fun n310 => c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310
  let p306 : e306 x := Classical.byContradiction fun n306 => c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306
  c2234 h p306 p310

theorem c2897 {x : ℕ → ℤ} (h : OddEvenBad x) : e319 x → (¬ e143 x) → (¬ e311 x) → (¬ e181 x) → (¬ e183 x) → (¬ e318 x) → (¬ e312 x) → (¬ e304 x) → (¬ e303 x) → (¬ e127 x) → (¬ e165 x) → (¬ e167 x) → e51 x → False :=
  fun p319 n143 n311 n181 n183 n318 n312 n304 n303 n127 n165 n167 p51 =>
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n193 : ¬ e193 x := fun p193 => c2062 h p193 p319
  let n195 : ¬ e195 x := fun p195 => c2073 h p195 p319
  let n317 : ¬ e317 x := fun p317 => c2255 h p317 p319
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c2898 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e311 x) → (¬ e181 x) → (¬ e183 x) → (¬ e318 x) → (¬ e312 x) → (¬ e304 x) → (¬ e303 x) → (¬ e159 x) → (¬ e135 x) → (¬ e127 x) → (¬ e165 x) → (¬ e167 x) → (¬ e175 x) → e51 x → False :=
  fun n143 n311 n181 n183 n318 n312 n304 n303 n159 n135 n127 n165 n167 n175 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n319 : ¬ e319 x := fun p319 => c2897 h p319 n143 n311 n181 n183 n318 n312 n304 n303 n127 n165 n167 p51
  let p199 : e199 x := Classical.byContradiction fun n199 => c79 h n133 n173 n307 n135 n175 n308 n141 n181 n311 n143 n183 n312 n157 n197 n319 n159 n199 n320
  let n193 : ¬ e193 x := fun p193 => c2056 h p193 p199
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let n317 : ¬ e317 x := fun p317 => c2086 h p199 p317
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c2899 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → e302 x → (¬ e309 x) → (¬ e305 x) → (¬ e179 x) → (¬ e177 x) → (¬ e171 x) → (¬ e169 x) → (¬ e159 x) → (¬ e139 x) → (¬ e131 x) → (¬ e129 x) → e51 x → False :=
  fun p143 p302 n309 n305 n179 n177 n171 n169 n159 n139 n131 n129 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n147 : ¬ e147 x := fun p147 => c1562 h p143 p147
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n193 : ¬ e193 x := fun p193 => c1576 h p143 p193
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let n317 : ¬ e317 x := fun p317 => c1582 h p143 p317
  let n319 : ¬ e319 x := fun p319 => c1583 h p143 p319
  let n187 : ¬ e187 x := fun p187 => c2679 h p143 p187 p302
  let p195 : e195 x := Classical.byContradiction fun n195 => c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318
  let p199 : e199 x := Classical.byContradiction fun n199 => c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320
  c2066 h p195 p199

theorem c2900 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → e302 x → e151 x → e51 x → False :=
  fun p311 p302 p151 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n309 : ¬ e309 x := fun p309 => c1686 h p151 p309
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n139 : ¬ e139 x := fun p139 => c1470 h p139 p151
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n147 : ¬ e147 x := fun p147 => c1628 h p147 p311
  let n187 : ¬ e187 x := fun p187 => c2017 h p187 p311
  let n195 : ¬ e195 x := fun p195 => c2071 h p195 p311
  let n199 : ¬ e199 x := fun p199 => c2084 h p199 p311
  let n313 : ¬ e313 x := fun p313 => c2251 h p311 p313
  let n185 : ¬ e185 x := fun p185 => c2695 h p151 p185 p311
  let n145 : ¬ e145 x := fun p145 => c2690 h p145 p302 p311
  let p319 : e319 x := Classical.byContradiction fun n319 => c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320
  let n193 : ¬ e193 x := fun p193 => c2062 h p193 p319
  let n317 : ¬ e317 x := fun p317 => c2255 h p317 p319
  c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318

theorem c2901 {x : ℕ → ℤ} (h : OddEvenBad x) : e181 x → e302 x → (¬ e305 x) → (¬ e171 x) → (¬ e169 x) → (¬ e131 x) → (¬ e129 x) → e51 x → False :=
  fun p181 p302 n305 n171 n169 n131 n129 p51 =>
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n147 : ¬ e147 x := fun p147 => c1623 h p147 p181
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n193 : ¬ e193 x := fun p193 => c1939 h p181 p193
  let n195 : ¬ e195 x := fun p195 => c1940 h p181 p195
  let n313 : ¬ e313 x := fun p313 => c1953 h p181 p313
  let n317 : ¬ e317 x := fun p317 => c1955 h p181 p317
  let n145 : ¬ e145 x := fun p145 => c2684 h p145 p181 p302
  c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318

theorem c2902 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e70 x) → (¬ e259 x) → (¬ e253 x) → (¬ e58 x) → (¬ e260 x) → (¬ e258 x) → (¬ e257 x) → (¬ e254 x) → (¬ e199 x) → (¬ e195 x) → (¬ e193 x) → (¬ e187 x) → (¬ e185 x) → (¬ e61 x) → e302 x → e151 x → e51 x → False :=
  fun n70 n259 n253 n58 n260 n258 n257 n254 n199 n195 n193 n187 n185 n61 p302 p151 p51 =>
  let n255 : ¬ e255 x := fun p255 => c1671 h p151 p255
  let n249 : ¬ e249 x := fun p249 => c1670 h p151 p249
  let n245 : ¬ e245 x := fun p245 => c1668 h p151 p245
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n79 : ¬ e79 x := fun p79 => c732 h p79 p151
  let n73 : ¬ e73 x := fun p73 => c664 h p73 p151
  let n67 : ¬ e67 x := fun p67 => c591 h p67 p151
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let p256 : e256 x := Classical.byContradiction fun n256 => c56 h n64 n189 n255 n67 n191 n256 n70 n193 n257 n73 n195 n258 n76 n197 n259 n79 n199 n260
  let n246 : ¬ e246 x := fun p246 => c2147 h p246 p256
  let n250 : ¬ e250 x := fun p250 => c2151 h p250 p256
  let n10 : ¬ e10 x := fun p10 => c2286 h p10 p151 p256
  let n13 : ¬ e13 x := fun p13 => c2342 h p13 p151 p256
  let p11 : e11 x := Classical.byContradiction fun n11 => c2773 h n11 n10 n13
  let n37 : ¬ e37 x := fun p37 => c2300 h p11 p37 p302
  let p34 : e34 x := Classical.byContradiction fun n34 => c54 h n34 n169 n245 n37 n171 n246 n58 n185 n253 n61 n187 n254 n70 n193 n257 n73 n195 n258
  let n46 : ¬ e46 x := fun p46 => c162 h p34 p46
  let n49 : ¬ e49 x := fun p49 => c163 h p34 p49
  c55 h n46 n177 n249 n49 n179 n250 n58 n185 n253 n61 n187 n254 n76 n197 n259 n79 n199 n260

theorem c2903 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e165 x) → (¬ e167 x) → (¬ e111 x) → e51 x → False :=
  fun n165 n167 n111 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n175 : ¬ e175 x := fun p175 => c2873 h p175 n111 p51
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n163 : ¬ e163 x := fun p163 => c2872 h p163 n165 n167 n111 p51
  let p151 : e151 x := Classical.byContradiction fun n151 => c2895 h n151 n165 n167 n111 p51
  let n115 : ¬ e115 x := fun p115 => c1120 h p115 p151
  let n119 : ¬ e119 x := fun p119 => c1155 h p119 p151
  let n121 : ¬ e121 x := fun p121 => c1198 h p121 p151
  let n123 : ¬ e123 x := fun p123 => c1219 h p123 p151
  let n127 : ¬ e127 x := fun p127 => c1281 h p127 p151
  let n129 : ¬ e129 x := fun p129 => c1308 h p129 p151
  let n131 : ¬ e131 x := fun p131 => c1311 h p131 p151
  let n135 : ¬ e135 x := fun p135 => c1383 h p135 p151
  let n139 : ¬ e139 x := fun p139 => c1470 h p139 p151
  let n159 : ¬ e159 x := fun p159 => c1646 h p151 p159
  let n161 : ¬ e161 x := fun p161 => c1648 h p151 p161
  let n169 : ¬ e169 x := fun p169 => c1653 h p151 p169
  let n171 : ¬ e171 x := fun p171 => c1654 h p151 p171
  let n177 : ¬ e177 x := fun p177 => c1658 h p151 p177
  let n179 : ¬ e179 x := fun p179 => c1660 h p151 p179
  let n189 : ¬ e189 x := fun p189 => c1661 h p151 p189
  let n191 : ¬ e191 x := fun p191 => c1663 h p151 p191
  let n295 : ¬ e295 x := fun p295 => c1681 h p151 p295
  let n301 : ¬ e301 x := fun p301 => c1682 h p151 p301
  let n303 : ¬ e303 x := fun p303 => c1683 h p151 p303
  let n305 : ¬ e305 x := fun p305 => c1684 h p151 p305
  let n309 : ¬ e309 x := fun p309 => c1686 h p151 p309
  let n304 : ¬ e304 x := fun p304 => c2894 h p304 n309 n179 n177 n139 n135 n121 n123 n163 n175 p51
  let p302 : e302 x := Classical.byContradiction fun n302 => c2896 h n302 n309 n305 n303 n301 n179 n177 n171 n169 n161 n139 n135 n131 n129 n127 n123 n121 n163 n165 n167 n175 p51
  let n310 : ¬ e310 x := fun p310 => c2215 h p302 p310
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let n143 : ¬ e143 x := fun p143 => c2899 h p143 p302 n309 n305 n179 n177 n171 n169 n159 n139 n131 n129 p51
  let n311 : ¬ e311 x := fun p311 => c2900 h p311 p302 p151 p51
  let n181 : ¬ e181 x := fun p181 => c2901 h p181 p302 n305 n171 n169 n131 n129 p51
  let p183 : e183 x := Classical.byContradiction fun n183 => c2898 h n143 n311 n181 n183 n318 n312 n304 n303 n159 n135 n127 n165 n167 n175 p51
  let n61 : ¬ e61 x := fun p61 => c535 h p61 p183
  let n147 : ¬ e147 x := fun p147 => c1624 h p147 p183
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n254 : ¬ e254 x := fun p254 => c1977 h p183 p254
  let n257 : ¬ e257 x := fun p257 => c1978 h p183 p257
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n299 : ¬ e299 x := fun p299 => c1986 h p183 p299
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n313 : ¬ e313 x := fun p313 => c1990 h p183 p313
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  let p145 : e145 x := Classical.byContradiction fun n145 => c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320
  let n58 : ¬ e58 x := fun p58 => c506 h p58 p145
  let n253 : ¬ e253 x := fun p253 => c1607 h p145 p253
  let n259 : ¬ e259 x := fun p259 => c1608 h p145 p259
  let p70 : e70 x := Classical.byContradiction fun n70 => c2902 h n70 n259 n253 n58 n260 n258 n257 n254 n199 n195 n193 n187 n185 n61 p302 p151 p51
  let n296 : ¬ e296 x := fun p296 => c2534 h p70 p183 p296
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300

theorem c2904 {x : ℕ → ℤ} (h : OddEvenBad x) : e165 x → (¬ e111 x) → e51 x → False :=
  fun p165 n111 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n175 : ¬ e175 x := fun p175 => c2873 h p175 n111 p51
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n141 : ¬ e141 x := fun p141 => c407 h p51 p141
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n67 : ¬ e67 x := fun p67 => c592 h p67 p165
  let n73 : ¬ e73 x := fun p73 => c667 h p73 p165
  let n79 : ¬ e79 x := fun p79 => c733 h p79 p165
  let n115 : ¬ e115 x := fun p115 => c1123 h p115 p165
  let n119 : ¬ e119 x := fun p119 => c1156 h p119 p165
  let n135 : ¬ e135 x := fun p135 => c1391 h p135 p165
  let n143 : ¬ e143 x := fun p143 => c1569 h p143 p165
  let n151 : ¬ e151 x := fun p151 => c1651 h p151 p165
  let n159 : ¬ e159 x := fun p159 => c1761 h p159 p165
  let n181 : ¬ e181 x := fun p181 => c1796 h p165 p181
  let n199 : ¬ e199 x := fun p199 => c1798 h p165 p199
  let n236 : ¬ e236 x := fun p236 => c1801 h p165 p236
  let n238 : ¬ e238 x := fun p238 => c1802 h p165 p238
  let n240 : ¬ e240 x := fun p240 => c1803 h p165 p240
  let n276 : ¬ e276 x := fun p276 => c1806 h p165 p276
  let n280 : ¬ e280 x := fun p280 => c1807 h p165 p280
  let n312 : ¬ e312 x := fun p312 => c1809 h p165 p312
  let p70 : e70 x := Classical.byContradiction fun n70 => c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  let p278 : e278 x := Classical.byContradiction fun n278 => c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280
  let n183 : ¬ e183 x := fun p183 => c1981 h p183 p278
  let n311 : ¬ e311 x := fun p311 => c2172 h p278 p311
  c79 h n133 n173 n307 n135 n175 n308 n141 n181 n311 n143 n183 n312 n157 n197 n319 n159 n199 n320

theorem c2905 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e111 x) → e51 x → False :=
  fun n111 p51 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n155 : ¬ e155 x := fun p155 => c2867 h p155 p51
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n237 : ¬ e237 x := fun p237 => c414 h p51 p237
  let n235 : ¬ e235 x := fun p235 => c413 h p51 p235
  let n197 : ¬ e197 x := fun p197 => c412 h p51 p197
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n153 : ¬ e153 x := fun p153 => c409 h p51 p153
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n117 : ¬ e117 x := fun p117 => c403 h p51 p117
  let n109 : ¬ e109 x := fun p109 => c402 h p51 p109
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n64 : ¬ e64 x := fun p64 => c399 h p51 p64
  let n175 : ¬ e175 x := fun p175 => c2873 h p175 n111 p51
  let n165 : ¬ e165 x := fun p165 => c2904 h p165 n111 p51
  let p167 : e167 x := Classical.byContradiction fun n167 => c2903 h n165 n167 n111 p51
  let n67 : ¬ e67 x := fun p67 => c593 h p67 p167
  let n73 : ¬ e73 x := fun p73 => c668 h p73 p167
  let n79 : ¬ e79 x := fun p79 => c734 h p79 p167
  let n115 : ¬ e115 x := fun p115 => c1124 h p115 p167
  let n119 : ¬ e119 x := fun p119 => c1157 h p119 p167
  let n135 : ¬ e135 x := fun p135 => c1393 h p135 p167
  let n139 : ¬ e139 x := fun p139 => c1479 h p139 p167
  let n151 : ¬ e151 x := fun p151 => c1652 h p151 p167
  let n159 : ¬ e159 x := fun p159 => c1762 h p159 p167
  let n179 : ¬ e179 x := fun p179 => c1812 h p167 p179
  let n191 : ¬ e191 x := fun p191 => c1813 h p167 p191
  let n195 : ¬ e195 x := fun p195 => c1814 h p167 p195
  let n199 : ¬ e199 x := fun p199 => c1815 h p167 p199
  let n236 : ¬ e236 x := fun p236 => c1818 h p167 p236
  let n238 : ¬ e238 x := fun p238 => c1819 h p167 p238
  let n240 : ¬ e240 x := fun p240 => c1820 h p167 p240
  let n276 : ¬ e276 x := fun p276 => c1827 h p167 p276
  let n280 : ¬ e280 x := fun p280 => c1828 h p167 p280
  let n318 : ¬ e318 x := fun p318 => c1834 h p167 p318
  let n189 : ¬ e189 x := fun p189 => c2869 h p189 n151 p51
  let p70 : e70 x := Classical.byContradiction fun n70 => c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n193 : ¬ e193 x := fun p193 => c628 h p70 p193
  let n275 : ¬ e275 x := fun p275 => c630 h p70 p275
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  let n317 : ¬ e317 x := fun p317 => c634 h p70 p317
  let n319 : ¬ e319 x := fun p319 => c635 h p70 p319
  let p278 : e278 x := Classical.byContradiction fun n278 => c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280
  let p316 : e316 x := Classical.byContradiction fun n316 => c82 h n149 n189 n315 n151 n191 n316 n153 n193 n317 n155 n195 n318 n157 n197 n319 n159 n199 n320
  let n121 : ¬ e121 x := fun p121 => c1210 h p121 p278
  let n123 : ¬ e123 x := fun p123 => c1242 h p123 p278
  let n177 : ¬ e177 x := fun p177 => c1909 h p177 p278
  let n163 : ¬ e163 x := fun p163 => c1793 h p163 p316
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  let n309 : ¬ e309 x := fun p309 => c2247 h p309 p316
  c2881 h p316 n309 n301 n179 n177 n139 n123 n121 n135 n163 n175 p51

theorem c2906 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e309 x) → (¬ e303 x) → e51 x → False :=
  fun n309 n303 p51 =>
  let p111 : e111 x := Classical.byContradiction fun n111 => c2905 h n111 p51
  let n151 : ¬ e151 x := fun p151 => c1057 h p111 p151
  let n135 : ¬ e135 x := fun p135 => c1053 h p111 p135
  let n189 : ¬ e189 x := fun p189 => c2869 h p189 n151 p51
  let n175 : ¬ e175 x := fun p175 => c1064 h p111 p175
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n308 : ¬ e308 x := fun p308 => c2862 h p308 p51
  let n301 : ¬ e301 x := fun p301 => c2759 h p301 n308 p111 n303 n165 n167 n175 n189 n135 n151 p51
  let n191 : ¬ e191 x := fun p191 => c1067 h p111 p191
  let n179 : ¬ e179 x := fun p179 => c1066 h p111 p179
  let n177 : ¬ e177 x := fun p177 => c1065 h p111 p177
  let n163 : ¬ e163 x := fun p163 => c1059 h p111 p163
  let n139 : ¬ e139 x := fun p139 => c1055 h p111 p139
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n123 : ¬ e123 x := fun p123 => c1047 h p111 p123
  let n121 : ¬ e121 x := fun p121 => c1046 h p111 p121
  let n315 : ¬ e315 x := fun p315 => c417 h p51 p315
  let n307 : ¬ e307 x := fun p307 => c416 h p51 p307
  let n173 : ¬ e173 x := fun p173 => c411 h p51 p173
  let n149 : ¬ e149 x := fun p149 => c408 h p51 p149
  let n133 : ¬ e133 x := fun p133 => c405 h p51 p133
  let n125 : ¬ e125 x := fun p125 => c404 h p51 p125
  let n304 : ¬ e304 x := fun p304 => c2894 h p304 n309 n179 n177 n139 n135 n121 n123 n163 n175 p51
  let n316 : ¬ e316 x := fun p316 => c2881 h p316 n309 n301 n179 n177 n139 n123 n121 n135 n163 n175 p51
  c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316


end Erdos789.Ten
