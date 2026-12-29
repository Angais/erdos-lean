import ErdosNotes.P789.Ten.Deduce01

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c3154 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e195 x) → (¬ e187 x) → (¬ e155 x) → e308 x → e95 x → False :=
  fun p143 n195 n187 n155 p308 p95 =>
  let n147 : ¬ e147 x := fun p147 => c3152 h p147 p308 p95
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n316 : ¬ e316 x := fun p316 => c2244 h p308 p316
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let n309 : ¬ e309 x := fun p309 => c879 h p95 p309
  let n189 : ¬ e189 x := fun p189 => c867 h p95 p189
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n137 : ¬ e137 x := fun p137 => c859 h p95 p137
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n153 : ¬ e153 x := fun p153 => c1564 h p143 p153
  let n157 : ¬ e157 x := fun p157 => c1567 h p143 p157
  let n159 : ¬ e159 x := fun p159 => c1568 h p143 p159
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n193 : ¬ e193 x := fun p193 => c1576 h p143 p193
  let n197 : ¬ e197 x := fun p197 => c1577 h p143 p197
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let n317 : ¬ e317 x := fun p317 => c1582 h p143 p317
  let n319 : ¬ e319 x := fun p319 => c1583 h p143 p319
  let n199 : ¬ e199 x := fun p199 => c2683 h p143 p199 p308
  let p139 : e139 x := Classical.byContradiction fun n139 => c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310
  let p151 : e151 x := Classical.byContradiction fun n151 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  c1470 h p139 p151

theorem c3155 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e187 x) → (¬ e141 x) → (¬ e183 x) → e308 x → e95 x → False :=
  fun n187 n141 n183 p308 p95 =>
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n147 : ¬ e147 x := fun p147 => c3152 h p147 p308 p95
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n316 : ¬ e316 x := fun p316 => c2244 h p308 p316
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let n309 : ¬ e309 x := fun p309 => c879 h p95 p309
  let n189 : ¬ e189 x := fun p189 => c867 h p95 p189
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n137 : ¬ e137 x := fun p137 => c859 h p95 p137
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n195 : ¬ e195 x := fun p195 => c3149 h p195 n187 n141 n183 n147 p13 p308 n121
  let n143 : ¬ e143 x := fun p143 => c3154 h p143 n195 n187 n155 p308 p95
  let p181 : e181 x := Classical.byContradiction fun n181 => c3153 h n143 n181 n187 n141 n183 p308 p95
  let n159 : ¬ e159 x := fun p159 => c1767 h p159 p181
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n193 : ¬ e193 x := fun p193 => c1939 h p181 p193
  let n197 : ¬ e197 x := fun p197 => c1941 h p181 p197
  let n199 : ¬ e199 x := fun p199 => c1942 h p181 p199
  let n313 : ¬ e313 x := fun p313 => c1953 h p181 p313
  let n317 : ¬ e317 x := fun p317 => c1955 h p181 p317
  let n319 : ¬ e319 x := fun p319 => c1957 h p181 p319
  let n145 : ¬ e145 x := fun p145 => c2685 h p145 p181 p308
  let n153 : ¬ e153 x := fun p153 => c2697 h p153 p181 p308
  let n157 : ¬ e157 x := fun p157 => c2711 h p157 p181 p308
  let p139 : e139 x := Classical.byContradiction fun n139 => c3048 h n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310
  let p151 : e151 x := Classical.byContradiction fun n151 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  c1470 h p139 p151

theorem c3156 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e183 x) → e308 x → e95 x → False :=
  fun n141 n183 p308 p95 =>
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n303 : ¬ e303 x := fun p303 => c877 h p95 p303
  let n283 : ¬ e283 x := fun p283 => c875 h p95 p283
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n87 : ¬ e87 x := fun p87 => c773 h p87 p95
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let p187 : e187 x := Classical.byContradiction fun n187 => c3155 h n187 n141 n183 p308 p95
  let n181 : ¬ e181 x := fun p181 => c1937 h p181 p187
  let n193 : ¬ e193 x := fun p193 => c2012 h p187 p193
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n298 : ¬ e298 x := fun p298 => c2016 h p187 p298
  let n311 : ¬ e311 x := fun p311 => c2017 h p187 p311
  let n317 : ¬ e317 x := fun p317 => c2018 h p187 p317
  let n143 : ¬ e143 x := fun p143 => c2680 h p143 p187 p308
  let p153 : e153 x := Classical.byContradiction fun n153 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298

theorem c3157 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → e308 x → e95 x → False :=
  fun n183 p308 p95 =>
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n283 : ¬ e283 x := fun p283 => c875 h p95 p283
  let n281 : ¬ e281 x := fun p281 => c874 h p95 p281
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n87 : ¬ e87 x := fun p87 => c773 h p87 p95
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  let n81 : ¬ e81 x := fun p81 => c760 h p81 p95
  let p141 : e141 x := Classical.byContradiction fun n141 => c3156 h n141 n183 p308 p95
  let n101 : ¬ e101 x := fun p101 => c928 h p101 p141
  let n181 : ¬ e181 x := fun p181 => c1525 h p141 p181
  let n185 : ¬ e185 x := fun p185 => c1527 h p141 p185
  let n193 : ¬ e193 x := fun p193 => c1529 h p141 p193
  let n291 : ¬ e291 x := fun p291 => c1546 h p141 p291
  let n293 : ¬ e293 x := fun p293 => c1547 h p141 p293
  let n297 : ¬ e297 x := fun p297 => c1548 h p141 p297
  let n292 : ¬ e292 x := fun p292 => c2336 h p13 p141 p292
  let n294 : ¬ e294 x := fun p294 => c2337 h p13 p141 p294
  let n298 : ¬ e298 x := fun p298 => c2338 h p13 p141 p298
  let n187 : ¬ e187 x := fun p187 => c2673 h p141 p187 p308
  let n195 : ¬ e195 x := fun p195 => c2674 h p141 p195 p308
  let p113 : e113 x := Classical.byContradiction fun n113 => c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298
  let p105 : e105 x := Classical.byContradiction fun n105 => c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294
  c1018 h p105 p113

theorem c3158 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e95 x → False :=
  fun p308 p95 =>
  let n189 : ¬ e189 x := fun p189 => c867 h p95 p189
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n111 : ¬ e111 x := fun p111 => c851 h p95 p111
  let n109 : ¬ e109 x := fun p109 => c849 h p95 p109
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n99 : ¬ e99 x := fun p99 => c846 h p95 p99
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n119 : ¬ e119 x := fun p119 => c2330 h p13 p119 p308
  let n179 : ¬ e179 x := fun p179 => c2345 h p13 p179 p308
  let p183 : e183 x := Classical.byContradiction fun n183 => c3157 h n183 p308 p95
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n197 : ¬ e197 x := fun p197 => c1973 h p183 p197
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n293 : ¬ e293 x := fun p293 => c1982 h p183 p293
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n299 : ¬ e299 x := fun p299 => c1986 h p183 p299
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n105 : ¬ e105 x := fun p105 => c2641 h p105 p183 p308
  let n113 : ¬ e113 x := fun p113 => c2647 h p113 p183 p308
  let n117 : ¬ e117 x := fun p117 => c2659 h p117 p183 p308
  let p290 : e290 x := Classical.byContradiction fun n290 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  let p296 : e296 x := Classical.byContradiction fun n296 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  c2193 h p290 p296

theorem c3159 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → (¬ e139 x) → (¬ e179 x) → (¬ e302 x) → e95 x → False :=
  fun p316 n139 n179 n302 p95 =>
  let n308 : ¬ e308 x := fun p308 => c3158 h p308 p95
  let n309 : ¬ e309 x := fun p309 => c879 h p95 p309
  let n307 : ¬ e307 x := fun p307 => c878 h p95 p307
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n175 : ¬ e175 x := fun p175 => c865 h p95 p175
  let n173 : ¬ e173 x := fun p173 => c863 h p95 p173
  let n137 : ¬ e137 x := fun p137 => c859 h p95 p137
  let n135 : ¬ e135 x := fun p135 => c858 h p95 p135
  let n133 : ¬ e133 x := fun p133 => c857 h p95 p133
  let n123 : ¬ e123 x := fun p123 => c854 h p95 p123
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n161 : ¬ e161 x := fun p161 => c1788 h p161 p316
  let n163 : ¬ e163 x := fun p163 => c1793 h p163 p316
  let n301 : ¬ e301 x := fun p301 => c2210 h p301 p316
  let n310 : ¬ e310 x := fun p310 => c2249 h p310 p316
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3161 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e139 x) → (¬ e163 x) → (¬ e161 x) → (¬ e151 x) → (¬ e179 x) → (¬ e191 x) → (¬ e302 x) → e95 x → False :=
  fun n139 n163 n161 n151 n179 n191 n302 p95 =>
  let n308 : ¬ e308 x := fun p308 => c3158 h p308 p95
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let n309 : ¬ e309 x := fun p309 => c879 h p95 p309
  let n307 : ¬ e307 x := fun p307 => c878 h p95 p307
  let n303 : ¬ e303 x := fun p303 => c877 h p95 p303
  let n189 : ¬ e189 x := fun p189 => c867 h p95 p189
  let n177 : ¬ e177 x := fun p177 => c866 h p95 p177
  let n175 : ¬ e175 x := fun p175 => c865 h p95 p175
  let n173 : ¬ e173 x := fun p173 => c863 h p95 p173
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n137 : ¬ e137 x := fun p137 => c859 h p95 p137
  let n135 : ¬ e135 x := fun p135 => c858 h p95 p135
  let n133 : ¬ e133 x := fun p133 => c857 h p95 p133
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n123 : ¬ e123 x := fun p123 => c854 h p95 p123
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n316 : ¬ e316 x := fun p316 => c3159 h p316 n139 n179 n302 p95
  let p304 : e304 x := Classical.byContradiction fun n304 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n301 : ¬ e301 x := fun p301 => c2208 h p301 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c3164 {x : ℕ → ℤ} (h : OddEvenBad x) : e118 x → (¬ e63 x) → (¬ e40 x) → (¬ e39 x) → (¬ e80 x) → (¬ e75 x) → (¬ e69 x) → (¬ e62 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e70 x) → e139 x → (¬ e76 x) → (¬ e61 x) → e95 x → False :=
  fun p118 n63 n40 n39 n80 n75 n69 n62 n60 n58 n57 n56 n55 n54 n52 n70 p139 n76 n61 p95 =>
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n74 : ¬ e74 x := fun p74 => c680 h p74 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n68 : ¬ e68 x := fun p68 => c604 h p68 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n44 : ¬ e44 x := fun p44 => c337 h p44 p95
  let n43 : ¬ e43 x := fun p43 => c306 h p43 p95
  let n42 : ¬ e42 x := fun p42 => c276 h p42 p95
  let n53 : ¬ e53 x := fun p53 => c436 h p53 p118
  let n59 : ¬ e59 x := fun p59 => c513 h p59 p118
  let n71 : ¬ e71 x := fun p71 => c638 h p71 p118
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let p64 : e64 x := Classical.byContradiction fun n64 => c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c3168 {x : ℕ → ℤ} (h : OddEvenBad x) : e118 x → (¬ e63 x) → (¬ e65 x) → (¬ e64 x) → (¬ e80 x) → (¬ e76 x) → (¬ e75 x) → (¬ e69 x) → (¬ e70 x) → e139 x → False :=
  fun p118 n63 n65 n64 n80 n76 n75 n69 n70 p139 =>
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n74 : ¬ e74 x := fun p74 => c680 h p74 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n68 : ¬ e68 x := fun p68 => c604 h p68 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n71 : ¬ e71 x := fun p71 => c638 h p71 p118
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79

theorem c3175 {x : ℕ → ℤ} (h : OddEvenBad x) : e69 x → (¬ e64 x) → (¬ e76 x) → (¬ e70 x) → e139 x → False :=
  fun p69 n64 n76 n70 p139 =>
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n153 : ¬ e153 x := fun p153 => c615 h p69 p153
  let n157 : ¬ e157 x := fun p157 => c616 h p69 p157
  let n237 : ¬ e237 x := fun p237 => c618 h p69 p237
  let n239 : ¬ e239 x := fun p239 => c619 h p69 p239
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3176 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → (¬ e153 x) → (¬ e157 x) → (¬ e64 x) → (¬ e40 x) → (¬ e80 x) → (¬ e63 x) → (¬ e75 x) → (¬ e76 x) → e317 x → e139 x → False :=
  fun p237 n153 n157 n64 n40 n80 n63 n75 n76 p317 p139 =>
  let n70 : ¬ e70 x := fun p70 => c634 h p70 p317
  let n69 : ¬ e69 x := fun p69 => c3175 h p69 n64 n76 n70 p139
  let n113 : ¬ e113 x := fun p113 => c1103 h p113 p317
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n74 : ¬ e74 x := fun p74 => c680 h p74 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n68 : ¬ e68 x := fun p68 => c604 h p68 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n53 : ¬ e53 x := fun p53 => c440 h p53 p237
  let n54 : ¬ e54 x := fun p54 => c457 h p54 p237
  let n56 : ¬ e56 x := fun p56 => c490 h p56 p237
  let n71 : ¬ e71 x := fun p71 => c641 h p71 p237
  let n154 : ¬ e154 x := fun p154 => c1721 h p154 p237
  let n277 : ¬ e277 x := fun p277 => c2129 h p237 p277
  let n279 : ¬ e279 x := fun p279 => c2131 h p237 p279
  let p158 : e158 x := Classical.byContradiction fun n158 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n77 : ¬ e77 x := fun p77 => c705 h p77 p158
  let n117 : ¬ e117 x := fun p117 => c1139 h p117 p158
  let p65 : e65 x := Classical.byContradiction fun n65 => c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79
  let p109 : e109 x := Classical.byContradiction fun n109 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n39 : ¬ e39 x := fun p39 => c180 h p39 p65
  let n41 : ¬ e41 x := fun p41 => c251 h p41 p65
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n43 : ¬ e43 x := fun p43 => c307 h p43 p109
  let n44 : ¬ e44 x := fun p44 => c339 h p44 p109
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c3177 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e157 x) → (¬ e64 x) → (¬ e40 x) → (¬ e80 x) → (¬ e63 x) → (¬ e75 x) → (¬ e76 x) → e317 x → e139 x → False :=
  fun n153 n157 n64 n40 n80 n63 n75 n76 p317 p139 =>
  let n70 : ¬ e70 x := fun p70 => c634 h p70 p317
  let n69 : ¬ e69 x := fun p69 => c3175 h p69 n64 n76 n70 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n237 : ¬ e237 x := fun p237 => c3176 h p237 n153 n157 n64 n40 n80 n63 n75 n76 p317 p139
  let p239 : e239 x := Classical.byContradiction fun n239 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n154 : ¬ e154 x := fun p154 => c1722 h p154 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c3182 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e183 x) → (¬ e199 x) → (¬ e181 x) → e153 x → e139 x → False :=
  fun p191 n183 n199 n181 p153 p139 =>
  let n311 : ¬ e311 x := fun p311 => c2668 h p139 p153 p311
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n307 : ¬ e307 x := fun p307 => c1507 h p139 p307
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n308 : ¬ e308 x := fun p308 => c2986 h p191 p308
  let n312 : ¬ e312 x := fun p312 => c2671 h p139 p191 p312
  c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319

theorem c3183 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e183 x) → (¬ e199 x) → (¬ e181 x) → e153 x → e139 x → False :=
  fun n308 n183 n199 n181 p153 p139 =>
  let n191 : ¬ e191 x := fun p191 => c3182 h p191 n183 n199 n181 p153 p139
  let n311 : ¬ e311 x := fun p311 => c2668 h p139 p153 p311
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n315 : ¬ e315 x := fun p315 => c1718 h p153 p315
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n307 : ¬ e307 x := fun p307 => c1507 h p139 p307
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n301 : ¬ e301 x := fun p301 => c1504 h p139 p301
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let p312 : e312 x := Classical.byContradiction fun n312 => c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319
  let n302 : ¬ e302 x := fun p302 => c2216 h p302 p312
  let n304 : ¬ e304 x := fun p304 => c2228 h p304 p312
  let p316 : e316 x := Classical.byContradiction fun n316 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let p306 : e306 x := Classical.byContradiction fun n306 => c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306
  c2235 h p306 p316

theorem c3185 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → e308 x → (¬ e191 x) → e139 x → False :=
  fun n93 p308 n191 p139 =>
  let n95 : ¬ e95 x := fun p95 => c3158 h p308 p95
  let n109 : ¬ e109 x := fun p109 => c3067 h p109 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n267 : ¬ e267 x := fun p267 => c1498 h p139 p267
  let n263 : ¬ e263 x := fun p263 => c1497 h p139 p263
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n268 : ¬ e268 x := fun p268 => c2725 h p268 p296 p308
  c3043 h n275 n264 n85 n87 n127 n125 n93 n133 n276 n95 n135 n263 n109 n267 n151 n111 n268

theorem c3186 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e187 x) → (¬ e292 x) → (¬ e83 x) → (¬ e81 x) → (¬ e291 x) → (¬ e185 x) → (¬ e181 x) → (¬ e314 x) → (¬ e312 x) → (¬ e302 x) → (¬ e282 x) → (¬ e281 x) → (¬ e183 x) → e153 x → e139 x → False :=
  fun n187 n292 n83 n81 n291 n185 n181 n314 n312 n302 n282 n281 n183 p153 p139 =>
  let n311 : ¬ e311 x := fun p311 => c2668 h p139 p153 p311
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n301 : ¬ e301 x := fun p301 => c1504 h p139 p301
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let p313 : e313 x := Classical.byContradiction fun n313 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  let n293 : ¬ e293 x := fun p293 => c2201 h p293 p313
  let n294 : ¬ e294 x := fun p294 => c2203 h p294 p313
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c3187 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → (¬ e191 x) → (¬ e183 x) → e153 x → e139 x → False :=
  fun p308 n191 n183 p153 p139 =>
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n181 : ¬ e181 x := fun p181 => c2697 h p153 p181 p308
  let n185 : ¬ e185 x := fun p185 => c2700 h p153 p185 p308
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let p93 : e93 x := Classical.byContradiction fun n93 => c3185 h n93 p308 n191 p139
  let n81 : ¬ e81 x := fun p81 => c759 h p81 p93
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2773 h n11 n10 n13
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  let p187 : e187 x := Classical.byContradiction fun n187 => c3186 h n187 n292 n83 n81 n291 n185 n181 n314 n312 n302 n282 n281 n183 p153 p139
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n298 : ¬ e298 x := fun p298 => c2016 h p187 p298
  c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298

theorem c3188 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e199 x) → (¬ e191 x) → (¬ e183 x) → (¬ e45 x) → (¬ e64 x) → (¬ e75 x) → e153 x → (¬ e76 x) → e139 x → False :=
  fun n199 n191 n183 n45 n64 n75 p153 n76 p139 =>
  let n308 : ¬ e308 x := fun p308 => c3187 h p308 n191 n183 p153 p139
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n178 : ¬ e178 x := fun p178 => c1485 h p139 p178
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let p181 : e181 x := Classical.byContradiction fun n181 => c3183 h n308 n183 n199 n181 p153 p139
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n186 : ¬ e186 x := fun p186 => c1936 h p181 p186
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n188 : ¬ e188 x := fun p188 => c1938 h p181 p188
  let n195 : ¬ e195 x := fun p195 => c1940 h p181 p195
  let n200 : ¬ e200 x := fun p200 => c1943 h p181 p200
  let n258 : ¬ e258 x := fun p258 => c1945 h p181 p258
  let n260 : ¬ e260 x := fun p260 => c1946 h p181 p260
  let p180 : e180 x := Classical.byContradiction fun n180 => c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200
  let p256 : e256 x := Classical.byContradiction fun n256 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  c1934 h p180 p256

theorem c3189 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → e153 x → e139 x → False :=
  fun p199 p153 p139 =>
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n301 : ¬ e301 x := fun p301 => c1504 h p139 p301
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let n302 : ¬ e302 x := fun p302 => c2705 h p153 p199 p302
  let n304 : ¬ e304 x := fun p304 => c2706 h p153 p199 p304
  let n306 : ¬ e306 x := fun p306 => c2707 h p153 p199 p306
  c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306

theorem c3190 {x : ℕ → ℤ} (h : OddEvenBad x) : e93 x → (¬ e228 x) → e16 x → (¬ e45 x) → (¬ e75 x) → e153 x → (¬ e76 x) → e139 x → False :=
  fun p93 n228 p16 n45 n75 p153 n76 p139 =>
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n80 : ¬ e80 x := fun p80 => c751 h p80 p153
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
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n74 : ¬ e74 x := fun p74 => c680 h p74 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n39 : ¬ e39 x := fun p39 => c185 h p39 p93
  let n40 : ¬ e40 x := fun p40 => c223 h p40 p93
  let n42 : ¬ e42 x := fun p42 => c275 h p42 p93
  let n43 : ¬ e43 x := fun p43 => c305 h p43 p93
  let n44 : ¬ e44 x := fun p44 => c335 h p44 p93
  let p231 : e231 x := Classical.byContradiction fun n231 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n53 : ¬ e53 x := fun p53 => c439 h p53 p231
  let n142 : ¬ e142 x := fun p142 => c1557 h p142 p231
  let n29 : ¬ e29 x := fun p29 => c2427 h p29 p153 p231
  let n27 : ¬ e27 x := fun p27 => c2416 h p27 p153 p231
  let n30 : ¬ e30 x := fun p30 => c2432 h p30 p153 p231
  let n31 : ¬ e31 x := fun p31 => c2436 h p31 p153 p231
  let n32 : ¬ e32 x := fun p32 => c2439 h p32 p153 p231
  let p136 : e136 x := Classical.byContradiction fun n136 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let n59 : ¬ e59 x := fun p59 => c2503 h p59 p136 p231
  let n71 : ¬ e71 x := fun p71 => c2537 h p71 p136 p231
  let n77 : ¬ e77 x := fun p77 => c2607 h p77 p136 p231
  let p28 : e28 x := Classical.byContradiction fun n28 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n46 : ¬ e46 x := fun p46 => c2355 h p16 p28 p46
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c3191 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e42 x) → (¬ e39 x) → (¬ e77 x) → (¬ e40 x) → (¬ e228 x) → e16 x → (¬ e45 x) → (¬ e75 x) → e153 x → (¬ e76 x) → e139 x → False :=
  fun n43 n42 n39 n77 n40 n228 p16 n45 n75 p153 n76 p139 =>
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n80 : ¬ e80 x := fun p80 => c751 h p80 p153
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
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n74 : ¬ e74 x := fun p74 => c680 h p74 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let p231 : e231 x := Classical.byContradiction fun n231 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n53 : ¬ e53 x := fun p53 => c439 h p53 p231
  let n142 : ¬ e142 x := fun p142 => c1557 h p142 p231
  let n29 : ¬ e29 x := fun p29 => c2427 h p29 p153 p231
  let n27 : ¬ e27 x := fun p27 => c2416 h p27 p153 p231
  let n30 : ¬ e30 x := fun p30 => c2432 h p30 p153 p231
  let n31 : ¬ e31 x := fun p31 => c2436 h p31 p153 p231
  let n32 : ¬ e32 x := fun p32 => c2439 h p32 p153 p231
  let p136 : e136 x := Classical.byContradiction fun n136 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let n59 : ¬ e59 x := fun p59 => c2503 h p59 p136 p231
  let n71 : ¬ e71 x := fun p71 => c2537 h p71 p136 p231
  let p28 : e28 x := Classical.byContradiction fun n28 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  let n44 : ¬ e44 x := fun p44 => c121 h p28 p44
  let n46 : ¬ e46 x := fun p46 => c2355 h p16 p28 p46
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c3192 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → (¬ e93 x) → e139 x → False :=
  fun p43 n93 p139 =>
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n267 : ¬ e267 x := fun p267 => c1498 h p139 p267
  let n263 : ¬ e263 x := fun p263 => c1497 h p139 p263
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n85 : ¬ e85 x := fun p85 => c303 h p43 p85
  let n87 : ¬ e87 x := fun p87 => c304 h p43 p87
  let n95 : ¬ e95 x := fun p95 => c306 h p43 p95
  let n109 : ¬ e109 x := fun p109 => c307 h p43 p109
  let n264 : ¬ e264 x := fun p264 => c2474 h p43 p139 p264
  let n268 : ¬ e268 x := fun p268 => c2475 h p43 p139 p268
  c3043 h n275 n264 n85 n87 n127 n125 n93 n133 n276 n95 n135 n263 n109 n267 n151 n111 n268

theorem c3193 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → (¬ e31 x) → (¬ e40 x) → (¬ e43 x) → (¬ e228 x) → (¬ e64 x) → e139 x → False :=
  fun p42 n31 n40 n43 n228 n64 p139 =>
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n223 : ¬ e223 x := fun p223 => c1491 h p139 p223
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n28 : ¬ e28 x := fun p28 => c120 h p28 p42
  let n224 : ¬ e224 x := fun p224 => c2465 h p42 p139 p224
  c3038 h n224 n223 n235 n228 n227 n31 n127 n133 n28 n43 n125 n135 n64 n40 n151 n236

theorem c3194 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → (¬ e31 x) → (¬ e40 x) → (¬ e43 x) → (¬ e228 x) → (¬ e64 x) → e139 x → False :=
  fun p39 n31 n40 n43 n228 n64 p139 =>
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n223 : ¬ e223 x := fun p223 => c1491 h p139 p223
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n28 : ¬ e28 x := fun p28 => c118 h p28 p39
  let n224 : ¬ e224 x := fun p224 => c2445 h p39 p139 p224
  c3038 h n224 n223 n235 n228 n227 n31 n127 n133 n28 n43 n125 n135 n64 n40 n151 n236

theorem c3195 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e183 x) → (¬ e45 x) → (¬ e64 x) → (¬ e75 x) → e153 x → (¬ e76 x) → e139 x → False :=
  fun n40 n183 n45 n64 n75 p153 n76 p139 =>
  let n18 : ¬ e18 x := fun p18 => c2378 h p18 p139 p153
  let n17 : ¬ e17 x := fun p17 => c2369 h p17 p139 p153
  let n19 : ¬ e19 x := fun p19 => c2390 h p19 p139 p153
  let n199 : ¬ e199 x := fun p199 => c3189 h p199 p153 p139
  let p191 : e191 x := Classical.byContradiction fun n191 => c3188 h n199 n191 n183 n45 n64 n75 p153 n76 p139
  let p181 : e181 x := Classical.byContradiction fun n181 => c3182 h p191 n183 n199 n181 p153 p139
  let n20 : ¬ e20 x := fun p20 => c2400 h p20 p181 p191
  let p16 : e16 x := Classical.byContradiction fun n16 => c6 h n16 n17 n18 n19 n20
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n301 : ¬ e301 x := fun p301 => c1504 h p139 p301
  let n304 : ¬ e304 x := fun p304 => c2669 h p139 p191 p304
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n306 : ¬ e306 x := fun p306 => c2670 h p139 p191 p306
  let p302 : e302 x := Classical.byContradiction fun n302 => c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n178 : ¬ e178 x := fun p178 => c1485 h p139 p178
  let n186 : ¬ e186 x := fun p186 => c1936 h p181 p186
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n188 : ¬ e188 x := fun p188 => c1938 h p181 p188
  let p180 : e180 x := Classical.byContradiction fun n180 => c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200
  let n228 : ¬ e228 x := fun p228 => c2722 h p180 p228 p302
  let n93 : ¬ e93 x := fun p93 => c3190 h p93 n228 p16 n45 n75 p153 n76 p139
  let n43 : ¬ e43 x := fun p43 => c3192 h p43 n93 p139
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let p231 : e231 x := Classical.byContradiction fun n231 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n142 : ¬ e142 x := fun p142 => c1557 h p142 p231
  let n31 : ¬ e31 x := fun p31 => c2436 h p31 p153 p231
  let n42 : ¬ e42 x := fun p42 => c3193 h p42 n31 n40 n43 n228 n64 p139
  let n39 : ¬ e39 x := fun p39 => c3194 h p39 n31 n40 n43 n228 n64 p139
  let p136 : e136 x := Classical.byContradiction fun n136 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let p77 : e77 x := Classical.byContradiction fun n77 => c3191 h n43 n42 n39 n77 n40 n228 p16 n45 n75 p153 n76 p139
  c2607 h p77 p136 p231

theorem c3197 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → e40 x → e153 x → e139 x → False :=
  fun p95 p40 p153 p139 =>
  let n271 : ¬ e271 x := fun p271 => c2457 h p40 p153 p271
  let n262 : ¬ e262 x := fun p262 => c2453 h p40 p139 p262
  let n261 : ¬ e261 x := fun p261 => c240 h p40 p261
  let n81 : ¬ e81 x := fun p81 => c221 h p40 p81
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  let n273 : ¬ e273 x := fun p273 => c2625 h p95 p153 p273
  c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274

theorem c3198 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → (¬ e45 x) → (¬ e64 x) → (¬ e75 x) → e153 x → (¬ e76 x) → e139 x → False :=
  fun n183 n45 n64 n75 p153 n76 p139 =>
  let n199 : ¬ e199 x := fun p199 => c3189 h p199 p153 p139
  let n19 : ¬ e19 x := fun p19 => c2390 h p19 p139 p153
  let n18 : ¬ e18 x := fun p18 => c2378 h p18 p139 p153
  let n17 : ¬ e17 x := fun p17 => c2369 h p17 p139 p153
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n301 : ¬ e301 x := fun p301 => c1504 h p139 p301
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n267 : ¬ e267 x := fun p267 => c1498 h p139 p267
  let n263 : ¬ e263 x := fun p263 => c1497 h p139 p263
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n178 : ¬ e178 x := fun p178 => c1485 h p139 p178
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let p191 : e191 x := Classical.byContradiction fun n191 => c3188 h n199 n191 n183 n45 n64 n75 p153 n76 p139
  let n200 : ¬ e200 x := fun p200 => c2033 h p191 p200
  let n304 : ¬ e304 x := fun p304 => c2669 h p139 p191 p304
  let n306 : ¬ e306 x := fun p306 => c2670 h p139 p191 p306
  let p181 : e181 x := Classical.byContradiction fun n181 => c3182 h p191 n183 n199 n181 p153 p139
  let p302 : e302 x := Classical.byContradiction fun n302 => c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306
  let n185 : ¬ e185 x := fun p185 => c1935 h p181 p185
  let n186 : ¬ e186 x := fun p186 => c1936 h p181 p186
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n188 : ¬ e188 x := fun p188 => c1938 h p181 p188
  let n20 : ¬ e20 x := fun p20 => c2400 h p20 p181 p191
  let p180 : e180 x := Classical.byContradiction fun n180 => c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200
  let p16 : e16 x := Classical.byContradiction fun n16 => c6 h n16 n17 n18 n19 n20
  let n228 : ¬ e228 x := fun p228 => c2722 h p180 p228 p302
  let n93 : ¬ e93 x := fun p93 => c3190 h p93 n228 p16 n45 n75 p153 n76 p139
  let p40 : e40 x := Classical.byContradiction fun n40 => c3195 h n40 n183 n45 n64 n75 p153 n76 p139
  let n81 : ¬ e81 x := fun p81 => c221 h p40 p81
  let n85 : ¬ e85 x := fun p85 => c222 h p40 p85
  let n109 : ¬ e109 x := fun p109 => c225 h p40 p109
  let n261 : ¬ e261 x := fun p261 => c240 h p40 p261
  let n262 : ¬ e262 x := fun p262 => c2453 h p40 p139 p262
  let n264 : ¬ e264 x := fun p264 => c2454 h p40 p139 p264
  let n268 : ¬ e268 x := fun p268 => c2455 h p40 p139 p268
  let n271 : ¬ e271 x := fun p271 => c2457 h p40 p153 p271
  let n95 : ¬ e95 x := fun p95 => c3197 h p95 p40 p153 p139
  let p117 : e117 x := Classical.byContradiction fun n117 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let p87 : e87 x := Classical.byContradiction fun n87 => c3043 h n275 n264 n85 n87 n127 n125 n93 n133 n276 n95 n135 n263 n109 n267 n151 n111 n268
  let n273 : ¬ e273 x := fun p273 => c2452 h p40 p117 p273
  let n83 : ¬ e83 x := fun p83 => c762 h p83 p87
  c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274

theorem c3199 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e45 x) → (¬ e64 x) → (¬ e75 x) → e153 x → (¬ e76 x) → e139 x → False :=
  fun n45 n64 n75 p153 n76 p139 =>
  let n199 : ¬ e199 x := fun p199 => c3189 h p199 p153 p139
  let n259 : ¬ e259 x := fun p259 => c1711 h p153 p259
  let n257 : ¬ e257 x := fun p257 => c1710 h p153 p257
  let n255 : ¬ e255 x := fun p255 => c1709 h p153 p255
  let n198 : ¬ e198 x := fun p198 => c1702 h p153 p198
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n301 : ¬ e301 x := fun p301 => c1504 h p139 p301
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n179 : ¬ e179 x := fun p179 => c1486 h p139 p179
  let n178 : ¬ e178 x := fun p178 => c1485 h p139 p178
  let n177 : ¬ e177 x := fun p177 => c1484 h p139 p177
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let p183 : e183 x := Classical.byContradiction fun n183 => c3198 h n183 n45 n64 n75 p153 n76 p139
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n186 : ¬ e186 x := fun p186 => c1968 h p183 p186
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n188 : ¬ e188 x := fun p188 => c1970 h p183 p188
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n200 : ¬ e200 x := fun p200 => c1975 h p183 p200
  let n258 : ¬ e258 x := fun p258 => c1979 h p183 p258
  let n260 : ¬ e260 x := fun p260 => c1980 h p183 p260
  let n302 : ¬ e302 x := fun p302 => c2699 h p153 p183 p302
  let p180 : e180 x := Classical.byContradiction fun n180 => c34 h n45 n177 n178 n48 n179 n180 n57 n185 n186 n60 n187 n188 n75 n197 n198 n78 n199 n200
  let n256 : ¬ e256 x := fun p256 => c1934 h p180 p256
  let p191 : e191 x := Classical.byContradiction fun n191 => c3042 h n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73
  let n304 : ¬ e304 x := fun p304 => c2669 h p139 p191 p304
  let n306 : ¬ e306 x := fun p306 => c2670 h p139 p191 p306
  c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306

theorem c3200 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → (¬ e302 x) → e139 x → False :=
  fun p191 n302 p139 =>
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n301 : ¬ e301 x := fun p301 => c1504 h p139 p301
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let n304 : ¬ e304 x := fun p304 => c2669 h p139 p191 p304
  let n306 : ¬ e306 x := fun p306 => c2670 h p139 p191 p306
  c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306

theorem c3201 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → (¬ e109 x) → e153 x → e139 x → False :=
  fun p40 n109 p153 p139 =>
  let n279 : ¬ e279 x := fun p279 => c1714 h p153 p279
  let n274 : ¬ e274 x := fun p274 => c1713 h p153 p274
  let n272 : ¬ e272 x := fun p272 => c1712 h p153 p272
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n267 : ¬ e267 x := fun p267 => c1498 h p139 p267
  let n263 : ¬ e263 x := fun p263 => c1497 h p139 p263
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n81 : ¬ e81 x := fun p81 => c221 h p40 p81
  let n85 : ¬ e85 x := fun p85 => c222 h p40 p85
  let n93 : ¬ e93 x := fun p93 => c223 h p40 p93
  let n261 : ¬ e261 x := fun p261 => c240 h p40 p261
  let n262 : ¬ e262 x := fun p262 => c2453 h p40 p139 p262
  let n264 : ¬ e264 x := fun p264 => c2454 h p40 p139 p264
  let n268 : ¬ e268 x := fun p268 => c2455 h p40 p139 p268
  let n271 : ¬ e271 x := fun p271 => c2457 h p40 p153 p271
  let n95 : ¬ e95 x := fun p95 => c3197 h p95 p40 p153 p139
  let p117 : e117 x := Classical.byContradiction fun n117 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let p87 : e87 x := Classical.byContradiction fun n87 => c3043 h n275 n264 n85 n87 n127 n125 n93 n133 n276 n95 n135 n263 n109 n267 n151 n111 n268
  let n273 : ¬ e273 x := fun p273 => c2452 h p40 p117 p273
  let n83 : ¬ e83 x := fun p83 => c762 h p83 p87
  c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274

theorem c3202 {x : ℕ → ℤ} (h : OddEvenBad x) : e231 x → (¬ e42 x) → (¬ e64 x) → (¬ e75 x) → e153 x → (¬ e76 x) → e139 x → False :=
  fun p231 n42 n64 n75 p153 n76 p139 =>
  let p45 : e45 x := Classical.byContradiction fun n45 => c3199 h n45 n64 n75 p153 n76 p139
  let n65 : ¬ e65 x := fun p65 => c364 h p45 p65
  let n63 : ¬ e63 x := fun p63 => c362 h p45 p63
  let n39 : ¬ e39 x := fun p39 => c174 h p39 p45
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n80 : ¬ e80 x := fun p80 => c751 h p80 p153
  let n70 : ¬ e70 x := fun p70 => c625 h p70 p153
  let n69 : ¬ e69 x := fun p69 => c615 h p69 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n74 : ¬ e74 x := fun p74 => c680 h p74 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n68 : ¬ e68 x := fun p68 => c604 h p68 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n142 : ¬ e142 x := fun p142 => c1557 h p142 p231
  let p136 : e136 x := Classical.byContradiction fun n136 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let n71 : ¬ e71 x := fun p71 => c2537 h p71 p136 p231
  let n77 : ¬ e77 x := fun p77 => c2607 h p77 p136 p231
  c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79

theorem c3203 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e42 x) → (¬ e43 x) → (¬ e64 x) → (¬ e75 x) → e153 x → (¬ e76 x) → e139 x → False :=
  fun n42 n43 n64 n75 p153 n76 p139 =>
  let p45 : e45 x := Classical.byContradiction fun n45 => c3199 h n45 n64 n75 p153 n76 p139
  let n109 : ¬ e109 x := fun p109 => c367 h p45 p109
  let n40 : ¬ e40 x := fun p40 => c3201 h p40 n109 p153 p139
  let n63 : ¬ e63 x := fun p63 => c362 h p45 p63
  let n39 : ¬ e39 x := fun p39 => c174 h p39 p45
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n126 : ¬ e126 x := fun p126 => c1271 h p126 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n231 : ¬ e231 x := fun p231 => c3202 h p231 n42 n64 n75 p153 n76 p139
  let p228 : e228 x := Classical.byContradiction fun n228 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n128 : ¬ e128 x := fun p128 => c1304 h p128 p228
  let n136 : ¬ e136 x := fun p136 => c1440 h p136 p228
  let n27 : ¬ e27 x := fun p27 => c2415 h p27 p139 p228
  let n30 : ¬ e30 x := fun p30 => c2431 h p30 p139 p228
  c3028 h n128 n30 n152 n150 n127 n63 n39 n133 n125 n42 n135 n126 n27 n134 n66 n151 n136

theorem c3204 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e43 x) → (¬ e64 x) → (¬ e75 x) → e153 x → (¬ e76 x) → e139 x → False :=
  fun n43 n64 n75 p153 n76 p139 =>
  let p45 : e45 x := Classical.byContradiction fun n45 => c3199 h n45 n64 n75 p153 n76 p139
  let n109 : ¬ e109 x := fun p109 => c367 h p45 p109
  let n40 : ¬ e40 x := fun p40 => c3201 h p40 n109 p153 p139
  let p42 : e42 x := Classical.byContradiction fun n42 => c3203 h n42 n43 n64 n75 p153 n76 p139
  let n31 : ¬ e31 x := fun p31 => c145 h p31 p42
  let n228 : ¬ e228 x := fun p228 => c2466 h p42 p139 p228
  c3193 h p42 n31 n40 n43 n228 n64 p139

theorem c3205 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → e139 x → False :=
  fun p43 p139 =>
  let n93 : ¬ e93 x := fun p93 => c305 h p43 p93
  c3192 h p43 n93 p139

theorem c3206 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e153 x → e139 x → False :=
  fun p40 p153 p139 =>
  let n109 : ¬ e109 x := fun p109 => c225 h p40 p109
  c3201 h p40 n109 p153 p139

theorem c3207 {x : ℕ → ℤ} (h : OddEvenBad x) : e231 x → e153 x → (¬ e76 x) → e139 x → False :=
  fun p231 p153 n76 p139 =>
  let n40 : ¬ e40 x := fun p40 => c3206 h p40 p153 p139
  let n158 : ¬ e158 x := fun p158 => c1696 h p153 p158
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n144 : ¬ e144 x := fun p144 => c1585 h p144 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n80 : ¬ e80 x := fun p80 => c751 h p80 p153
  let n62 : ¬ e62 x := fun p62 => c541 h p62 p153
  let n61 : ¬ e61 x := fun p61 => c533 h p61 p153
  let n60 : ¬ e60 x := fun p60 => c523 h p60 p153
  let n58 : ¬ e58 x := fun p58 => c508 h p58 p153
  let n57 : ¬ e57 x := fun p57 => c497 h p57 p153
  let n56 : ¬ e56 x := fun p56 => c487 h p56 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n54 : ¬ e54 x := fun p54 => c453 h p54 p153
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n53 : ¬ e53 x := fun p53 => c439 h p53 p231
  let n142 : ¬ e142 x := fun p142 => c1557 h p142 p231
  let n75 : ¬ e75 x := fun p75 => c2553 h p75 p139 p231
  let p64 : e64 x := Classical.byContradiction fun n64 => c3204 h n43 n64 n75 p153 n76 p139
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n42 : ¬ e42 x := fun p42 => c272 h p42 p64
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let p136 : e136 x := Classical.byContradiction fun n136 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let n59 : ¬ e59 x := fun p59 => c2503 h p59 p136 p231
  let n77 : ¬ e77 x := fun p77 => c2607 h p77 p136 p231
  let p47 : e47 x := Classical.byContradiction fun n47 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  c247 h p41 p47

theorem c3208 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e76 x) → e139 x → False :=
  fun p153 n76 p139 =>
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n126 : ¬ e126 x := fun p126 => c1271 h p126 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n52 : ¬ e52 x := fun p52 => c426 h p52 p153
  let n55 : ¬ e55 x := fun p55 => c472 h p55 p153
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n157 : ¬ e157 x := fun p157 => c1695 h p153 p157
  let n232 : ¬ e232 x := fun p232 => c1705 h p153 p232
  let n239 : ¬ e239 x := fun p239 => c1707 h p153 p239
  let n40 : ¬ e40 x := fun p40 => c3206 h p40 p153 p139
  let n231 : ¬ e231 x := fun p231 => c3207 h p231 p153 n76 p139
  let p228 : e228 x := Classical.byContradiction fun n228 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n128 : ¬ e128 x := fun p128 => c1304 h p128 p228
  let n136 : ¬ e136 x := fun p136 => c1440 h p136 p228
  let n39 : ¬ e39 x := fun p39 => c2446 h p39 p139 p228
  let n42 : ¬ e42 x := fun p42 => c2466 h p42 p139 p228
  let n75 : ¬ e75 x := fun p75 => c2556 h p75 p153 p228
  let n27 : ¬ e27 x := fun p27 => c2415 h p27 p139 p228
  let n30 : ¬ e30 x := fun p30 => c2431 h p30 p139 p228
  let p63 : e63 x := Classical.byContradiction fun n63 => c3028 h n128 n30 n152 n150 n127 n63 n39 n133 n125 n42 n135 n126 n27 n134 n66 n151 n136
  let p64 : e64 x := Classical.byContradiction fun n64 => c3204 h n43 n64 n75 p153 n76 p139
  c544 h p63 p64

theorem c3210 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e157 x) → (¬ e109 x) → (¬ e153 x) → e139 x → False :=
  fun p70 n157 n109 n153 p139 =>
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n113 : ¬ e113 x := fun p113 => c622 h p70 p113
  let n117 : ¬ e117 x := fun p117 => c623 h p70 p117
  let n277 : ¬ e277 x := fun p277 => c631 h p70 p277
  let n279 : ¬ e279 x := fun p279 => c632 h p70 p279
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3211 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → (¬ e157 x) → e63 x → (¬ e153 x) → e139 x → False :=
  fun p237 n157 p63 n153 p139 =>
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n113 : ¬ e113 x := fun p113 => c1100 h p113 p237
  let n277 : ¬ e277 x := fun p277 => c2129 h p237 p277
  let n279 : ¬ e279 x := fun p279 => c2131 h p237 p279
  let n117 : ¬ e117 x := fun p117 => c2512 h p63 p117 p237
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3212 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → e63 x → (¬ e76 x) → e139 x → False :=
  fun n157 p63 n76 p139 =>
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n220 : ¬ e220 x := fun p220 => c1490 h p139 p220
  let n218 : ¬ e218 x := fun p218 => c1489 h p139 p218
  let n216 : ¬ e216 x := fun p216 => c1488 h p139 p216
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n70 : ¬ e70 x := fun p70 => c3210 h p70 n157 n109 n153 p139
  let n237 : ¬ e237 x := fun p237 => c3211 h p237 n157 p63 n153 p139
  let p239 : e239 x := Classical.byContradiction fun n239 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n113 : ¬ e113 x := fun p113 => c1101 h p113 p239
  let n117 : ¬ e117 x := fun p117 => c1141 h p117 p239
  let n217 : ¬ e217 x := fun p217 => c2100 h p217 p239
  let n219 : ¬ e219 x := fun p219 => c2101 h p219 p239
  c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220

theorem c3214 {x : ℕ → ℤ} (h : OddEvenBad x) : e53 x → e157 x → False :=
  fun p53 p157 =>
  let n1 : ¬ e1 x := fun p1 => c2256 h p1 p53 p157
  let n2 : ¬ e2 x := fun p2 => c2260 h p2 p53 p157
  let n3 : ¬ e3 x := fun p3 => c2261 h p3 p53 p157
  let n4 : ¬ e4 x := fun p4 => c2264 h p4 p53 p157
  let n5 : ¬ e5 x := fun p5 => c2266 h p5 p53 p157
  c1 h n1 n2 n3 n4 n5

theorem c3215 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → e228 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n77 p228 n40 n76 p139 =>
  let n30 : ¬ e30 x := fun p30 => c2431 h p30 p139 p228
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n27 : ¬ e27 x := fun p27 => c2415 h p27 p139 p228
  let n128 : ¬ e128 x := fun p128 => c1304 h p128 p228
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n42 : ¬ e42 x := fun p42 => c2466 h p42 p139 p228
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n39 : ¬ e39 x := fun p39 => c2446 h p39 p139 p228
  let n126 : ¬ e126 x := fun p126 => c1271 h p126 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n136 : ¬ e136 x := fun p136 => c1440 h p136 p228
  let p63 : e63 x := Classical.byContradiction fun n63 => c3028 h n128 n30 n152 n150 n127 n63 n39 n133 n125 n42 n135 n126 n27 n134 n66 n151 n136
  let p157 : e157 x := Classical.byContradiction fun n157 => c3212 h n157 p63 n76 p139
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n18 : ¬ e18 x := fun p18 => c2379 h p18 p139 p157
  let n17 : ¬ e17 x := fun p17 => c2370 h p17 p139 p157
  let n19 : ¬ e19 x := fun p19 => c2391 h p19 p139 p157
  let n20 : ¬ e20 x := fun p20 => c2398 h p20 p139 p157
  let p16 : e16 x := Classical.byContradiction fun n16 => c6 h n16 n17 n18 n19 n20
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n44 : ¬ e44 x := fun p44 => c2482 h p44 p139 p228
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n74 : ¬ e74 x := fun p74 => c680 h p74 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n29 : ¬ e29 x := fun p29 => c128 h p29 p41
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  let n31 : ¬ e31 x := fun p31 => c2434 h p31 p41 p63
  let n32 : ¬ e32 x := fun p32 => c2438 h p32 p41 p63
  let p46 : e46 x := Classical.byContradiction fun n46 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  let p28 : e28 x := Classical.byContradiction fun n28 => c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73
  c2355 h p16 p28 p46

theorem c3216 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e28 x) → (¬ e53 x) → (¬ e71 x) → (¬ e70 x) → (¬ e69 x) → (¬ e56 x) → (¬ e55 x) → (¬ e52 x) → e63 x → (¬ e30 x) → (¬ e27 x) → e139 x → False :=
  fun p41 n28 n53 n71 n70 n69 n56 n55 n52 p63 n30 n27 p139 =>
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n74 : ¬ e74 x := fun p74 => c680 h p74 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n29 : ¬ e29 x := fun p29 => c128 h p29 p41
  let n31 : ¬ e31 x := fun p31 => c2434 h p31 p41 p63
  let n32 : ¬ e32 x := fun p32 => c2438 h p32 p41 p63
  c3020 h n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73

theorem c3217 {x : ℕ → ℤ} (h : OddEvenBad x) : e96 x → (¬ e95 x) → (¬ e93 x) → e228 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p96 n95 n93 p228 n40 n76 p139 =>
  let n220 : ¬ e220 x := fun p220 => c1490 h p139 p220
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n30 : ¬ e30 x := fun p30 => c2431 h p30 p139 p228
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n27 : ¬ e27 x := fun p27 => c2415 h p27 p139 p228
  let n128 : ¬ e128 x := fun p128 => c1304 h p128 p228
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n42 : ¬ e42 x := fun p42 => c2466 h p42 p139 p228
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n39 : ¬ e39 x := fun p39 => c2446 h p39 p139 p228
  let n126 : ¬ e126 x := fun p126 => c1271 h p126 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n136 : ¬ e136 x := fun p136 => c1440 h p136 p228
  let p63 : e63 x := Classical.byContradiction fun n63 => c3028 h n128 n30 n152 n150 n127 n63 n39 n133 n125 n42 n135 n126 n27 n134 n66 n151 n136
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let p157 : e157 x := Classical.byContradiction fun n157 => c3212 h n157 p63 n76 p139
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n218 : ¬ e218 x := fun p218 => c1489 h p139 p218
  let n216 : ¬ e216 x := fun p216 => c1488 h p139 p216
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let p77 : e77 x := Classical.byContradiction fun n77 => c3215 h n77 p228 n40 n76 p139
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let p217 : e217 x := Classical.byContradiction fun n217 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let n211 : ¬ e211 x := fun p211 => c2094 h p211 p217
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n207 : ¬ e207 x := fun p207 => c896 h p96 p207
  let n208 : ¬ e208 x := fun p208 => c897 h p96 p208
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3218 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e93 x) → e228 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n95 n93 p228 n40 n76 p139 =>
  let n220 : ¬ e220 x := fun p220 => c1490 h p139 p220
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n30 : ¬ e30 x := fun p30 => c2431 h p30 p139 p228
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n27 : ¬ e27 x := fun p27 => c2415 h p27 p139 p228
  let n128 : ¬ e128 x := fun p128 => c1304 h p128 p228
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n42 : ¬ e42 x := fun p42 => c2466 h p42 p139 p228
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n39 : ¬ e39 x := fun p39 => c2446 h p39 p139 p228
  let n126 : ¬ e126 x := fun p126 => c1271 h p126 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n136 : ¬ e136 x := fun p136 => c1440 h p136 p228
  let p63 : e63 x := Classical.byContradiction fun n63 => c3028 h n128 n30 n152 n150 n127 n63 n39 n133 n125 n42 n135 n126 n27 n134 n66 n151 n136
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let p157 : e157 x := Classical.byContradiction fun n157 => c3212 h n157 p63 n76 p139
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n218 : ¬ e218 x := fun p218 => c1489 h p139 p218
  let n216 : ¬ e216 x := fun p216 => c1488 h p139 p216
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let p77 : e77 x := Classical.byContradiction fun n77 => c3215 h n77 p228 n40 n76 p139
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let p217 : e217 x := Classical.byContradiction fun n217 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let n211 : ¬ e211 x := fun p211 => c2094 h p211 p217
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n96 : ¬ e96 x := fun p96 => c3217 h p96 n95 n93 p228 n40 n76 p139
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n208 : ¬ e208 x := fun p208 => c833 h p94 p208
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3219 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e97 x) → (¬ e118 x) → (¬ e106 x) → (¬ e120 x) → (¬ e117 x) → (¬ e108 x) → (¬ e105 x) → (¬ e75 x) → (¬ e60 x) → (¬ e57 x) → (¬ e45 x) → e139 x → False :=
  fun p95 n97 n118 n106 n120 n117 n108 n105 n75 n60 n57 n45 p139 =>
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n98 : ¬ e98 x := fun p98 => c845 h p95 p98
  let n100 : ¬ e100 x := fun p100 => c847 h p95 p100
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3220 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e97 x) → e228 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n97 p228 n40 n76 p139 =>
  let p77 : e77 x := Classical.byContradiction fun n77 => c3215 h n77 p228 n40 n76 p139
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n30 : ¬ e30 x := fun p30 => c2431 h p30 p139 p228
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n27 : ¬ e27 x := fun p27 => c2415 h p27 p139 p228
  let n128 : ¬ e128 x := fun p128 => c1304 h p128 p228
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n42 : ¬ e42 x := fun p42 => c2466 h p42 p139 p228
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n39 : ¬ e39 x := fun p39 => c2446 h p39 p139 p228
  let n126 : ¬ e126 x := fun p126 => c1271 h p126 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n136 : ¬ e136 x := fun p136 => c1440 h p136 p228
  let p63 : e63 x := Classical.byContradiction fun n63 => c3028 h n128 n30 n152 n150 n127 n63 n39 n133 n125 n42 n135 n126 n27 n134 n66 n151 n136
  let p157 : e157 x := Classical.byContradiction fun n157 => c3212 h n157 p63 n76 p139
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n108 : ¬ e108 x := fun p108 => c1041 h p108 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n95 : ¬ e95 x := fun p95 => c3219 h p95 n97 n118 n106 n120 n117 n108 n105 n75 n60 n57 n45 p139
  let p93 : e93 x := Classical.byContradiction fun n93 => c3218 h n95 n93 p228 n40 n76 p139
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n100 : ¬ e100 x := fun p100 => c791 h p93 p100
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3221 {x : ℕ → ℤ} (h : OddEvenBad x) : e228 x → (¬ e40 x) → e139 x → (¬ e76 x) → False :=
  fun p228 n40 p139 n76 =>
  let p97 : e97 x := Classical.byContradiction fun n97 => c3220 h n97 p228 n40 n76 p139
  let n93 : ¬ e93 x := fun p93 => c788 h p93 p97
  let n95 : ¬ e95 x := fun p95 => c844 h p95 p97
  c3218 h n95 n93 p228 n40 n76 p139

theorem c3222 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → (¬ e211 x) → (¬ e219 x) → e157 x → (¬ e117 x) → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p94 n211 n219 p157 n117 n95 n93 n40 n76 p139 =>
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n220 : ¬ e220 x := fun p220 => c1490 h p139 p220
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n208 : ¬ e208 x := fun p208 => c833 h p94 p208
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3223 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e219 x) → e63 x → e157 x → (¬ e120 x) → (¬ e118 x) → (¬ e117 x) → (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n219 p63 p157 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139 =>
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n42 : ¬ e42 x := fun p42 => c277 h p42 p97
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n220 : ¬ e220 x := fun p220 => c1490 h p139 p220
  let n218 : ¬ e218 x := fun p218 => c1489 h p139 p218
  let n216 : ¬ e216 x := fun p216 => c1488 h p139 p216
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let p217 : e217 x := Classical.byContradiction fun n217 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let n211 : ¬ e211 x := fun p211 => c2094 h p211 p217
  let n94 : ¬ e94 x := fun p94 => c3222 h p94 n211 n219 p157 n117 n95 n93 n40 n76 p139
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n207 : ¬ e207 x := fun p207 => c896 h p96 p207
  let n208 : ¬ e208 x := fun p208 => c897 h p96 p208
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3224 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e77 x) → (¬ e59 x) → e157 x → (¬ e57 x) → (¬ e60 x) → (¬ e75 x) → e97 x → (¬ e76 x) → e139 x → False :=
  fun p41 n77 n59 p157 n57 n60 n75 p97 n76 p139 =>
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n46 : ¬ e46 x := fun p46 => c373 h p46 p97
  let n45 : ¬ e45 x := fun p45 => c366 h p45 p97
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80

theorem c3225 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e157 x → (¬ e57 x) → (¬ e60 x) → (¬ e120 x) → (¬ e118 x) → (¬ e117 x) → (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p63 p157 n57 n60 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139 =>
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n42 : ¬ e42 x := fun p42 => c277 h p42 p97
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n223 : ¬ e223 x := fun p223 => c1491 h p139 p223
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n64 : ¬ e64 x := fun p64 => c544 h p63 p64
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let p219 : e219 x := Classical.byContradiction fun n219 => c3223 h n219 p63 p157 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139
  let n77 : ¬ e77 x := fun p77 => c706 h p77 p219
  let n41 : ¬ e41 x := fun p41 => c3224 h p41 n77 n59 p157 n57 n60 n75 p97 n76 p139
  let p44 : e44 x := Classical.byContradiction fun n44 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n28 : ¬ e28 x := fun p28 => c121 h p28 p44
  let n31 : ¬ e31 x := fun p31 => c146 h p31 p44
  let n224 : ¬ e224 x := fun p224 => c2481 h p44 p139 p224
  c3038 h n224 n223 n235 n228 n227 n31 n127 n133 n28 n43 n125 n135 n64 n40 n151 n236

theorem c3226 {x : ℕ → ℤ} (h : OddEvenBad x) : e110 x → (¬ e77 x) → e157 x → (¬ e120 x) → (¬ e118 x) → (¬ e117 x) → (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p110 n77 p157 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139 =>
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n42 : ¬ e42 x := fun p42 => c277 h p42 p97
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n41 : ¬ e41 x := fun p41 => c259 h p41 p110
  let n94 : ¬ e94 x := fun p94 => c825 h p94 p110
  let n102 : ¬ e102 x := fun p102 => c950 h p102 p110
  let p44 : e44 x := Classical.byContradiction fun n44 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  c338 h p44 p96

theorem c3227 {x : ℕ → ℤ} (h : OddEvenBad x) : e114 x → e157 x → (¬ e117 x) → (¬ e109 x) → (¬ e76 x) → e139 x → False :=
  fun p114 p157 n117 n109 n76 p139 =>
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n220 : ¬ e220 x := fun p220 => c1490 h p139 p220
  let n218 : ¬ e218 x := fun p218 => c1489 h p139 p218
  let n216 : ¬ e216 x := fun p216 => c1488 h p139 p216
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n215 : ¬ e215 x := fun p215 => c1106 h p114 p215
  let n217 : ¬ e217 x := fun p217 => c1107 h p114 p217
  let n219 : ¬ e219 x := fun p219 => c1108 h p114 p219
  let n64 : ¬ e64 x := fun p64 => c2524 h p64 p114 p157
  c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220

theorem c3228 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e57 x) → (¬ e60 x) → (¬ e120 x) → (¬ e118 x) → (¬ e117 x) → (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p157 n57 n60 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139 =>
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n42 : ¬ e42 x := fun p42 => c277 h p42 p97
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n220 : ¬ e220 x := fun p220 => c1490 h p139 p220
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n112 : ¬ e112 x := fun p112 => c1080 h p112 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n63 : ¬ e63 x := fun p63 => c3225 h p63 p157 n57 n60 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139
  let n114 : ¬ e114 x := fun p114 => c3227 h p114 p157 n117 n109 n76 p139
  let p110 : e110 x := Classical.byContradiction fun n110 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let n94 : ¬ e94 x := fun p94 => c825 h p94 p110
  let n102 : ¬ e102 x := fun p102 => c950 h p102 p110
  let p77 : e77 x := Classical.byContradiction fun n77 => c3226 h p110 n77 p157 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n207 : ¬ e207 x := fun p207 => c896 h p96 p207
  let n208 : ¬ e208 x := fun p208 => c897 h p96 p208
  let n211 : ¬ e211 x := fun p211 => c2605 h p77 p96 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3230 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → (¬ e113 x) → (¬ e157 x) → (¬ e117 x) → (¬ e109 x) → (¬ e153 x) → e139 x → False :=
  fun p237 n113 n157 n117 n109 n153 p139 =>
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n277 : ¬ e277 x := fun p277 => c2129 h p237 p277
  let n279 : ¬ e279 x := fun p279 => c2131 h p237 p279
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3231 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e69 x) → (¬ e63 x) → (¬ e157 x) → (¬ e75 x) → (¬ e153 x) → e139 x → False :=
  fun p239 n69 n63 n157 n75 n153 p139 =>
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
  let n154 : ¬ e154 x := fun p154 => c1722 h p154 p239
  let n158 : ¬ e158 x := fun p158 => c1760 h p158 p239
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c3232 {x : ℕ → ℤ} (h : OddEvenBad x) : e154 x → (¬ e113 x) → (¬ e157 x) → (¬ e117 x) → (¬ e109 x) → (¬ e153 x) → e139 x → False :=
  fun p154 n113 n157 n117 n109 n153 p139 =>
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n277 : ¬ e277 x := fun p277 => c1723 h p154 p277
  let n279 : ¬ e279 x := fun p279 => c1724 h p154 p279
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3233 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e69 x) → (¬ e154 x) → (¬ e237 x) → (¬ e157 x) → (¬ e57 x) → (¬ e60 x) → (¬ e75 x) → e97 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n69 n154 n237 n157 n57 n60 n75 p97 n40 n76 p139 =>
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n70 : ¬ e70 x := fun p70 => c3210 h p70 n157 n109 n153 p139
  let n46 : ¬ e46 x := fun p46 => c373 h p46 p97
  let n45 : ¬ e45 x := fun p45 => c366 h p45 p97
  let n42 : ¬ e42 x := fun p42 => c277 h p42 p97
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n239 : ¬ e239 x := fun p239 => c3231 h p239 n69 n63 n157 n75 n153 p139
  let p64 : e64 x := Classical.byContradiction fun n64 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n44 : ¬ e44 x := fun p44 => c330 h p44 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n61 : ¬ e61 x := fun p61 => c526 h p61 p64
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let p158 : e158 x := Classical.byContradiction fun n158 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n53 : ¬ e53 x := fun p53 => c437 h p53 p158
  let n59 : ¬ e59 x := fun p59 => c515 h p59 p158
  let n77 : ¬ e77 x := fun p77 => c705 h p77 p158
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p47 : e47 x := Classical.byContradiction fun n47 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  c247 h p41 p47

theorem c3234 {x : ℕ → ℤ} (h : OddEvenBad x) : e69 x → (¬ e70 x) → (¬ e76 x) → e139 x → False :=
  fun p69 n70 n76 p139 =>
  let n64 : ¬ e64 x := fun p64 => c552 h p64 p69
  c3175 h p69 n64 n76 n70 p139

theorem c3235 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e154 x) → (¬ e157 x) → (¬ e57 x) → (¬ e60 x) → (¬ e117 x) → (¬ e75 x) → e97 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n154 n157 n57 n60 n117 n75 p97 n40 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n70 : ¬ e70 x := fun p70 => c3210 h p70 n157 n109 n153 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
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
  let p158 : e158 x := Classical.byContradiction fun n158 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let p237 : e237 x := Classical.byContradiction fun n237 => c3233 h n69 n154 n237 n157 n57 n60 n75 p97 n40 n76 p139
  let n113 : ¬ e113 x := fun p113 => c1093 h p113 p158
  c3230 h p237 n113 n157 n117 n109 n153 p139

theorem c3236 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e57 x) → (¬ e60 x) → (¬ e120 x) → (¬ e118 x) → (¬ e117 x) → (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n57 n60 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139 =>
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n157 : ¬ e157 x := fun p157 => c3228 h p157 n57 n60 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139
  let p154 : e154 x := Classical.byContradiction fun n154 => c3235 h n154 n157 n57 n60 n117 n75 p97 n40 n76 p139
  let n113 : ¬ e113 x := fun p113 => c1091 h p113 p154
  c3232 h p154 n113 n157 n117 n109 n153 p139

theorem c3237 {x : ℕ → ℤ} (h : OddEvenBad x) : e57 x → (¬ e117 x) → (¬ e109 x) → (¬ e76 x) → e139 x → False :=
  fun p57 n117 n109 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n64 : ¬ e64 x := fun p64 => c493 h p57 p64
  let n157 : ¬ e157 x := fun p157 => c498 h p57 p157
  let n239 : ¬ e239 x := fun p239 => c500 h p57 p239
  let n70 : ¬ e70 x := fun p70 => c3210 h p70 n157 n109 n153 p139
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n113 : ¬ e113 x := fun p113 => c1100 h p113 p237
  c3230 h p237 n113 n157 n117 n109 n153 p139

theorem c3238 {x : ℕ → ℤ} (h : OddEvenBad x) : e60 x → (¬ e117 x) → (¬ e75 x) → (¬ e109 x) → (¬ e76 x) → e139 x → False :=
  fun p60 n117 n75 n109 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n64 : ¬ e64 x := fun p64 => c518 h p60 p64
  let n157 : ¬ e157 x := fun p157 => c524 h p60 p157
  let n70 : ¬ e70 x := fun p70 => c3210 h p70 n157 n109 n153 p139
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let n239 : ¬ e239 x := fun p239 => c3231 h p239 n69 n63 n157 n75 n153 p139
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n113 : ¬ e113 x := fun p113 => c1100 h p113 p237
  c3230 h p237 n113 n157 n117 n109 n153 p139

theorem c3239 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e117 x) → (¬ e75 x) → e97 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n157 n117 n75 p97 n40 n76 p139 =>
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n60 : ¬ e60 x := fun p60 => c3238 h p60 n117 n75 n109 n76 p139
  let n57 : ¬ e57 x := fun p57 => c3237 h p57 n117 n109 n76 p139
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let p154 : e154 x := Classical.byContradiction fun n154 => c3235 h n154 n157 n57 n60 n117 n75 p97 n40 n76 p139
  let n113 : ¬ e113 x := fun p113 => c1091 h p113 p154
  c3232 h p154 n113 n157 n117 n109 n153 p139

theorem c3240 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → (¬ e228 x) → (¬ e40 x) → e139 x → False :=
  fun p44 n228 n40 p139 =>
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n223 : ¬ e223 x := fun p223 => c1491 h p139 p223
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n28 : ¬ e28 x := fun p28 => c121 h p28 p44
  let n31 : ¬ e31 x := fun p31 => c146 h p31 p44
  let n64 : ¬ e64 x := fun p64 => c330 h p44 p64
  let n224 : ¬ e224 x := fun p224 => c2481 h p44 p139 p224
  c3038 h n224 n223 n235 n228 n227 n31 n127 n133 n28 n43 n125 n135 n64 n40 n151 n236

theorem c3241 {x : ℕ → ℤ} (h : OddEvenBad x) : e80 x → (¬ e75 x) → e97 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p80 n75 p97 n40 n76 p139 =>
  let n117 : ¬ e117 x := fun p117 => c746 h p80 p117
  let n157 : ¬ e157 x := fun p157 => c752 h p80 p157
  c3239 h n157 n117 n75 p97 n40 n76 p139

theorem c3242 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e65 x) → (¬ e77 x) → (¬ e64 x) → (¬ e80 x) → (¬ e75 x) → (¬ e109 x) → (¬ e76 x) → e139 x → False :=
  fun n157 n65 n77 n64 n80 n75 n109 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n74 : ¬ e74 x := fun p74 => c680 h p74 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n68 : ¬ e68 x := fun p68 => c604 h p68 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n70 : ¬ e70 x := fun p70 => c3210 h p70 n157 n109 n153 p139
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let p71 : e71 x := Classical.byContradiction fun n71 => c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79
  let n239 : ¬ e239 x := fun p239 => c3231 h p239 n69 n63 n157 n75 n153 p139
  let n237 : ¬ e237 x := fun p237 => c641 h p71 p237
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3243 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → (¬ e77 x) → (¬ e64 x) → (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p41 n77 n64 n75 p97 n95 n93 n40 n76 p139 =>
  let n80 : ¬ e80 x := fun p80 => c3241 h p80 n75 p97 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let p157 : e157 x := Classical.byContradiction fun n157 => c3242 h n157 n65 n77 n64 n80 n75 n109 n76 p139
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let p59 : e59 x := Classical.byContradiction fun n59 => c3224 h p41 n77 n59 p157 n57 n60 n75 p97 n76 p139
  let p118 : e118 x := Classical.byContradiction fun n118 => c3236 h n57 n60 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139
  c513 h p59 p118

theorem c3244 {x : ℕ → ℤ} (h : OddEvenBad x) : e56 x → (¬ e75 x) → e97 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p56 n75 p97 n40 n76 p139 =>
  let n117 : ¬ e117 x := fun p117 => c483 h p56 p117
  let n157 : ¬ e157 x := fun p157 => c488 h p56 p157
  c3239 h n157 n117 n75 p97 n40 n76 p139

theorem c3245 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e64 x) → (¬ e75 x) → e97 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n157 n64 n75 p97 n40 n76 p139 =>
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n70 : ¬ e70 x := fun p70 => c3210 h p70 n157 n109 n153 p139
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
  let p117 : e117 x := Classical.byContradiction fun n117 => c3239 h n157 n117 n75 p97 n40 n76 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let n239 : ¬ e239 x := fun p239 => c3231 h p239 n69 n63 n157 n75 n153 p139
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  c1721 h p154 p237

theorem c3246 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → (¬ e64 x) → (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n77 n64 n75 p97 n95 n93 n40 n76 p139 =>
  let p157 : e157 x := Classical.byContradiction fun n157 => c3245 h n157 n64 n75 p97 n40 n76 p139
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n56 : ¬ e56 x := fun p56 => c3244 h p56 n75 p97 n40 n76 p139
  let n80 : ¬ e80 x := fun p80 => c3241 h p80 n75 p97 n40 n76 p139
  let n42 : ¬ e42 x := fun p42 => c277 h p42 p97
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n41 : ¬ e41 x := fun p41 => c3243 h p41 n77 n64 n75 p97 n95 n93 n40 n76 p139
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c3247 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n64 n75 p97 n95 n93 n40 n76 p139 =>
  let p157 : e157 x := Classical.byContradiction fun n157 => c3245 h n157 n64 n75 p97 n40 n76 p139
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let p77 : e77 x := Classical.byContradiction fun n77 => c3246 h n77 n64 n75 p97 n95 n93 n40 n76 p139
  let p118 : e118 x := Classical.byContradiction fun n118 => c3236 h n57 n60 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139
  c704 h p77 p118

theorem c3248 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e118 x) → (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p157 n118 n75 p97 n95 n93 n40 n76 p139 =>
  let p64 : e64 x := Classical.byContradiction fun n64 => c3247 h n64 n75 p97 n95 n93 n40 n76 p139
  let n60 : ¬ e60 x := fun p60 => c518 h p60 p64
  let n57 : ¬ e57 x := fun p57 => c493 h p57 p64
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  c3236 h n57 n60 n120 n118 n117 n75 p97 n95 n93 n40 n76 p139

theorem c3249 {x : ℕ → ℤ} (h : OddEvenBad x) : e77 x → (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p77 n75 p97 n95 n93 n40 n76 p139 =>
  let p64 : e64 x := Classical.byContradiction fun n64 => c3247 h n64 n75 p97 n95 n93 n40 n76 p139
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n63 : ¬ e63 x := fun p63 => c544 h p63 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n42 : ¬ e42 x := fun p42 => c277 h p42 p97
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n158 : ¬ e158 x := fun p158 => c705 h p77 p158
  let n239 : ¬ e239 x := fun p239 => c707 h p77 p239
  let n157 : ¬ e157 x := fun p157 => c3248 h p157 n118 n75 p97 n95 n93 n40 n76 p139
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n141 : ¬ e141 x := fun p141 => c1515 h p141 p154
  let n142 : ¬ e142 x := fun p142 => c1555 h p142 p154
  let n143 : ¬ e143 x := fun p143 => c1565 h p143 p154
  let n144 : ¬ e144 x := fun p144 => c1586 h p144 p154
  let n232 : ¬ e232 x := fun p232 => c1720 h p154 p232
  let p231 : e231 x := Classical.byContradiction fun n231 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let p136 : e136 x := Classical.byContradiction fun n136 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  c2607 h p77 p136 p231

theorem c3250 {x : ℕ → ℤ} (h : OddEvenBad x) : e117 x → (¬ e77 x) → e64 x → (¬ e75 x) → e97 x → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p117 n77 p64 n75 p97 n40 n76 p139 =>
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n61 : ¬ e61 x := fun p61 => c526 h p61 p64
  let n60 : ¬ e60 x := fun p60 => c518 h p60 p64
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n57 : ¬ e57 x := fun p57 => c493 h p57 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let n56 : ¬ e56 x := fun p56 => c3244 h p56 n75 p97 n40 n76 p139
  let n80 : ¬ e80 x := fun p80 => c3241 h p80 n75 p97 n40 n76 p139
  let n46 : ¬ e46 x := fun p46 => c373 h p46 p97
  let n45 : ¬ e45 x := fun p45 => c366 h p45 p97
  let n42 : ¬ e42 x := fun p42 => c277 h p42 p97
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n53 : ¬ e53 x := fun p53 => c2498 h p53 p64 p117
  let n59 : ¬ e59 x := fun p59 => c2501 h p59 p64 p117
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p47 : e47 x := Classical.byContradiction fun n47 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  c247 h p41 p47

theorem c3251 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n75 p97 n95 n93 n40 n76 p139 =>
  let n42 : ¬ e42 x := fun p42 => c277 h p42 p97
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n80 : ¬ e80 x := fun p80 => c3241 h p80 n75 p97 n40 n76 p139
  let n56 : ¬ e56 x := fun p56 => c3244 h p56 n75 p97 n40 n76 p139
  let p64 : e64 x := Classical.byContradiction fun n64 => c3247 h n64 n75 p97 n95 n93 n40 n76 p139
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n57 : ¬ e57 x := fun p57 => c493 h p57 p64
  let n60 : ¬ e60 x := fun p60 => c518 h p60 p64
  let n77 : ¬ e77 x := fun p77 => c3249 h p77 n75 p97 n95 n93 n40 n76 p139
  let n117 : ¬ e117 x := fun p117 => c3250 h p117 n77 p64 n75 p97 n40 n76 p139
  let p157 : e157 x := Classical.byContradiction fun n157 => c3239 h n157 n117 n75 p97 n40 n76 p139
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n59 : ¬ e59 x := fun p59 => c2502 h p59 p64 p157
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  c3224 h p41 n77 n59 p157 n57 n60 n75 p97 n76 p139

theorem c3252 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → (¬ e199 x) → (¬ e308 x) → (¬ e311 x) → (¬ e183 x) → (¬ e143 x) → (¬ e141 x) → e113 x → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → e139 x → False :=
  fun p304 n199 n308 n311 n183 n143 n141 p113 n319 n197 n157 p139 =>
  let n307 : ¬ e307 x := fun p307 => c1507 h p139 p307
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n312 : ¬ e312 x := fun p312 => c2228 h p304 p312
  let n181 : ¬ e181 x := fun p181 => c2645 h p113 p181 p304
  c3047 h n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319

theorem c3253 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e308 x) → (¬ e302 x) → (¬ e315 x) → e139 x → False :=
  fun n304 n308 n302 n315 p139 =>
  let n191 : ¬ e191 x := fun p191 => c3200 h p191 n302 p139
  let n307 : ¬ e307 x := fun p307 => c1507 h p139 p307
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n301 : ¬ e301 x := fun p301 => c1504 h p139 p301
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let p316 : e316 x := Classical.byContradiction fun n316 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let p306 : e306 x := Classical.byContradiction fun n306 => c74 h n121 n161 n301 n123 n163 n302 n125 n165 n303 n127 n167 n304 n129 n169 n305 n131 n171 n306
  c2235 h p306 p316

theorem c3254 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e302 x) → (¬ e311 x) → (¬ e185 x) → (¬ e183 x) → (¬ e145 x) → (¬ e143 x) → (¬ e141 x) → e113 x → (¬ e315 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e93 x) → e139 x → False :=
  fun n302 n311 n185 n183 n145 n143 n141 p113 n315 n319 n197 n157 n93 p139 =>
  let n301 : ¬ e301 x := fun p301 => c1504 h p139 p301
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let n191 : ¬ e191 x := fun p191 => c3200 h p191 n302 p139
  let n308 : ¬ e308 x := fun p308 => c3185 h n93 p308 n191 p139
  let p304 : e304 x := Classical.byContradiction fun n304 => c3253 h n304 n308 n302 n315 p139
  let n312 : ¬ e312 x := fun p312 => c2228 h p304 p312
  let n314 : ¬ e314 x := fun p314 => c2229 h p304 p314
  let n181 : ¬ e181 x := fun p181 => c2645 h p113 p181 p304
  let p199 : e199 x := Classical.byContradiction fun n199 => c3252 h p304 n199 n308 n311 n183 n143 n141 p113 n319 n197 n157 p139
  let n187 : ¬ e187 x := fun p187 => c2015 h p187 p199
  let n313 : ¬ e313 x := fun p313 => c2085 h p199 p313
  c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314

theorem c3255 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e311 x) → (¬ e185 x) → (¬ e183 x) → (¬ e145 x) → (¬ e143 x) → (¬ e141 x) → e113 x → (¬ e317 x) → (¬ e315 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e93 x) → (¬ e153 x) → e139 x → False :=
  fun n311 n185 n183 n145 n143 n141 p113 n317 n315 n319 n197 n157 n93 n153 p139 =>
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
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
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let p302 : e302 x := Classical.byContradiction fun n302 => c3254 h n302 n311 n185 n183 n145 n143 n141 p113 n315 n319 n197 n157 n93 p139
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n308 : ¬ e308 x := fun p308 => c2214 h p302 p308
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let p191 : e191 x := Classical.byContradiction fun n191 => c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125
  let n195 : ¬ e195 x := fun p195 => c2030 h p191 p195
  let p181 : e181 x := Classical.byContradiction fun n181 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n313 : ¬ e313 x := fun p313 => c1953 h p181 p313
  c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318

theorem c3256 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → (¬ e191 x) → (¬ e308 x) → (¬ e315 x) → e139 x → False :=
  fun p302 n191 n308 n315 p139 =>
  let n307 : ¬ e307 x := fun p307 => c1507 h p139 p307
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n175 : ¬ e175 x := fun p175 => c1483 h p139 p175
  let n173 : ¬ e173 x := fun p173 => c1482 h p139 p173
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n316 : ¬ e316 x := fun p316 => c2218 h p302 p316
  c3046 h n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125

theorem c3257 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e141 x) → e113 x → (¬ e317 x) → (¬ e315 x) → (¬ e55 x) → (¬ e52 x) → e75 x → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n143 n141 p113 n317 n315 n55 n52 p75 n93 n40 n76 p139 =>
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n231 : ¬ e231 x := fun p231 => c2553 h p75 p139 p231
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let p232 : e232 x := Classical.byContradiction fun n232 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n145 : ¬ e145 x := fun p145 => c1603 h p145 p232
  let n183 : ¬ e183 x := fun p183 => c1976 h p183 p232
  let n185 : ¬ e185 x := fun p185 => c2006 h p185 p232
  let p311 : e311 x := Classical.byContradiction fun n311 => c3255 h n311 n185 n183 n145 n143 n141 p113 n317 n315 n319 n197 n157 n93 n153 p139
  let n187 : ¬ e187 x := fun p187 => c2017 h p187 p311
  let n195 : ¬ e195 x := fun p195 => c2071 h p195 p311
  let n313 : ¬ e313 x := fun p313 => c2251 h p311 p313
  let n308 : ¬ e308 x := fun p308 => c2651 h p113 p308 p311
  let n191 : ¬ e191 x := fun p191 => c2560 h p75 p191 p311
  let n302 : ¬ e302 x := fun p302 => c3256 h p302 n191 n308 n315 p139
  let p304 : e304 x := Classical.byContradiction fun n304 => c3253 h n304 n308 n302 n315 p139
  let n306 : ¬ e306 x := fun p306 => c2225 h p304 p306
  let n314 : ¬ e314 x := fun p314 => c2229 h p304 p314
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318

theorem c3258 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e302 x) → e143 x → (¬ e193 x) → (¬ e317 x) → (¬ e315 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e93 x) → (¬ e153 x) → e139 x → False :=
  fun n302 p143 n193 n317 n315 n319 n197 n157 n93 n153 p139 =>
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n191 : ¬ e191 x := fun p191 => c3200 h p191 n302 p139
  let n308 : ¬ e308 x := fun p308 => c3185 h n93 p308 n191 p139
  let p304 : e304 x := Classical.byContradiction fun n304 => c3253 h n304 n308 n302 n315 p139
  let n306 : ¬ e306 x := fun p306 => c2225 h p304 p306
  let n314 : ¬ e314 x := fun p314 => c2229 h p304 p314
  let n316 : ¬ e316 x := fun p316 => c2230 h p304 p316
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  let n195 : ¬ e195 x := fun p195 => c2681 h p143 p195 p304
  let p187 : e187 x := Classical.byContradiction fun n187 => c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318
  let p199 : e199 x := Classical.byContradiction fun n199 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  c2015 h p187 p199

theorem c3259 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e193 x) → (¬ e317 x) → (¬ e315 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e93 x) → (¬ e153 x) → e139 x → False :=
  fun p143 n193 n317 n315 n319 n197 n157 n93 n153 p139 =>
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let p302 : e302 x := Classical.byContradiction fun n302 => c3258 h n302 p143 n193 n317 n315 n319 n197 n157 n93 n153 p139
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n308 : ¬ e308 x := fun p308 => c2214 h p302 p308
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let p191 : e191 x := Classical.byContradiction fun n191 => c3256 h p302 n191 n308 n315 p139
  let n187 : ¬ e187 x := fun p187 => c2679 h p143 p187 p302
  let n195 : ¬ e195 x := fun p195 => c2030 h p191 p195
  c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318

theorem c3260 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → (¬ e148 x) → (¬ e146 x) → (¬ e145 x) → (¬ e154 x) → (¬ e132 x) → (¬ e69 x) → (¬ e60 x) → (¬ e57 x) → (¬ e153 x) → e139 x → False :=
  fun p27 n148 n146 n145 n154 n132 n69 n60 n57 n153 p139 =>
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n130 : ¬ e130 x := fun p130 => c1309 h p130 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n33 : ¬ e33 x := fun p33 => c110 h p27 p33
  let n36 : ¬ e36 x := fun p36 => c111 h p27 p36
  c25 h n33 n129 n130 n36 n131 n132 n57 n145 n146 n60 n147 n148 n69 n153 n154 n72 n155 n156

theorem c3261 {x : ℕ → ℤ} (h : OddEvenBad x) : e97 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p97 n95 n93 n40 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n130 : ¬ e130 x := fun p130 => c1309 h p130 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n126 : ¬ e126 x := fun p126 => c1271 h p126 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n39 : ¬ e39 x := fun p39 => c186 h p39 p97
  let n42 : ¬ e42 x := fun p42 => c277 h p42 p97
  let n109 : ¬ e109 x := fun p109 => c905 h p97 p109
  let p75 : e75 x := Classical.byContradiction fun n75 => c3251 h n75 p97 n95 n93 n40 n76 p139
  let n57 : ¬ e57 x := fun p57 => c494 h p57 p75
  let n60 : ¬ e60 x := fun p60 => c519 h p60 p75
  let n69 : ¬ e69 x := fun p69 => c609 h p69 p75
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n237 : ¬ e237 x := fun p237 => c2554 h p75 p139 p237
  let n70 : ¬ e70 x := fun p70 => c3210 h p70 n157 n109 n153 p139
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
  let p64 : e64 x := Classical.byContradiction fun n64 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n315 : ¬ e315 x := fun p315 => c564 h p64 p315
  let n128 : ¬ e128 x := fun p128 => c2526 h p64 p128 p139
  let n132 : ¬ e132 x := fun p132 => c2527 h p64 p132 p139
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  let p113 : e113 x := Classical.byContradiction fun n113 => c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111
  let n154 : ¬ e154 x := fun p154 => c1091 h p113 p154
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n143 : ¬ e143 x := fun p143 => c3259 h p143 n193 n317 n315 n319 n197 n157 n93 n153 p139
  let p141 : e141 x := Classical.byContradiction fun n141 => c3257 h n143 n141 p113 n317 n315 n55 n52 p75 n93 n40 n76 p139
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n146 : ¬ e146 x := fun p146 => c1510 h p141 p146
  let n148 : ¬ e148 x := fun p148 => c1512 h p141 p148
  let n136 : ¬ e136 x := fun p136 => c2552 h p75 p136 p141
  let n27 : ¬ e27 x := fun p27 => c3260 h p27 n148 n146 n145 n154 n132 n69 n60 n57 n153 p139
  let p30 : e30 x := Classical.byContradiction fun n30 => c3028 h n128 n30 n152 n150 n127 n63 n39 n133 n125 n42 n135 n126 n27 n134 n66 n151 n136
  let n33 : ¬ e33 x := fun p33 => c133 h p30 p33
  let n36 : ¬ e36 x := fun p36 => c134 h p30 p36
  c25 h n33 n129 n130 n36 n131 n132 n57 n145 n146 n60 n147 n148 n69 n153 n154 n72 n155 n156

theorem c3262 {x : ℕ → ℤ} (h : OddEvenBad x) : e113 x → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p113 n93 n40 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n130 : ¬ e130 x := fun p130 => c1309 h p130 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n126 : ¬ e126 x := fun p126 => c1271 h p126 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n52 : ¬ e52 x := fun p52 => c420 h p52 p113
  let n69 : ¬ e69 x := fun p69 => c612 h p69 p113
  let n70 : ¬ e70 x := fun p70 => c622 h p70 p113
  let n154 : ¬ e154 x := fun p154 => c1091 h p113 p154
  let n157 : ¬ e157 x := fun p157 => c1092 h p113 p157
  let n158 : ¬ e158 x := fun p158 => c1093 h p113 p158
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n237 : ¬ e237 x := fun p237 => c1100 h p113 p237
  let n239 : ¬ e239 x := fun p239 => c1101 h p113 p239
  let n317 : ¬ e317 x := fun p317 => c1103 h p113 p317
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
  let p75 : e75 x := Classical.byContradiction fun n75 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let p64 : e64 x := Classical.byContradiction fun n64 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n57 : ¬ e57 x := fun p57 => c494 h p57 p75
  let n60 : ¬ e60 x := fun p60 => c519 h p60 p75
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n42 : ¬ e42 x := fun p42 => c272 h p42 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n315 : ¬ e315 x := fun p315 => c564 h p64 p315
  let n128 : ¬ e128 x := fun p128 => c2526 h p64 p128 p139
  let n132 : ¬ e132 x := fun p132 => c2527 h p64 p132 p139
  let n143 : ¬ e143 x := fun p143 => c3259 h p143 n193 n317 n315 n319 n197 n157 n93 n153 p139
  let p141 : e141 x := Classical.byContradiction fun n141 => c3257 h n143 n141 p113 n317 n315 n55 n52 p75 n93 n40 n76 p139
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n146 : ¬ e146 x := fun p146 => c1510 h p141 p146
  let n148 : ¬ e148 x := fun p148 => c1512 h p141 p148
  let n136 : ¬ e136 x := fun p136 => c2552 h p75 p136 p141
  let n27 : ¬ e27 x := fun p27 => c3260 h p27 n148 n146 n145 n154 n132 n69 n60 n57 n153 p139
  let p30 : e30 x := Classical.byContradiction fun n30 => c3028 h n128 n30 n152 n150 n127 n63 n39 n133 n125 n42 n135 n126 n27 n134 n66 n151 n136
  let n33 : ¬ e33 x := fun p33 => c133 h p30 p33
  let n36 : ¬ e36 x := fun p36 => c134 h p30 p36
  c25 h n33 n129 n130 n36 n131 n132 n57 n145 n146 n60 n147 n148 n69 n153 n154 n72 n155 n156

theorem c3263 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → e64 x → (¬ e113 x) → (¬ e153 x) → e139 x → False :=
  fun p75 p64 n113 n153 p139 =>
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n280 : ¬ e280 x := fun p280 => c1502 h p139 p280
  let n278 : ¬ e278 x := fun p278 => c1501 h p139 p278
  let n276 : ¬ e276 x := fun p276 => c1500 h p139 p276
  let n275 : ¬ e275 x := fun p275 => c1499 h p139 p275
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n117 : ¬ e117 x := fun p117 => c685 h p75 p117
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n277 : ¬ e277 x := fun p277 => c2521 h p64 p75 p277
  c3045 h n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111

theorem c3264 {x : ℕ → ℤ} (h : OddEvenBad x) : e158 x → (¬ e75 x) → (¬ e80 x) → (¬ e62 x) → (¬ e61 x) → (¬ e60 x) → (¬ e58 x) → (¬ e57 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e50 x) → (¬ e46 x) → (¬ e45 x) → (¬ e42 x) → (¬ e39 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p158 n75 n80 n62 n61 n60 n58 n57 n56 n55 n54 n52 n50 n46 n45 n42 n39 n40 n76 p139 =>
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n53 : ¬ e53 x := fun p53 => c437 h p53 p158
  let n59 : ¬ e59 x := fun p59 => c515 h p59 p158
  let n77 : ¬ e77 x := fun p77 => c705 h p77 p158
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p47 : e47 x := Classical.byContradiction fun n47 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  c247 h p41 p47

theorem c3265 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → e64 x → (¬ e113 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n157 p64 n113 n40 n76 p139 =>
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n42 : ¬ e42 x := fun p42 => c272 h p42 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n57 : ¬ e57 x := fun p57 => c493 h p57 p64
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n60 : ¬ e60 x := fun p60 => c518 h p60 p64
  let n61 : ¬ e61 x := fun p61 => c526 h p61 p64
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n75 : ¬ e75 x := fun p75 => c3263 h p75 p64 n113 n153 p139
  let n158 : ¬ e158 x := fun p158 => c3264 h p158 n75 n80 n62 n61 n60 n58 n57 n56 n55 n54 n52 n50 n46 n45 n42 n39 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n63 : ¬ e63 x := fun p63 => c544 h p63 p64
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n239 : ¬ e239 x := fun p239 => c3231 h p239 n69 n63 n157 n75 n153 p139
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n59 : ¬ e59 x := fun p59 => c514 h p59 p154
  let n141 : ¬ e141 x := fun p141 => c1515 h p141 p154
  let n142 : ¬ e142 x := fun p142 => c1555 h p142 p154
  let n143 : ¬ e143 x := fun p143 => c1565 h p143 p154
  let n144 : ¬ e144 x := fun p144 => c1586 h p144 p154
  let n232 : ¬ e232 x := fun p232 => c1720 h p154 p232
  let p117 : e117 x := Classical.byContradiction fun n117 => c3232 h p154 n113 n157 n117 n109 n153 p139
  let p136 : e136 x := Classical.byContradiction fun n136 => c3030 h n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158
  let p231 : e231 x := Classical.byContradiction fun n231 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n53 : ¬ e53 x := fun p53 => c2498 h p53 p64 p117
  let n77 : ¬ e77 x := fun p77 => c2607 h p77 p136 p231
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let p47 : e47 x := Classical.byContradiction fun n47 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  c247 h p41 p47

theorem c3266 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → (¬ e113 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p64 n113 n40 n76 p139 =>
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n112 : ¬ e112 x := fun p112 => c1080 h p112 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n39 : ¬ e39 x := fun p39 => c179 h p39 p64
  let n42 : ¬ e42 x := fun p42 => c272 h p42 p64
  let n45 : ¬ e45 x := fun p45 => c363 h p45 p64
  let n46 : ¬ e46 x := fun p46 => c371 h p46 p64
  let n50 : ¬ e50 x := fun p50 => c397 h p50 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n54 : ¬ e54 x := fun p54 => c444 h p54 p64
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n56 : ¬ e56 x := fun p56 => c481 h p56 p64
  let n57 : ¬ e57 x := fun p57 => c493 h p57 p64
  let n58 : ¬ e58 x := fun p58 => c501 h p58 p64
  let n60 : ¬ e60 x := fun p60 => c518 h p60 p64
  let n61 : ¬ e61 x := fun p61 => c526 h p61 p64
  let n62 : ¬ e62 x := fun p62 => c539 h p62 p64
  let n63 : ¬ e63 x := fun p63 => c544 h p63 p64
  let n69 : ¬ e69 x := fun p69 => c552 h p64 p69
  let n80 : ¬ e80 x := fun p80 => c556 h p64 p80
  let n109 : ¬ e109 x := fun p109 => c557 h p64 p109
  let n110 : ¬ e110 x := fun p110 => c558 h p64 p110
  let n75 : ¬ e75 x := fun p75 => c3263 h p75 p64 n113 n153 p139
  let p157 : e157 x := Classical.byContradiction fun n157 => c3265 h n157 p64 n113 n40 n76 p139
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n114 : ¬ e114 x := fun p114 => c3227 h p114 p157 n117 n109 n76 p139
  let n59 : ¬ e59 x := fun p59 => c2502 h p59 p64 p157
  let p118 : e118 x := Classical.byContradiction fun n118 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  let p47 : e47 x := Classical.byContradiction fun n47 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  c247 h p41 p47

theorem c3267 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → (¬ e63 x) → (¬ e39 x) → (¬ e42 x) → e157 x → (¬ e75 x) → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n77 n63 n39 n42 p157 n75 n95 n93 n40 n76 p139 =>
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n113 : ¬ e113 x := fun p113 => c3262 h p113 n93 n40 n76 p139
  let n64 : ¬ e64 x := fun p64 => c3266 h p64 n113 n40 n76 p139
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n112 : ¬ e112 x := fun p112 => c1080 h p112 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n74 : ¬ e74 x := fun p74 => c680 h p74 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n68 : ¬ e68 x := fun p68 => c604 h p68 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let n94 : ¬ e94 x := fun p94 => c258 h p41 p94
  let n110 : ¬ e110 x := fun p110 => c259 h p41 p110
  let n102 : ¬ e102 x := fun p102 => c2460 h p41 p102 p157
  let n118 : ¬ e118 x := fun p118 => c3168 h p118 n63 n65 n64 n80 n76 n75 n69 n70 p139
  let p71 : e71 x := Classical.byContradiction fun n71 => c3023 h n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79
  let p96 : e96 x := Classical.byContradiction fun n96 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n114 : ¬ e114 x := fun p114 => c637 h p71 p114
  let n109 : ¬ e109 x := fun p109 => c881 h p96 p109
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c3269 {x : ℕ → ℤ} (h : OddEvenBad x) : e96 x → e77 x → e157 x → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p96 p77 p157 n95 n93 n40 n76 p139 =>
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n220 : ¬ e220 x := fun p220 => c1490 h p139 p220
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n207 : ¬ e207 x := fun p207 => c896 h p96 p207
  let n208 : ¬ e208 x := fun p208 => c897 h p96 p208
  let n211 : ¬ e211 x := fun p211 => c2605 h p77 p96 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c3270 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e118 x) → (¬ e63 x) → e157 x → (¬ e75 x) → (¬ e97 x) → (¬ e113 x) → e139 x → False :=
  fun p102 n118 n63 p157 n75 n97 n113 p139 =>
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n108 : ¬ e108 x := fun p108 => c1041 h p108 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n112 : ¬ e112 x := fun p112 => c1080 h p112 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n98 : ¬ e98 x := fun p98 => c909 h p98 p102
  let n106 : ¬ e106 x := fun p106 => c949 h p102 p106
  let n110 : ¬ e110 x := fun p110 => c950 h p102 p110
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  let p109 : e109 x := Classical.byContradiction fun n109 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let n45 : ¬ e45 x := fun p45 => c367 h p45 p109
  let n100 : ¬ e100 x := fun p100 => c918 h p100 p109
  c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120

theorem c3271 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e39 x) → (¬ e42 x) → e157 x → (¬ e75 x) → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n63 n39 n42 p157 n75 n95 n93 n40 n76 p139 =>
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n97 : ¬ e97 x := fun p97 => c3261 h p97 n95 n93 n40 n76 p139
  let n113 : ¬ e113 x := fun p113 => c3262 h p113 n93 n40 n76 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let p77 : e77 x := Classical.byContradiction fun n77 => c3267 h n77 n63 n39 n42 p157 n75 n95 n93 n40 n76 p139
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n96 : ¬ e96 x := fun p96 => c3269 h p96 p77 p157 n95 n93 n40 n76 p139
  let n102 : ¬ e102 x := fun p102 => c3270 h p102 n118 n63 p157 n75 n97 n113 p139
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n211 : ¬ e211 x := fun p211 => c2604 h p77 p94 p211
  c3222 h p94 n211 n219 p157 n117 n95 n93 n40 n76 p139

theorem c3272 {x : ℕ → ℤ} (h : OddEvenBad x) : e77 x → (¬ e39 x) → (¬ e42 x) → e157 x → (¬ e75 x) → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p77 n39 n42 p157 n75 n95 n93 n40 n76 p139 =>
  let p63 : e63 x := Classical.byContradiction fun n63 => c3271 h n63 n39 n42 p157 n75 n95 n93 n40 n76 p139
  let n102 : ¬ e102 x := fun p102 => c2510 h p63 p102 p157
  let n215 : ¬ e215 x := fun p215 => c548 h p63 p215
  let n109 : ¬ e109 x := fun p109 => c545 h p63 p109
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n103 : ¬ e103 x := fun p103 => c980 h p103 p157
  let n101 : ¬ e101 x := fun p101 => c932 h p101 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n113 : ¬ e113 x := fun p113 => c3262 h p113 n93 n40 n76 p139
  let n64 : ¬ e64 x := fun p64 => c3266 h p64 n113 n40 n76 p139
  let n220 : ¬ e220 x := fun p220 => c1490 h p139 p220
  let n218 : ¬ e218 x := fun p218 => c1489 h p139 p218
  let n216 : ¬ e216 x := fun p216 => c1488 h p139 p216
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n96 : ¬ e96 x := fun p96 => c3269 h p96 p77 p157 n95 n93 n40 n76 p139
  let p217 : e217 x := Classical.byContradiction fun n217 => c3037 h n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220
  let p94 : e94 x := Classical.byContradiction fun n94 => c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119
  let n211 : ¬ e211 x := fun p211 => c2094 h p211 p217
  c3222 h p94 n211 n219 p157 n117 n95 n93 n40 n76 p139

theorem c3273 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e42 x) → e157 x → (¬ e75 x) → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n39 n42 p157 n75 n95 n93 n40 n76 p139 =>
  let n18 : ¬ e18 x := fun p18 => c2379 h p18 p139 p157
  let n20 : ¬ e20 x := fun p20 => c2398 h p20 p139 p157
  let n19 : ¬ e19 x := fun p19 => c2391 h p19 p139 p157
  let n17 : ¬ e17 x := fun p17 => c2370 h p17 p139 p157
  let p16 : e16 x := Classical.byContradiction fun n16 => c6 h n16 n17 n18 n19 n20
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let p63 : e63 x := Classical.byContradiction fun n63 => c3271 h n63 n39 n42 p157 n75 n95 n93 n40 n76 p139
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n77 : ¬ e77 x := fun p77 => c3272 h p77 n39 n42 p157 n75 n95 n93 n40 n76 p139
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let p46 : e46 x := Classical.byContradiction fun n46 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  let p28 : e28 x := Classical.byContradiction fun n28 => c3216 h p41 n28 n53 n71 n70 n69 n56 n55 n52 p63 n30 n27 p139
  c2355 h p16 p28 p46

theorem c3274 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e157 x → (¬ e75 x) → (¬ e64 x) → (¬ e113 x) → (¬ e76 x) → e139 x → False :=
  fun p39 p157 n75 n64 n113 n76 p139 =>
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n112 : ¬ e112 x := fun p112 => c1080 h p112 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n63 : ¬ e63 x := fun p63 => c178 h p39 p63
  let n65 : ¬ e65 x := fun p65 => c180 h p39 p65
  let n109 : ¬ e109 x := fun p109 => c188 h p39 p109
  let n110 : ¬ e110 x := fun p110 => c189 h p39 p110
  let n118 : ¬ e118 x := fun p118 => c3168 h p118 n63 n65 n64 n80 n76 n75 n69 n70 p139
  let n114 : ¬ e114 x := fun p114 => c3227 h p114 p157 n117 n109 n76 p139
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c3275 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → (¬ e64 x) → (¬ e228 x) → (¬ e40 x) → e139 x → False :=
  fun p42 n64 n228 n40 p139 =>
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n31 : ¬ e31 x := fun p31 => c145 h p31 p42
  c3193 h p42 n31 n40 n43 n228 n64 p139

theorem c3276 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e75 x) → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p157 n75 n95 n93 n40 n76 p139 =>
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n113 : ¬ e113 x := fun p113 => c3262 h p113 n93 n40 n76 p139
  let n64 : ¬ e64 x := fun p64 => c3266 h p64 n113 n40 n76 p139
  let n42 : ¬ e42 x := fun p42 => c3275 h p42 n64 n228 n40 p139
  let n39 : ¬ e39 x := fun p39 => c3274 h p39 p157 n75 n64 n113 n76 p139
  c3273 h n39 n42 p157 n75 n95 n93 n40 n76 p139

theorem c3277 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e70 x) → (¬ e157 x) → (¬ e75 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n70 n157 n75 n93 n40 n76 p139 =>
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
  let n113 : ¬ e113 x := fun p113 => c3262 h p113 n93 n40 n76 p139
  let n64 : ¬ e64 x := fun p64 => c3266 h p64 n113 n40 n76 p139
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let n239 : ¬ e239 x := fun p239 => c3231 h p239 n69 n63 n157 n75 n153 p139
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n52 : ¬ e52 x := fun p52 => c430 h p52 p237
  let n141 : ¬ e141 x := fun p141 => c1535 h p141 p237
  let n154 : ¬ e154 x := fun p154 => c1721 h p154 p237
  let n231 : ¬ e231 x := fun p231 => c2114 h p231 p237
  let n232 : ¬ e232 x := fun p232 => c2118 h p232 p237
  let n319 : ¬ e319 x := fun p319 => c2133 h p237 p319
  let p158 : e158 x := Classical.byContradiction fun n158 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  let n117 : ¬ e117 x := fun p117 => c1139 h p117 p158
  let p109 : e109 x := Classical.byContradiction fun n109 => c3230 h p237 n113 n157 n117 n109 n153 p139
  let n55 : ¬ e55 x := fun p55 => c461 h p55 p109
  let n80 : ¬ e80 x := fun p80 => c745 h p80 p109
  let p143 : e143 x := Classical.byContradiction fun n143 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n317 : ¬ e317 x := fun p317 => c3177 h n153 n157 n64 n40 n80 n63 n75 n76 p317 p139
  let n193 : ¬ e193 x := fun p193 => c1576 h p143 p193
  let n197 : ¬ e197 x := fun p197 => c1577 h p143 p197
  let n315 : ¬ e315 x := fun p315 => c1581 h p143 p315
  c3259 h p143 n193 n317 n315 n319 n197 n157 n93 n153 p139

theorem c3278 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e95 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n75 n95 n93 n40 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n157 : ¬ e157 x := fun p157 => c3276 h p157 n75 n95 n93 n40 n76 p139
  let p70 : e70 x := Classical.byContradiction fun n70 => c3277 h n70 n157 n75 n93 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c621 h p70 p109
  c3210 h p70 n157 n109 n153 p139

theorem c3279 {x : ℕ → ℤ} (h : OddEvenBad x) : e75 x → (¬ e64 x) → (¬ e76 x) → e139 x → False :=
  fun p75 n64 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n237 : ¬ e237 x := fun p237 => c2554 h p75 p139 p237
  let p70 : e70 x := Classical.byContradiction fun n70 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let n109 : ¬ e109 x := fun p109 => c621 h p70 p109
  c3210 h p70 n157 n109 n153 p139

theorem c3280 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n157 n93 n40 n76 p139 =>
  let n113 : ¬ e113 x := fun p113 => c3262 h p113 n93 n40 n76 p139
  let n64 : ¬ e64 x := fun p64 => c3266 h p64 n113 n40 n76 p139
  let n75 : ¬ e75 x := fun p75 => c3279 h p75 n64 n76 p139
  let p95 : e95 x := Classical.byContradiction fun n95 => c3278 h n75 n95 n93 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c849 h p95 p109
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let p70 : e70 x := Classical.byContradiction fun n70 => c3277 h n70 n157 n75 n93 n40 n76 p139
  c3210 h p70 n157 n109 n153 p139

theorem c3281 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n63 n93 n40 n76 p139 =>
  let n113 : ¬ e113 x := fun p113 => c3262 h p113 n93 n40 n76 p139
  let n64 : ¬ e64 x := fun p64 => c3266 h p64 n113 n40 n76 p139
  let n75 : ¬ e75 x := fun p75 => c3279 h p75 n64 n76 p139
  let p95 : e95 x := Classical.byContradiction fun n95 => c3278 h n75 n95 n93 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c849 h p95 p109
  let p157 : e157 x := Classical.byContradiction fun n157 => c3280 h n157 n93 n40 n76 p139
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n114 : ¬ e114 x := fun p114 => c3227 h p114 p157 n117 n109 n76 p139
  let n39 : ¬ e39 x := fun p39 => c3274 h p39 p157 n75 n64 n113 n76 p139
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n70 : ¬ e70 x := fun p70 => c626 h p70 p157
  let n69 : ¬ e69 x := fun p69 => c616 h p69 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n110 : ¬ e110 x := fun p110 => c850 h p95 p110
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n112 : ¬ e112 x := fun p112 => c1080 h p112 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let p118 : e118 x := Classical.byContradiction fun n118 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  c3164 h p118 n63 n40 n39 n80 n75 n69 n62 n60 n58 n57 n56 n55 n54 n52 n70 p139 n76 n61 p95

theorem c3282 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n93 n40 n76 p139 =>
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n113 : ¬ e113 x := fun p113 => c3262 h p113 n93 n40 n76 p139
  let n64 : ¬ e64 x := fun p64 => c3266 h p64 n113 n40 n76 p139
  let n42 : ¬ e42 x := fun p42 => c3275 h p42 n64 n228 n40 p139
  let n75 : ¬ e75 x := fun p75 => c3279 h p75 n64 n76 p139
  let p95 : e95 x := Classical.byContradiction fun n95 => c3278 h n75 n95 n93 n40 n76 p139
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n98 : ¬ e98 x := fun p98 => c845 h p95 p98
  let n100 : ¬ e100 x := fun p100 => c847 h p95 p100
  let p157 : e157 x := Classical.byContradiction fun n157 => c3280 h n157 n93 n40 n76 p139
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
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n108 : ¬ e108 x := fun p108 => c1041 h p108 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n17 : ¬ e17 x := fun p17 => c2370 h p17 p139 p157
  let n18 : ¬ e18 x := fun p18 => c2379 h p18 p139 p157
  let n19 : ¬ e19 x := fun p19 => c2391 h p19 p139 p157
  let n20 : ¬ e20 x := fun p20 => c2398 h p20 p139 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let n39 : ¬ e39 x := fun p39 => c3274 h p39 p157 n75 n64 n113 n76 p139
  let p16 : e16 x := Classical.byContradiction fun n16 => c6 h n16 n17 n18 n19 n20
  let p63 : e63 x := Classical.byContradiction fun n63 => c3281 h n63 n93 n40 n76 p139
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let p118 : e118 x := Classical.byContradiction fun n118 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let p46 : e46 x := Classical.byContradiction fun n46 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  let p28 : e28 x := Classical.byContradiction fun n28 => c3216 h p41 n28 n53 n71 n70 n69 n56 n55 n52 p63 n30 n27 p139
  c2355 h p16 p28 p46

theorem c3284 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e158 x) → (¬ e117 x) → (¬ e63 x) → (¬ e113 x) → (¬ e69 x) → (¬ e75 x) → (¬ e109 x) → (¬ e153 x) → e139 x → False :=
  fun n157 n158 n117 n63 n113 n69 n75 n109 n153 p139 =>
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
  let n154 : ¬ e154 x := fun p154 => c3232 h p154 n113 n157 n117 n109 n153 p139
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c3285 {x : ℕ → ℤ} (h : OddEvenBad x) : e118 x → (¬ e52 x) → (¬ e55 x) → (¬ e117 x) → (¬ e80 x) → (¬ e63 x) → (¬ e113 x) → (¬ e70 x) → (¬ e75 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun p118 n52 n55 n117 n80 n63 n113 n70 n75 n40 n76 p139 =>
  let n64 : ¬ e64 x := fun p64 => c3266 h p64 n113 n40 n76 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let p93 : e93 x := Classical.byContradiction fun n93 => c3282 h n93 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n42 : ¬ e42 x := fun p42 => c275 h p42 p93
  let n39 : ¬ e39 x := fun p39 => c185 h p39 p93
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n53 : ¬ e53 x := fun p53 => c436 h p53 p118
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  let n158 : ¬ e158 x := fun p158 => c1143 h p118 p158
  let p65 : e65 x := Classical.byContradiction fun n65 => c3168 h p118 n63 n65 n64 n80 n76 n75 n69 n70 p139
  let n41 : ¬ e41 x := fun p41 => c251 h p41 p65
  let p157 : e157 x := Classical.byContradiction fun n157 => c3284 h n157 n158 n117 n63 n113 n69 n75 n109 n153 p139
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52

theorem c3286 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → (¬ e118 x) → (¬ e117 x) → (¬ e63 x) → (¬ e113 x) → (¬ e69 x) → (¬ e75 x) → e93 x → (¬ e76 x) → e139 x → False :=
  fun p157 n118 n117 n63 n113 n69 n75 p93 n76 p139 =>
  let n110 : ¬ e110 x := fun p110 => c795 h p93 p110
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n115 : ¬ e115 x := fun p115 => c1118 h p115 p139
  let n112 : ¬ e112 x := fun p112 => c1080 h p112 p139
  let n111 : ¬ e111 x := fun p111 => c1055 h p111 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n116 : ¬ e116 x := fun p116 => c1135 h p116 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n114 : ¬ e114 x := fun p114 => c3227 h p114 p157 n117 n109 n76 p139
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c3287 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e117 x) → (¬ e63 x) → (¬ e64 x) → (¬ e113 x) → (¬ e70 x) → (¬ e75 x) → (¬ e109 x) → (¬ e76 x) → e139 x → False :=
  fun n157 n117 n63 n64 n113 n70 n75 n109 n76 p139 =>
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n239 : ¬ e239 x := fun p239 => c3231 h p239 n69 n63 n157 n75 n153 p139
  let n237 : ¬ e237 x := fun p237 => c3230 h p237 n113 n157 n117 n109 n153 p139
  c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235

theorem c3288 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e117 x) → (¬ e80 x) → (¬ e63 x) → (¬ e113 x) → (¬ e70 x) → (¬ e75 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n117 n80 n63 n113 n70 n75 n40 n76 p139 =>
  let n64 : ¬ e64 x := fun p64 => c3266 h p64 n113 n40 n76 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let p93 : e93 x := Classical.byContradiction fun n93 => c3282 h n93 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let p157 : e157 x := Classical.byContradiction fun n157 => c3287 h n157 n117 n63 n64 n113 n70 n75 n109 n76 p139
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let p118 : e118 x := Classical.byContradiction fun n118 => c3286 h p157 n118 n117 n63 n113 n69 n75 p93 n76 p139
  let p55 : e55 x := Classical.byContradiction fun n55 => c3285 h p118 n52 n55 n117 n80 n63 n113 n70 n75 n40 n76 p139
  c473 h p55 p157

theorem c3289 {x : ℕ → ℤ} (h : OddEvenBad x) : e117 x → (¬ e63 x) → (¬ e64 x) → (¬ e70 x) → (¬ e75 x) → (¬ e76 x) → e139 x → False :=
  fun p117 n63 n64 n70 n75 n76 p139 =>
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n238 : ¬ e238 x := fun p238 => c1495 h p139 p238
  let n236 : ¬ e236 x := fun p236 => c1494 h p139 p236
  let n235 : ¬ e235 x := fun p235 => c1493 h p139 p235
  let n160 : ¬ e160 x := fun p160 => c1475 h p139 p160
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n73 : ¬ e73 x := fun p73 => c663 h p73 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let n157 : ¬ e157 x := fun p157 => c1138 h p117 p157
  let n158 : ¬ e158 x := fun p158 => c1139 h p117 p158
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let p237 : e237 x := Classical.byContradiction fun n237 => c3040 h n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235
  let p154 : e154 x := Classical.byContradiction fun n154 => c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160
  c1721 h p154 p237

theorem c3291 {x : ℕ → ℤ} (h : OddEvenBad x) : e113 x → (¬ e69 x) → (¬ e75 x) → (¬ e76 x) → e139 x → False :=
  fun p113 n69 n75 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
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
  let n154 : ¬ e154 x := fun p154 => c1091 h p113 p154
  let n157 : ¬ e157 x := fun p157 => c1092 h p113 p157
  let n158 : ¬ e158 x := fun p158 => c1093 h p113 p158
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
  c3031 h n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160

theorem c3292 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e70 x) → (¬ e75 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n63 n70 n75 n40 n76 p139 =>
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let n113 : ¬ e113 x := fun p113 => c3291 h p113 n69 n75 n76 p139
  let n64 : ¬ e64 x := fun p64 => c3266 h p64 n113 n40 n76 p139
  let p93 : e93 x := Classical.byContradiction fun n93 => c3282 h n93 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n117 : ¬ e117 x := fun p117 => c3289 h p117 n63 n64 n70 n75 n76 p139
  let p157 : e157 x := Classical.byContradiction fun n157 => c3287 h n157 n117 n63 n64 n113 n70 n75 n109 n76 p139
  let p80 : e80 x := Classical.byContradiction fun n80 => c3288 h n117 n80 n63 n113 n70 n75 n40 n76 p139
  c752 h p80 p157

theorem c3293 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e70 x) → (¬ e75 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n70 n75 n40 n76 p139 =>
  let p93 : e93 x := Classical.byContradiction fun n93 => c3282 h n93 n40 n76 p139
  let n100 : ¬ e100 x := fun p100 => c791 h p93 p100
  let n98 : ¬ e98 x := fun p98 => c789 h p93 p98
  let n97 : ¬ e97 x := fun p97 => c788 h p93 p97
  let n42 : ¬ e42 x := fun p42 => c275 h p42 p93
  let n39 : ¬ e39 x := fun p39 => c185 h p39 p93
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n44 : ¬ e44 x := fun p44 => c3240 h p44 n228 n40 p139
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n119 : ¬ e119 x := fun p119 => c1153 h p119 p139
  let n107 : ¬ e107 x := fun p107 => c1032 h p107 p139
  let n99 : ¬ e99 x := fun p99 => c916 h p99 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let n78 : ¬ e78 x := fun p78 => c713 h p78 p139
  let n49 : ¬ e49 x := fun p49 => c393 h p49 p139
  let n48 : ¬ e48 x := fun p48 => c386 h p48 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let p63 : e63 x := Classical.byContradiction fun n63 => c3292 h n63 n70 n75 n40 n76 p139
  let n45 : ¬ e45 x := fun p45 => c362 h p45 p63
  let n54 : ¬ e54 x := fun p54 => c443 h p54 p63
  let p157 : e157 x := Classical.byContradiction fun n157 => c3212 h n157 p63 n76 p139
  let n59 : ¬ e59 x := fun p59 => c2500 h p59 p63 p157
  let n71 : ¬ e71 x := fun p71 => c2504 h p63 p71 p157
  let n106 : ¬ e106 x := fun p106 => c2511 h p63 p106 p157
  let n52 : ¬ e52 x := fun p52 => c427 h p52 p157
  let n55 : ¬ e55 x := fun p55 => c473 h p55 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n57 : ¬ e57 x := fun p57 => c498 h p57 p157
  let n58 : ¬ e58 x := fun p58 => c509 h p58 p157
  let n60 : ¬ e60 x := fun p60 => c524 h p60 p157
  let n61 : ¬ e61 x := fun p61 => c534 h p61 p157
  let n62 : ¬ e62 x := fun p62 => c542 h p62 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n108 : ¬ e108 x := fun p108 => c1041 h p108 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n120 : ¬ e120 x := fun p120 => c1178 h p120 p157
  let n17 : ¬ e17 x := fun p17 => c2370 h p17 p139 p157
  let n18 : ¬ e18 x := fun p18 => c2379 h p18 p139 p157
  let n19 : ¬ e19 x := fun p19 => c2391 h p19 p139 p157
  let n20 : ¬ e20 x := fun p20 => c2398 h p20 p139 p157
  let n53 : ¬ e53 x := fun p53 => c3214 h p53 p157
  let p118 : e118 x := Classical.byContradiction fun n118 => c19 h n45 n97 n98 n48 n99 n100 n57 n105 n106 n60 n107 n108 n75 n117 n118 n78 n119 n120
  let p16 : e16 x := Classical.byContradiction fun n16 => c6 h n16 n17 n18 n19 n20
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  let p41 : e41 x := Classical.byContradiction fun n41 => c3021 h n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52
  let n47 : ¬ e47 x := fun p47 => c247 h p41 p47
  let n50 : ¬ e50 x := fun p50 => c250 h p41 p50
  let n27 : ¬ e27 x := fun p27 => c2408 h p27 p41 p63
  let n30 : ¬ e30 x := fun p30 => c2428 h p30 p41 p63
  let p46 : e46 x := Classical.byContradiction fun n46 => c12 h n45 n46 n47 n48 n49 n50 n57 n58 n59 n60 n61 n62 n75 n76 n77 n78 n79 n80
  let p28 : e28 x := Classical.byContradiction fun n28 => c3216 h p41 n28 n53 n71 n70 n69 n56 n55 n52 p63 n30 n27 p139
  c2355 h p16 p28 p46

theorem c3294 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → (¬ e109 x) → (¬ e153 x) → e139 x → False :=
  fun p70 n109 n153 p139 =>
  let n157 : ¬ e157 x := fun p157 => c626 h p70 p157
  c3210 h p70 n157 n109 n153 p139

theorem c3295 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → (¬ e185 x) → (¬ e183 x) → (¬ e145 x) → (¬ e143 x) → (¬ e308 x) → (¬ e141 x) → (¬ e193 x) → (¬ e317 x) → e75 x → (¬ e315 x) → (¬ e153 x) → e139 x → False :=
  fun p302 n185 n183 n145 n143 n308 n141 n193 n317 p75 n315 n153 p139 =>
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n304 : ¬ e304 x := fun p304 => c2212 h p302 p304
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n312 : ¬ e312 x := fun p312 => c2216 h p302 p312
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let p191 : e191 x := Classical.byContradiction fun n191 => c3256 h p302 n191 n308 n315 p139
  let n195 : ¬ e195 x := fun p195 => c2030 h p191 p195
  let n311 : ¬ e311 x := fun p311 => c2560 h p75 p191 p311
  let p181 : e181 x := Classical.byContradiction fun n181 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n187 : ¬ e187 x := fun p187 => c1937 h p181 p187
  let n313 : ¬ e313 x := fun p313 => c1953 h p181 p313
  c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318

theorem c3296 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e313 x) → (¬ e187 x) → (¬ e181 x) → (¬ e318 x) → (¬ e314 x) → (¬ e312 x) → (¬ e306 x) → (¬ e302 x) → (¬ e185 x) → (¬ e183 x) → (¬ e145 x) → (¬ e143 x) → (¬ e141 x) → (¬ e193 x) → (¬ e317 x) → (¬ e153 x) → e139 x → False :=
  fun n313 n187 n181 n318 n314 n312 n306 n302 n185 n183 n145 n143 n141 n193 n317 n153 p139 =>
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n301 : ¬ e301 x := fun p301 => c1504 h p139 p301
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n163 : ¬ e163 x := fun p163 => c1477 h p139 p163
  let n161 : ¬ e161 x := fun p161 => c1476 h p139 p161
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n123 : ¬ e123 x := fun p123 => c1216 h p123 p139
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let p195 : e195 x := Classical.byContradiction fun n195 => c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318
  let p311 : e311 x := Classical.byContradiction fun n311 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  c2071 h p195 p311

theorem c3297 {x : ℕ → ℤ} (h : OddEvenBad x) : e313 x → (¬ e318 x) → (¬ e316 x) → (¬ e191 x) → (¬ e193 x) → (¬ e317 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e315 x) → (¬ e153 x) → e139 x → False :=
  fun p313 n318 n316 n191 n193 n317 n319 n197 n157 n315 n153 p139 =>
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n195 : ¬ e195 x := fun p195 => c2072 h p195 p313
  let n199 : ¬ e199 x := fun p199 => c2085 h p199 p313
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c3298 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e308 x) → (¬ e141 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n143 n308 n141 n40 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let p93 : e93 x := Classical.byContradiction fun n93 => c3282 h n93 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n70 : ¬ e70 x := fun p70 => c3294 h p70 n109 n153 p139
  let p75 : e75 x := Classical.byContradiction fun n75 => c3293 h n70 n75 n40 n76 p139
  let p64 : e64 x := Classical.byContradiction fun n64 => c3279 h p75 n64 n76 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3263 h p75 p64 n113 n153 p139
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n55 : ¬ e55 x := fun p55 => c460 h p55 p64
  let n52 : ¬ e52 x := fun p52 => c418 h p52 p64
  let n231 : ¬ e231 x := fun p231 => c2553 h p75 p139 p231
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n315 : ¬ e315 x := fun p315 => c823 h p93 p315
  let n228 : ¬ e228 x := fun p228 => c3221 h p228 n40 p139 n76
  let n43 : ¬ e43 x := fun p43 => c3205 h p43 p139
  let n240 : ¬ e240 x := fun p240 => c1496 h p139 p240
  let n227 : ¬ e227 x := fun p227 => c1492 h p139 p227
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n79 : ¬ e79 x := fun p79 => c730 h p79 p139
  let p232 : e232 x := Classical.byContradiction fun n232 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n145 : ¬ e145 x := fun p145 => c1603 h p145 p232
  let n183 : ¬ e183 x := fun p183 => c1976 h p183 p232
  let n185 : ¬ e185 x := fun p185 => c2006 h p185 p232
  let n302 : ¬ e302 x := fun p302 => c3295 h p302 n185 n183 n145 n143 n308 n141 n193 n317 p75 n315 n153 p139
  let n191 : ¬ e191 x := fun p191 => c3200 h p191 n302 p139
  let p304 : e304 x := Classical.byContradiction fun n304 => c3253 h n304 n308 n302 n315 p139
  let n306 : ¬ e306 x := fun p306 => c2225 h p304 p306
  let n312 : ¬ e312 x := fun p312 => c2228 h p304 p312
  let n314 : ¬ e314 x := fun p314 => c2229 h p304 p314
  let n316 : ¬ e316 x := fun p316 => c2230 h p304 p316
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  let n181 : ¬ e181 x := fun p181 => c2645 h p113 p181 p304
  let n313 : ¬ e313 x := fun p313 => c3297 h p313 n318 n316 n191 n193 n317 n319 n197 n157 n315 n153 p139
  let p187 : e187 x := Classical.byContradiction fun n187 => c3296 h n313 n187 n181 n318 n314 n312 n306 n302 n185 n183 n145 n143 n141 n193 n317 n153 p139
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n199 : ¬ e199 x := fun p199 => c2015 h p187 p199
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c3299 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e302 x) → e143 x → (¬ e308 x) → (¬ e193 x) → (¬ e317 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e315 x) → (¬ e153 x) → e139 x → False :=
  fun n302 p143 n308 n193 n317 n319 n197 n157 n315 n153 p139 =>
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n191 : ¬ e191 x := fun p191 => c3200 h p191 n302 p139
  let p304 : e304 x := Classical.byContradiction fun n304 => c3253 h n304 n308 n302 n315 p139
  let n306 : ¬ e306 x := fun p306 => c2225 h p304 p306
  let n314 : ¬ e314 x := fun p314 => c2229 h p304 p314
  let n316 : ¬ e316 x := fun p316 => c2230 h p304 p316
  let n318 : ¬ e318 x := fun p318 => c2231 h p304 p318
  let n195 : ¬ e195 x := fun p195 => c2681 h p143 p195 p304
  let p199 : e199 x := Classical.byContradiction fun n199 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  let p187 : e187 x := Classical.byContradiction fun n187 => c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318
  c2015 h p187 p199

theorem c3300 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e141 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n308 n141 n40 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let p93 : e93 x := Classical.byContradiction fun n93 => c3282 h n93 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n70 : ¬ e70 x := fun p70 => c3294 h p70 n109 n153 p139
  let p75 : e75 x := Classical.byContradiction fun n75 => c3293 h n70 n75 n40 n76 p139
  let p64 : e64 x := Classical.byContradiction fun n64 => c3279 h p75 n64 n76 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3263 h p75 p64 n113 n153 p139
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n315 : ¬ e315 x := fun p315 => c823 h p93 p315
  let n305 : ¬ e305 x := fun p305 => c1506 h p139 p305
  let n171 : ¬ e171 x := fun p171 => c1481 h p139 p171
  let n169 : ¬ e169 x := fun p169 => c1480 h p139 p169
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let p143 : e143 x := Classical.byContradiction fun n143 => c3298 h n143 n308 n141 n40 n76 p139
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n185 : ¬ e185 x := fun p185 => c1574 h p143 p185
  let n313 : ¬ e313 x := fun p313 => c1580 h p143 p313
  let p302 : e302 x := Classical.byContradiction fun n302 => c3299 h n302 p143 n308 n193 n317 n319 n197 n157 n315 n153 p139
  let n306 : ¬ e306 x := fun p306 => c2213 h p302 p306
  let n314 : ¬ e314 x := fun p314 => c2217 h p302 p314
  let n318 : ¬ e318 x := fun p318 => c2219 h p302 p318
  let p191 : e191 x := Classical.byContradiction fun n191 => c3256 h p302 n191 n308 n315 p139
  let n187 : ¬ e187 x := fun p187 => c2679 h p143 p187 p302
  let n195 : ¬ e195 x := fun p195 => c2030 h p191 p195
  c80 h n129 n169 n305 n131 n171 n306 n145 n185 n313 n147 n187 n314 n153 n193 n317 n155 n195 n318

theorem c3301 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → e308 x → (¬ e193 x) → (¬ e317 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e315 x) → (¬ e153 x) → e139 x → False :=
  fun p143 p308 n193 n317 n319 n197 n157 n315 n153 p139 =>
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n316 : ¬ e316 x := fun p316 => c2244 h p308 p316
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n195 : ¬ e195 x := fun p195 => c2682 h p143 p195 p308
  let n199 : ¬ e199 x := fun p199 => c2683 h p143 p199 p308
  c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153

theorem c3302 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e195 x) → (¬ e143 x) → (¬ e183 x) → (¬ e311 x) → (¬ e191 x) → (¬ e318 x) → (¬ e316 x) → (¬ e312 x) → (¬ e304 x) → (¬ e141 x) → (¬ e193 x) → (¬ e317 x) → (¬ e319 x) → (¬ e197 x) → (¬ e157 x) → (¬ e315 x) → (¬ e153 x) → e139 x → False :=
  fun n195 n143 n183 n311 n191 n318 n316 n312 n304 n141 n193 n317 n319 n197 n157 n315 n153 p139 =>
  let n303 : ¬ e303 x := fun p303 => c1505 h p139 p303
  let n189 : ¬ e189 x := fun p189 => c1487 h p139 p189
  let n167 : ¬ e167 x := fun p167 => c1479 h p139 p167
  let n165 : ¬ e165 x := fun p165 => c1478 h p139 p165
  let n159 : ¬ e159 x := fun p159 => c1474 h p139 p159
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let p181 : e181 x := Classical.byContradiction fun n181 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let p199 : e199 x := Classical.byContradiction fun n199 => c3049 h n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153
  c1942 h p181 p199

theorem c3303 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e141 x) → (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n141 n40 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let p93 : e93 x := Classical.byContradiction fun n93 => c3282 h n93 n40 n76 p139
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n70 : ¬ e70 x := fun p70 => c3294 h p70 n109 n153 p139
  let p75 : e75 x := Classical.byContradiction fun n75 => c3293 h n70 n75 n40 n76 p139
  let p64 : e64 x := Classical.byContradiction fun n64 => c3279 h p75 n64 n76 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3263 h p75 p64 n113 n153 p139
  let n193 : ¬ e193 x := fun p193 => c1095 h p113 p193
  let n317 : ¬ e317 x := fun p317 => c2522 h p64 p75 p317
  let n319 : ¬ e319 x := fun p319 => c693 h p75 p319
  let n197 : ¬ e197 x := fun p197 => c687 h p75 p197
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let n315 : ¬ e315 x := fun p315 => c823 h p93 p315
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n121 : ¬ e121 x := fun p121 => c1194 h p121 p139
  let p308 : e308 x := Classical.byContradiction fun n308 => c3300 h n308 n141 n40 n76 p139
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n316 : ¬ e316 x := fun p316 => c2244 h p308 p316
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n191 : ¬ e191 x := fun p191 => c2986 h p191 p308
  let n10 : ¬ e10 x := fun p10 => c2275 h p10 p93 p308
  let n311 : ¬ e311 x := fun p311 => c2651 h p113 p308 p311
  let n183 : ¬ e183 x := fun p183 => c2647 h p113 p183 p308
  let n143 : ¬ e143 x := fun p143 => c3301 h p143 p308 n193 n317 n319 n197 n157 n315 n153 p139
  let p195 : e195 x := Classical.byContradiction fun n195 => c3302 h n195 n143 n183 n311 n191 n318 n316 n312 n304 n141 n193 n317 n319 n197 n157 n315 n153 p139
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  let n13 : ¬ e13 x := fun p13 => c3149 h p195 n187 n141 n183 n147 p13 p308 n121
  let n11 : ¬ e11 x := fun p11 => c2304 h p11 p93 p308
  c2773 h n11 n10 n13

theorem c3304 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e76 x) → e139 x → False :=
  fun n40 n76 p139 =>
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n156 : ¬ e156 x := fun p156 => c1473 h p139 p156
  let n155 : ¬ e155 x := fun p155 => c1472 h p139 p155
  let n152 : ¬ e152 x := fun p152 => c1471 h p139 p152
  let n151 : ¬ e151 x := fun p151 => c1470 h p139 p151
  let n150 : ¬ e150 x := fun p150 => c1469 h p139 p150
  let n147 : ¬ e147 x := fun p147 => c1467 h p139 p147
  let n135 : ¬ e135 x := fun p135 => c1375 h p135 p139
  let n134 : ¬ e134 x := fun p134 => c1369 h p134 p139
  let n133 : ¬ e133 x := fun p133 => c1315 h p133 p139
  let n131 : ¬ e131 x := fun p131 => c1310 h p131 p139
  let n130 : ¬ e130 x := fun p130 => c1309 h p130 p139
  let n129 : ¬ e129 x := fun p129 => c1307 h p129 p139
  let n127 : ¬ e127 x := fun p127 => c1277 h p127 p139
  let n126 : ¬ e126 x := fun p126 => c1271 h p126 p139
  let n125 : ¬ e125 x := fun p125 => c1248 h p125 p139
  let n72 : ¬ e72 x := fun p72 => c648 h p72 p139
  let n66 : ¬ e66 x := fun p66 => c572 h p66 p139
  let p93 : e93 x := Classical.byContradiction fun n93 => c3282 h n93 n40 n76 p139
  let n39 : ¬ e39 x := fun p39 => c185 h p39 p93
  let n42 : ¬ e42 x := fun p42 => c275 h p42 p93
  let n109 : ¬ e109 x := fun p109 => c794 h p93 p109
  let n70 : ¬ e70 x := fun p70 => c3294 h p70 n109 n153 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let p75 : e75 x := Classical.byContradiction fun n75 => c3293 h n70 n75 n40 n76 p139
  let n57 : ¬ e57 x := fun p57 => c494 h p57 p75
  let n60 : ¬ e60 x := fun p60 => c519 h p60 p75
  let n157 : ¬ e157 x := fun p157 => c686 h p75 p157
  let p64 : e64 x := Classical.byContradiction fun n64 => c3279 h p75 n64 n76 p139
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
  let n128 : ¬ e128 x := fun p128 => c2526 h p64 p128 p139
  let n132 : ¬ e132 x := fun p132 => c2527 h p64 p132 p139
  let p113 : e113 x := Classical.byContradiction fun n113 => c3263 h p75 p64 n113 n153 p139
  let n154 : ¬ e154 x := fun p154 => c1091 h p113 p154
  let p141 : e141 x := Classical.byContradiction fun n141 => c3303 h n141 n40 n76 p139
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n146 : ¬ e146 x := fun p146 => c1510 h p141 p146
  let n148 : ¬ e148 x := fun p148 => c1512 h p141 p148
  let n136 : ¬ e136 x := fun p136 => c2552 h p75 p136 p141
  let n27 : ¬ e27 x := fun p27 => c3260 h p27 n148 n146 n145 n154 n132 n69 n60 n57 n153 p139
  let p30 : e30 x := Classical.byContradiction fun n30 => c3028 h n128 n30 n152 n150 n127 n63 n39 n133 n125 n42 n135 n126 n27 n134 n66 n151 n136
  let n33 : ¬ e33 x := fun p33 => c133 h p30 p33
  let n36 : ¬ e36 x := fun p36 => c134 h p30 p36
  c25 h n33 n129 n130 n36 n131 n132 n57 n145 n146 n60 n147 n148 n69 n153 n154 n72 n155 n156

theorem c3306 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e76 x) → e139 x → False :=
  fun n157 n76 p139 =>
  let p40 : e40 x := Classical.byContradiction fun n40 => c3304 h n40 n76 p139
  let n64 : ¬ e64 x := fun p64 => c216 h p40 p64
  let n75 : ¬ e75 x := fun p75 => c3279 h p75 n64 n76 p139
  let n153 : ¬ e153 x := fun p153 => c3208 h p153 n76 p139
  let n109 : ¬ e109 x := fun p109 => c225 h p40 p109
  let n70 : ¬ e70 x := fun p70 => c3294 h p70 n109 n153 p139
  let n69 : ¬ e69 x := fun p69 => c3234 h p69 n70 n76 p139
  let n113 : ¬ e113 x := fun p113 => c3291 h p113 n69 n75 n76 p139
  let n63 : ¬ e63 x := fun p63 => c3212 h n157 p63 n76 p139
  let n117 : ¬ e117 x := fun p117 => c3289 h p117 n63 n64 n70 n75 n76 p139
  c3287 h n157 n117 n63 n64 n113 n70 n75 n109 n76 p139


end Erdos789.Ten
