import ErdosNotes.P789.Ten.Deduce00

/-!
Ordinary Lean terms implementing unit propagation. Each c_i states that
the complements of the literals of clause i imply False. The last clause
is empty. No SAT solver is invoked or trusted during replay.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c2907 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → e51 x → False :=
  fun p70 p51 =>
  let p111 : e111 x := Classical.byContradiction fun n111 => c2905 h n111 p51
  let n175 : ¬ e175 x := fun p175 => c1064 h p111 p175
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n163 : ¬ e163 x := fun p163 => c1059 h p111 p163
  let n151 : ¬ e151 x := fun p151 => c1057 h p111 p151
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n159 : ¬ e159 x := fun p159 => c2893 h p159 n127 n151 n163 n165 n167 n175 p51
  let n139 : ¬ e139 x := fun p139 => c1055 h p111 p139
  let n239 : ¬ e239 x := fun p239 => c415 h p51 p239
  let n157 : ¬ e157 x := fun p157 => c410 h p51 p157
  let n137 : ¬ e137 x := fun p137 => c406 h p51 p137
  let n76 : ¬ e76 x := fun p76 => c400 h p51 p76
  let n58 : ¬ e58 x := fun p58 => c502 h p58 p70
  let n61 : ¬ e61 x := fun p61 => c527 h p61 p70
  let n303 : ¬ e303 x := fun p303 => c2874 h p303 p70 n159 n175 p51
  let p309 : e309 x := Classical.byContradiction fun n309 => c2906 h n309 n303 p51
  let n46 : ¬ e46 x := fun p46 => c379 h p46 p309
  let n49 : ¬ e49 x := fun p49 => c396 h p49 p309
  let n145 : ¬ e145 x := fun p145 => c1611 h p145 p309
  let n147 : ¬ e147 x := fun p147 => c1627 h p147 p309
  let n229 : ¬ e229 x := fun p229 => c2111 h p229 p309
  let n230 : ¬ e230 x := fun p230 => c2113 h p230 p309
  let n233 : ¬ e233 x := fun p233 => c2122 h p233 p309
  let n234 : ¬ e234 x := fun p234 => c2124 h p234 p309
  let n240 : ¬ e240 x := fun p240 => c2139 h p240 p309
  let n79 : ¬ e79 x := fun p79 => c743 h p79 p309
  c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240

theorem c2908 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e70 x) → e51 x → (¬ e159 x) → (¬ e163 x) → (¬ e127 x) → (¬ e151 x) → (¬ e135 x) → (¬ e165 x) → (¬ e167 x) → (¬ e175 x) → False :=
  fun n70 p51 n159 n163 n127 n151 n135 n165 n167 n175 =>
  let p67 : e67 x := Classical.byContradiction fun n67 => c2890 h n135 n70 n159 n67 n127 n151 n163 n165 n167 n175 p51
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n309 : ¬ e309 x := fun p309 => c602 h p67 p309
  c2906 h n309 n303 p51

theorem c2909 {x : ℕ → ℤ} (h : OddEvenBad x) : e51 x → False :=
  fun p51 =>
  let p111 : e111 x := Classical.byContradiction fun n111 => c2905 h n111 p51
  let n127 : ¬ e127 x := fun p127 => c1049 h p111 p127
  let n135 : ¬ e135 x := fun p135 => c1053 h p111 p135
  let n151 : ¬ e151 x := fun p151 => c1057 h p111 p151
  let n163 : ¬ e163 x := fun p163 => c1059 h p111 p163
  let n165 : ¬ e165 x := fun p165 => c1060 h p111 p165
  let n167 : ¬ e167 x := fun p167 => c1061 h p111 p167
  let n175 : ¬ e175 x := fun p175 => c1064 h p111 p175
  let n159 : ¬ e159 x := fun p159 => c2893 h p159 n127 n151 n163 n165 n167 n175 p51
  let n70 : ¬ e70 x := fun p70 => c2907 h p70 p51
  c2908 h n70 p51 n159 n163 n127 n151 n135 n165 n167 n175

theorem c2910 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e315 x) → (¬ e316 x) → (¬ e301 x) → (¬ e149 x) → e67 x → (¬ e127 x) → (¬ e163 x) → (¬ e151 x) → (¬ e135 x) → (¬ e165 x) → (¬ e167 x) → (¬ e303 x) → (¬ e309 x) → (¬ e175 x) → False :=
  fun n308 n315 n316 n301 n149 p67 n127 n163 n151 n135 n165 n167 n303 n309 n175 =>
  let n307 : ¬ e307 x := fun p307 => c601 h p67 p307
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n189 : ¬ e189 x := fun p189 => c598 h p67 p189
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n173 : ¬ e173 x := fun p173 => c594 h p67 p173
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n137 : ¬ e137 x := fun p137 => c589 h p67 p137
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let p304 : e304 x := Classical.byContradiction fun n304 => c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316
  let n161 : ¬ e161 x := fun p161 => c1786 h p161 p304
  let n302 : ¬ e302 x := fun p302 => c2212 h p302 p304
  let n310 : ¬ e310 x := fun p310 => c2227 h p304 p310
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2911 {x : ℕ → ℤ} (h : OddEvenBad x) : e111 x → e308 x → e67 x → (¬ e163 x) → (¬ e165 x) → (¬ e167 x) → (¬ e175 x) → False :=
  fun p111 p308 p67 n163 n165 n167 n175 =>
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n285 : ¬ e285 x := fun p285 => c2181 h p285 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n169 : ¬ e169 x := fun p169 => c1839 h p169 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n173 : ¬ e173 x := fun p173 => c594 h p67 p173
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let n81 : ¬ e81 x := fun p81 => c761 h p81 p111
  let n83 : ¬ e83 x := fun p83 => c765 h p83 p111
  let n85 : ¬ e85 x := fun p85 => c770 h p85 p111
  let n87 : ¬ e87 x := fun p87 => c776 h p87 p111
  let n89 : ¬ e89 x := fun p89 => c782 h p89 p111
  let n91 : ¬ e91 x := fun p91 => c783 h p91 p111
  let n95 : ¬ e95 x := fun p95 => c851 h p95 p111
  let n97 : ¬ e97 x := fun p97 => c906 h p97 p111
  let n99 : ¬ e99 x := fun p99 => c911 h p99 p111
  let n171 : ¬ e171 x := fun p171 => c1062 h p111 p171
  let p286 : e286 x := Classical.byContradiction fun n286 => c66 h n81 n161 n281 n83 n163 n282 n85 n165 n283 n87 n167 n284 n89 n169 n285 n91 n171 n286
  let p290 : e290 x := Classical.byContradiction fun n290 => c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290
  c2182 h p286 p290

theorem c2915 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e292 x) → (¬ e319 x) → e95 x → (¬ e81 x) → (¬ e83 x) → (¬ e197 x) → (¬ e199 x) → e308 x → (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → e67 x → (¬ e163 x) → (¬ e309 x) → (¬ e159 x) → False :=
  fun p193 n292 n319 p95 n81 n83 n197 n199 p308 n147 n145 n157 p67 n163 n309 n159 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n137 : ¬ e137 x := fun p137 => c589 h p67 p137
  let n101 : ¬ e101 x := fun p101 => c937 h p101 p193
  let n105 : ¬ e105 x := fun p105 => c1023 h p105 p193
  let n181 : ¬ e181 x := fun p181 => c1939 h p181 p193
  let n183 : ¬ e183 x := fun p183 => c1971 h p183 p193
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n187 : ¬ e187 x := fun p187 => c2012 h p187 p193
  let n294 : ¬ e294 x := fun p294 => c2059 h p193 p294
  let p313 : e313 x := Classical.byContradiction fun n313 => c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320
  let n291 : ¬ e291 x := fun p291 => c2196 h p291 p313
  let n293 : ¬ e293 x := fun p293 => c2201 h p293 p313
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c2916 {x : ℕ → ℤ} (h : OddEvenBad x) : e317 x → (¬ e319 x) → (¬ e197 x) → (¬ e199 x) → e308 x → (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → e67 x → (¬ e309 x) → (¬ e159 x) → False :=
  fun p317 n319 n197 n199 p308 n147 n145 n157 p67 n309 n159 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n137 : ¬ e137 x := fun p137 => c589 h p67 p137
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n187 : ¬ e187 x := fun p187 => c2018 h p187 p317
  let n313 : ¬ e313 x := fun p313 => c2252 h p313 p317
  c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320

theorem c2917 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → (¬ e319 x) → (¬ e197 x) → (¬ e199 x) → e308 x → (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → e67 x → (¬ e309 x) → (¬ e159 x) → False :=
  fun p195 n319 n197 n199 p308 n147 n145 n157 p67 n309 n159 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n137 : ¬ e137 x := fun p137 => c589 h p67 p137
  let n185 : ¬ e185 x := fun p185 => c2004 h p185 p195
  let n187 : ¬ e187 x := fun p187 => c2013 h p187 p195
  let n313 : ¬ e313 x := fun p313 => c2072 h p195 p313
  c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320

theorem c2918 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e319 x) → e95 x → (¬ e81 x) → (¬ e83 x) → (¬ e197 x) → (¬ e199 x) → e308 x → (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → e67 x → (¬ e163 x) → (¬ e309 x) → (¬ e159 x) → False :=
  fun p193 n319 p95 n81 n83 n197 n199 p308 n147 n145 n157 p67 n163 n309 n159 =>
  let n292 : ¬ e292 x := fun p292 => c2058 h p193 p292
  c2915 h p193 n292 n319 p95 n81 n83 n197 n199 p308 n147 n145 n157 p67 n163 n309 n159

theorem c2919 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e187 x) → (¬ e292 x) → (¬ e81 x) → (¬ e83 x) → e153 x → (¬ e319 x) → (¬ e197 x) → (¬ e199 x) → (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → (¬ e159 x) → e308 x → e67 x → (¬ e163 x) → (¬ e309 x) → False :=
  fun n187 n292 n81 n83 p153 n319 n197 n199 n147 n145 n157 n159 p308 p67 n163 n309 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n185 : ¬ e185 x := fun p185 => c2700 h p153 p185 p308
  let n181 : ¬ e181 x := fun p181 => c2697 h p153 p181 p308
  let n107 : ¬ e107 x := fun p107 => c1035 h p107 p153
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n137 : ¬ e137 x := fun p137 => c589 h p67 p137
  let p313 : e313 x := Classical.byContradiction fun n313 => c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320
  let n183 : ¬ e183 x := fun p183 => c1990 h p183 p313
  let n293 : ¬ e293 x := fun p293 => c2201 h p293 p313
  let n294 : ¬ e294 x := fun p294 => c2203 h p294 p313
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c2920 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e292 x) → (¬ e81 x) → (¬ e83 x) → (¬ e87 x) → (¬ e85 x) → e153 x → (¬ e193 x) → (¬ e319 x) → (¬ e197 x) → (¬ e199 x) → (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → (¬ e159 x) → e308 x → e67 x → (¬ e163 x) → (¬ e165 x) → (¬ e167 x) → (¬ e309 x) → False :=
  fun n292 n81 n83 n87 n85 p153 n193 n319 n197 n199 n147 n145 n157 n159 p308 p67 n163 n165 n167 n309 =>
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n181 : ¬ e181 x := fun p181 => c2697 h p153 p181 p308
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n115 : ¬ e115 x := fun p115 => c1121 h p115 p153
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n103 : ¬ e103 x := fun p103 => c979 h p103 p153
  let n101 : ¬ e101 x := fun p101 => c931 h p101 p153
  let n195 : ¬ e195 x := fun p195 => c2917 h p195 n319 n197 n199 p308 n147 n145 n157 p67 n309 n159
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let p187 : e187 x := Classical.byContradiction fun n187 => c2919 h n187 n292 n81 n83 p153 n319 n197 n199 n147 n145 n157 n159 p308 p67 n163 n309
  let n183 : ¬ e183 x := fun p183 => c1969 h p183 p187
  let n298 : ¬ e298 x := fun p298 => c2016 h p187 p298
  c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298

theorem c2921 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → (¬ e13 x) → (¬ e87 x) → (¬ e85 x) → (¬ e111 x) → e308 x → (¬ e149 x) → e67 x → (¬ e127 x) → (¬ e151 x) → (¬ e135 x) → (¬ e165 x) → (¬ e167 x) → (¬ e175 x) → False :=
  fun n109 n13 n87 n85 n111 p308 n149 p67 n127 n151 n135 n165 n167 n175 =>
  let n95 : ¬ e95 x := fun p95 => c2778 h p95 n13 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n189 : ¬ e189 x := fun p189 => c598 h p67 p189
  let n173 : ¬ e173 x := fun p173 => c594 h p67 p173
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  let n276 : ¬ e276 x := fun p276 => c2169 h p276 p296
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n268 : ¬ e268 x := fun p268 => c2725 h p268 p296 p308
  let n11 : ¬ e11 x := fun p11 => c2858 h p11 p296 n85 n87 p308
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let n263 : ¬ e263 x := fun p263 => c2290 h p10 p263 p308
  let n267 : ¬ e267 x := fun p267 => c2291 h p10 p267 p308
  let n275 : ¬ e275 x := fun p275 => c2292 h p10 p275 p308
  c60 h n85 n125 n263 n87 n127 n264 n93 n133 n267 n95 n135 n268 n109 n149 n275 n111 n151 n276

theorem c2922 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e13 x) → (¬ e87 x) → (¬ e175 x) → (¬ e85 x) → (¬ e111 x) → e308 x → (¬ e149 x) → e67 x → (¬ e127 x) → (¬ e151 x) → (¬ e135 x) → (¬ e165 x) → (¬ e167 x) → False :=
  fun n13 n87 n175 n85 n111 p308 n149 p67 n127 n151 n135 n165 n167 =>
  let p109 : e109 x := Classical.byContradiction fun n109 => c2921 h n109 n13 n87 n85 n111 p308 n149 p67 n127 n151 n135 n165 n167 n175
  let n10 : ¬ e10 x := fun p10 => c2278 h p10 p109 p308
  let n11 : ¬ e11 x := fun p11 => c2307 h p11 p109 p308
  c2773 h n11 n10 n13

theorem c2923 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e87 x) → (¬ e85 x) → e153 x → (¬ e193 x) → (¬ e319 x) → (¬ e197 x) → (¬ e199 x) → (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → (¬ e159 x) → e308 x → (¬ e149 x) → e67 x → (¬ e127 x) → (¬ e163 x) → (¬ e151 x) → (¬ e135 x) → (¬ e165 x) → (¬ e167 x) → (¬ e309 x) → (¬ e175 x) → False :=
  fun n87 n85 p153 n193 n319 n197 n199 n147 n145 n157 n159 p308 n149 p67 n127 n163 n151 n135 n165 n167 n309 n175 =>
  let n111 : ¬ e111 x := fun p111 => c2911 h p111 p308 p67 n163 n165 n167 n175
  let p13 : e13 x := Classical.byContradiction fun n13 => c2922 h n13 n87 n175 n85 n111 p308 n149 p67 n127 n151 n135 n165 n167
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  let p83 : e83 x := Classical.byContradiction fun n83 => c2920 h n292 n81 n83 n87 n85 p153 n193 n319 n197 n199 n147 n145 n157 n159 p308 p67 n163 n165 n167 n309
  c2319 h p13 p83 p308

theorem c2924 {x : ℕ → ℤ} (h : OddEvenBad x) : e87 x → e308 x → False :=
  fun p87 p308 =>
  let n13 : ¬ e13 x := fun p13 => c2321 h p13 p87 p308
  c2841 h p87 n13 p308

theorem c2925 {x : ℕ → ℤ} (h : OddEvenBad x) : e85 x → e308 x → False :=
  fun p85 p308 =>
  let n13 : ¬ e13 x := fun p13 => c2320 h p13 p85 p308
  c2842 h p85 n13 p308

theorem c2926 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → (¬ e319 x) → (¬ e197 x) → (¬ e199 x) → (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → (¬ e159 x) → e308 x → e67 x → (¬ e309 x) → False :=
  fun p155 n319 n197 n199 n147 n145 n157 n159 p308 p67 n309 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n310 : ¬ e310 x := fun p310 => c2241 h p308 p310
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n137 : ¬ e137 x := fun p137 => c589 h p67 p137
  let n185 : ¬ e185 x := fun p185 => c1733 h p155 p185
  let n187 : ¬ e187 x := fun p187 => c1734 h p155 p187
  let n313 : ¬ e313 x := fun p313 => c1741 h p155 p313
  c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320

theorem c2927 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e109 x) → (¬ e99 x) → (¬ e97 x) → (¬ e83 x) → (¬ e81 x) → (¬ e85 x) → (¬ e87 x) → (¬ e111 x) → (¬ e295 x) → (¬ e289 x) → (¬ e288 x) → (¬ e287 x) → (¬ e284 x) → (¬ e283 x) → (¬ e282 x) → (¬ e281 x) → (¬ e161 x) → e67 x → (¬ e163 x) → (¬ e165 x) → (¬ e167 x) → (¬ e175 x) → False :=
  fun n95 n109 n99 n97 n83 n81 n85 n87 n111 n295 n289 n288 n287 n284 n283 n282 n281 n161 p67 n163 n165 n167 n175 =>
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n189 : ¬ e189 x := fun p189 => c598 h p67 p189
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n173 : ¬ e173 x := fun p173 => c594 h p67 p173
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let p290 : e290 x := Classical.byContradiction fun n290 => c67 h n81 n161 n281 n83 n163 n282 n93 n173 n287 n95 n175 n288 n97 n177 n289 n99 n179 n290
  let p296 : e296 x := Classical.byContradiction fun n296 => c69 h n85 n165 n283 n87 n167 n284 n93 n173 n287 n95 n175 n288 n109 n189 n295 n111 n191 n296
  c2193 h p290 p296

theorem c2928 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e319 x) → (¬ e197 x) → (¬ e199 x) → (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → (¬ e159 x) → (¬ e153 x) → e95 x → (¬ e83 x) → (¬ e81 x) → e308 x → (¬ e315 x) → (¬ e316 x) → (¬ e149 x) → e67 x → (¬ e163 x) → (¬ e151 x) → (¬ e309 x) → False :=
  fun n319 n197 n199 n147 n145 n157 n159 n153 p95 n83 n81 p308 n315 n316 n149 p67 n163 n151 n309 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n189 : ¬ e189 x := fun p189 => c598 h p67 p189
  let n317 : ¬ e317 x := fun p317 => c2916 h p317 n319 n197 n199 p308 n147 n145 n157 p67 n309 n159
  let n195 : ¬ e195 x := fun p195 => c2917 h p195 n319 n197 n199 p308 n147 n145 n157 p67 n309 n159
  let n155 : ¬ e155 x := fun p155 => c2926 h p155 n319 n197 n199 n147 n145 n157 n159 p308 p67 n309
  let n193 : ¬ e193 x := fun p193 => c2918 h p193 n319 p95 n81 n83 n197 n199 p308 n147 n145 n157 p67 n163 n309 n159
  c82 h n149 n189 n315 n151 n191 n316 n153 n193 n317 n155 n195 n318 n157 n197 n319 n159 n199 n320

theorem c2929 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e155 x) → e319 x → (¬ e147 x) → (¬ e145 x) → (¬ e153 x) → (¬ e263 x) → (¬ e261 x) → (¬ e103 x) → (¬ e83 x) → (¬ e81 x) → (¬ e115 x) → (¬ e107 x) → e308 x → e67 x → (¬ e127 x) → (¬ e165 x) → (¬ e167 x) → (¬ e303 x) → False :=
  fun n155 p319 n147 n145 n153 n263 n261 n103 n83 n81 n115 n107 p308 p67 n127 n165 n167 n303 =>
  let n317 : ¬ e317 x := fun p317 => c2255 h p317 p319
  let n195 : ¬ e195 x := fun p195 => c2073 h p195 p319
  let n193 : ¬ e193 x := fun p193 => c2062 h p193 p319
  let n183 : ¬ e183 x := fun p183 => c1992 h p183 p319
  let n181 : ¬ e181 x := fun p181 => c1957 h p181 p319
  let n143 : ¬ e143 x := fun p143 => c1583 h p143 p319
  let n141 : ¬ e141 x := fun p141 => c1554 h p141 p319
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let p311 : e311 x := Classical.byContradiction fun n311 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n101 : ¬ e101 x := fun p101 => c946 h p101 p311
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n272 : ¬ e272 x := fun p272 => c2167 h p272 p311
  let n274 : ¬ e274 x := fun p274 => c2168 h p274 p311
  let n278 : ¬ e278 x := fun p278 => c2172 h p278 p311
  let n113 : ¬ e113 x := fun p113 => c2651 h p113 p308 p311
  let n105 : ¬ e105 x := fun p105 => c2643 h p105 p308 p311
  let n273 : ¬ e273 x := fun p273 => c2726 h p273 p308 p311
  let n277 : ¬ e277 x := fun p277 => c2727 h p277 p308 p311
  let p262 : e262 x := Classical.byContradiction fun n262 => c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274
  let p264 : e264 x := Classical.byContradiction fun n264 => c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278
  c2153 h p262 p264

theorem c2930 {x : ℕ → ℤ} (h : OddEvenBad x) : e319 x → (¬ e147 x) → (¬ e145 x) → (¬ e153 x) → (¬ e263 x) → (¬ e261 x) → (¬ e103 x) → (¬ e83 x) → (¬ e81 x) → (¬ e115 x) → (¬ e107 x) → e308 x → e67 x → (¬ e127 x) → (¬ e165 x) → (¬ e167 x) → (¬ e303 x) → False :=
  fun p319 n147 n145 n153 n263 n261 n103 n83 n81 n115 n107 p308 p67 n127 n165 n167 n303 =>
  let n141 : ¬ e141 x := fun p141 => c1554 h p141 p319
  let n183 : ¬ e183 x := fun p183 => c1992 h p183 p319
  let p155 : e155 x := Classical.byContradiction fun n155 => c2929 h n155 p319 n147 n145 n153 n263 n261 n103 n83 n81 n115 n107 p308 p67 n127 n165 n167 n303
  let n187 : ¬ e187 x := fun p187 => c1734 h p155 p187
  c2828 h p155 n183 n187 p308 n141

theorem c2931 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → e197 x → e308 x → False :=
  fun p155 p197 p308 =>
  let n183 : ¬ e183 x := fun p183 => c1973 h p183 p197
  let n141 : ¬ e141 x := fun p141 => c1531 h p141 p197
  let n187 : ¬ e187 x := fun p187 => c1734 h p155 p187
  c2828 h p155 n183 n187 p308 n141

theorem c2932 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → e197 x → (¬ e147 x) → (¬ e145 x) → (¬ e153 x) → (¬ e263 x) → (¬ e261 x) → (¬ e103 x) → (¬ e83 x) → (¬ e81 x) → (¬ e115 x) → (¬ e107 x) → e308 x → e67 x → (¬ e127 x) → False :=
  fun p311 p197 n147 n145 n153 n263 n261 n103 n83 n81 n115 n107 p308 p67 n127 =>
  let n155 : ¬ e155 x := fun p155 => c2931 h p155 p197 p308
  let n143 : ¬ e143 x := fun p143 => c1577 h p143 p197
  let n141 : ¬ e141 x := fun p141 => c1531 h p141 p197
  let n101 : ¬ e101 x := fun p101 => c938 h p101 p197
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n272 : ¬ e272 x := fun p272 => c2167 h p272 p311
  let n274 : ¬ e274 x := fun p274 => c2168 h p274 p311
  let n278 : ¬ e278 x := fun p278 => c2172 h p278 p311
  let n113 : ¬ e113 x := fun p113 => c2651 h p113 p308 p311
  let n105 : ¬ e105 x := fun p105 => c2643 h p105 p308 p311
  let n273 : ¬ e273 x := fun p273 => c2726 h p273 p308 p311
  let n277 : ¬ e277 x := fun p277 => c2727 h p277 p308 p311
  let p262 : e262 x := Classical.byContradiction fun n262 => c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274
  let p264 : e264 x := Classical.byContradiction fun n264 => c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278
  c2153 h p262 p264

theorem c2933 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → (¬ e147 x) → (¬ e145 x) → (¬ e153 x) → (¬ e263 x) → (¬ e261 x) → (¬ e103 x) → (¬ e83 x) → (¬ e81 x) → (¬ e115 x) → (¬ e107 x) → e308 x → (¬ e301 x) → e67 x → (¬ e127 x) → (¬ e163 x) → (¬ e165 x) → (¬ e167 x) → (¬ e303 x) → False :=
  fun p197 n147 n145 n153 n263 n261 n103 n83 n81 n115 n107 p308 n301 p67 n127 n163 n165 n167 n303 =>
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let n141 : ¬ e141 x := fun p141 => c1531 h p141 p197
  let n143 : ¬ e143 x := fun p143 => c1577 h p143 p197
  let n181 : ¬ e181 x := fun p181 => c1941 h p181 p197
  let n183 : ¬ e183 x := fun p183 => c1973 h p183 p197
  let n193 : ¬ e193 x := fun p193 => c2055 h p193 p197
  let n195 : ¬ e195 x := fun p195 => c2065 h p195 p197
  let n155 : ¬ e155 x := fun p155 => c2931 h p155 p197 p308
  let n311 : ¬ e311 x := fun p311 => c2932 h p311 p197 n147 n145 n153 n263 n261 n103 n83 n81 n115 n107 p308 p67 n127
  let p317 : e317 x := Classical.byContradiction fun n317 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n185 : ¬ e185 x := fun p185 => c2008 h p185 p317
  let n313 : ¬ e313 x := fun p313 => c2252 h p313 p317
  let p187 : e187 x := Classical.byContradiction fun n187 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  c2018 h p187 p317

theorem c2934 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → (¬ e159 x) → (¬ e153 x) → e95 x → e13 x → e308 x → (¬ e315 x) → (¬ e316 x) → (¬ e301 x) → (¬ e149 x) → e67 x → (¬ e127 x) → (¬ e163 x) → (¬ e151 x) → (¬ e165 x) → (¬ e167 x) → (¬ e303 x) → (¬ e309 x) → False :=
  fun n147 n145 n157 n159 n153 p95 p13 p308 n315 n316 n301 n149 p67 n127 n163 n151 n165 n167 n303 n309 =>
  let n263 : ¬ e263 x := fun p263 => c2350 h p13 p263 p308
  let n261 : ¬ e261 x := fun p261 => c2349 h p13 p261 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n107 : ¬ e107 x := fun p107 => c2327 h p13 p107 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let n319 : ¬ e319 x := fun p319 => c2930 h p319 n147 n145 n153 n263 n261 n103 n83 n81 n115 n107 p308 p67 n127 n165 n167 n303
  let n197 : ¬ e197 x := fun p197 => c2933 h p197 n147 n145 n153 n263 n261 n103 n83 n81 n115 n107 p308 n301 p67 n127 n163 n165 n167 n303
  let p199 : e199 x := Classical.byContradiction fun n199 => c2928 h n319 n197 n199 n147 n145 n157 n159 n153 p95 n83 n81 p308 n315 n316 n149 p67 n163 n151 n309
  let n181 : ¬ e181 x := fun p181 => c1942 h p181 p199
  let n183 : ¬ e183 x := fun p183 => c1974 h p183 p199
  let n185 : ¬ e185 x := fun p185 => c2005 h p185 p199
  let n187 : ¬ e187 x := fun p187 => c2015 h p187 p199
  let n193 : ¬ e193 x := fun p193 => c2056 h p193 p199
  let n195 : ¬ e195 x := fun p195 => c2066 h p195 p199
  let n311 : ¬ e311 x := fun p311 => c2084 h p199 p311
  let n313 : ¬ e313 x := fun p313 => c2085 h p199 p313
  let n143 : ¬ e143 x := fun p143 => c2683 h p143 p199 p308
  let p141 : e141 x := Classical.byContradiction fun n141 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  let n101 : ¬ e101 x := fun p101 => c928 h p101 p141
  let n291 : ¬ e291 x := fun p291 => c1546 h p141 p291
  let n293 : ¬ e293 x := fun p293 => c1547 h p141 p293
  let n297 : ¬ e297 x := fun p297 => c1548 h p141 p297
  let n292 : ¬ e292 x := fun p292 => c2336 h p13 p141 p292
  let n294 : ¬ e294 x := fun p294 => c2337 h p13 p141 p294
  let n298 : ¬ e298 x := fun p298 => c2338 h p13 p141 p298
  let p105 : e105 x := Classical.byContradiction fun n105 => c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294
  let p113 : e113 x := Classical.byContradiction fun n113 => c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298
  c1018 h p105 p113

theorem c2935 {x : ℕ → ℤ} (h : OddEvenBad x) : e147 x → (¬ e153 x) → e308 x → (¬ e125 x) → (¬ e127 x) → (¬ e165 x) → (¬ e167 x) → (¬ e303 x) → False :=
  fun p147 n153 p308 n125 n127 n165 n167 n303 =>
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n141 : ¬ e141 x := fun p141 => c1511 h p141 p147
  let n143 : ¬ e143 x := fun p143 => c1562 h p143 p147
  let n155 : ¬ e155 x := fun p155 => c1620 h p147 p155
  let n181 : ¬ e181 x := fun p181 => c1623 h p147 p181
  let n183 : ¬ e183 x := fun p183 => c1624 h p147 p183
  let n193 : ¬ e193 x := fun p193 => c1625 h p147 p193
  let n311 : ¬ e311 x := fun p311 => c1628 h p147 p311
  let n317 : ¬ e317 x := fun p317 => c1629 h p147 p317
  let n195 : ¬ e195 x := fun p195 => c2692 h p147 p195 p308
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c2936 {x : ℕ → ℤ} (h : OddEvenBad x) : e95 x → (¬ e147 x) → (¬ e145 x) → (¬ e157 x) → (¬ e159 x) → e308 x → e67 x → (¬ e163 x) → (¬ e165 x) → (¬ e167 x) → (¬ e309 x) → (¬ e175 x) → False :=
  fun p95 n147 n145 n157 n159 p308 p67 n163 n165 n167 n309 n175 =>
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n316 : ¬ e316 x := fun p316 => c2244 h p308 p316
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n151 : ¬ e151 x := fun p151 => c591 h p67 p151
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let n149 : ¬ e149 x := fun p149 => c860 h p95 p149
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let p153 : e153 x := Classical.byContradiction fun n153 => c2934 h n147 n145 n157 n159 n153 p95 p13 p308 n315 n316 n301 n149 p67 n127 n163 n151 n165 n167 n303 n309
  let n141 : ¬ e141 x := fun p141 => c1514 h p141 p153
  let n143 : ¬ e143 x := fun p143 => c1564 h p143 p153
  let n193 : ¬ e193 x := fun p193 => c1699 h p153 p193
  let n197 : ¬ e197 x := fun p197 => c1701 h p153 p197
  let n319 : ¬ e319 x := fun p319 => c1719 h p153 p319
  let n181 : ¬ e181 x := fun p181 => c2697 h p153 p181 p308
  let n185 : ¬ e185 x := fun p185 => c2700 h p153 p185 p308
  let n311 : ¬ e311 x := fun p311 => c2709 h p153 p308 p311
  let p199 : e199 x := Classical.byContradiction fun n199 => c2923 h n87 n85 p153 n193 n319 n197 n199 n147 n145 n157 n159 p308 n149 p67 n127 n163 n151 n135 n165 n167 n309 n175
  let n183 : ¬ e183 x := fun p183 => c1974 h p183 p199
  let n187 : ¬ e187 x := fun p187 => c2015 h p187 p199
  let n313 : ¬ e313 x := fun p313 => c2085 h p199 p313
  c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314

theorem c2937 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → (¬ e95 x) → e308 x → e67 x → (¬ e163 x) → (¬ e165 x) → (¬ e167 x) → (¬ e175 x) → False :=
  fun p13 n95 p308 p67 n163 n165 n167 n175 =>
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n111 : ¬ e111 x := fun p111 => c2911 h p111 p308 p67 n163 n165 n167 n175
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n288 : ¬ e288 x := fun p288 => c2189 h p288 p308
  let n287 : ¬ e287 x := fun p287 => c2184 h p287 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c2179 h p283 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n281 : ¬ e281 x := fun p281 => c2176 h p281 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n81 : ¬ e81 x := fun p81 => c2318 h p13 p81 p308
  let n83 : ¬ e83 x := fun p83 => c2319 h p13 p83 p308
  let n97 : ¬ e97 x := fun p97 => c2324 h p13 p97 p308
  let n99 : ¬ e99 x := fun p99 => c2325 h p13 p99 p308
  let n109 : ¬ e109 x := fun p109 => c2328 h p13 p109 p308
  c2927 h n95 n109 n99 n97 n83 n81 n85 n87 n111 n295 n289 n288 n287 n284 n283 n282 n281 n161 p67 n163 n165 n167 n175

theorem c2941 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → e279 x → e149 x → e67 x → False :=
  fun p239 p279 p149 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n76 : ¬ e76 x := fun p76 => c701 h p76 p279
  let n75 : ¬ e75 x := fun p75 => c691 h p75 p279
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n41 : ¬ e41 x := fun p41 => c253 h p41 p67
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80

theorem c2942 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e117 x) → e271 x → (¬ e157 x) → e149 x → (¬ e147 x) → (¬ e145 x) → e67 x → False :=
  fun n117 p271 n157 p149 n147 n145 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n273 : ¬ e273 x := fun p273 => c2162 h p271 p273
  let n269 : ¬ e269 x := fun p269 => c2161 h p269 p271
  let n231 : ¬ e231 x := fun p231 => c2116 h p231 p271
  let n102 : ¬ e102 x := fun p102 => c959 h p102 p271
  let n280 : ¬ e280 x := fun p280 => c1643 h p149 p280
  let n274 : ¬ e274 x := fun p274 => c1642 h p149 p274
  let n270 : ¬ e270 x := fun p270 => c1640 h p149 p270
  let n240 : ¬ e240 x := fun p240 => c1638 h p149 p240
  let n232 : ¬ e232 x := fun p232 => c1636 h p149 p232
  let n228 : ¬ e228 x := fun p228 => c1634 h p149 p228
  let n220 : ¬ e220 x := fun p220 => c1633 h p149 p220
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n120 : ¬ e120 x := fun p120 => c1175 h p120 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n107 : ¬ e107 x := fun p107 => c1034 h p107 p149
  let n105 : ¬ e105 x := fun p105 => c1020 h p105 p149
  let n104 : ¬ e104 x := fun p104 => c1006 h p104 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n99 : ¬ e99 x := fun p99 => c917 h p99 p149
  let n97 : ¬ e97 x := fun p97 => c907 h p97 p149
  let n96 : ¬ e96 x := fun p96 => c889 h p96 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n137 : ¬ e137 x := fun p137 => c589 h p67 p137
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let n41 : ¬ e41 x := fun p41 => c253 h p41 p67
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let p279 : e279 x := Classical.byContradiction fun n279 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  let n75 : ¬ e75 x := fun p75 => c691 h p75 p279
  let n76 : ¬ e76 x := fun p76 => c701 h p76 p279
  let n239 : ¬ e239 x := fun p239 => c2941 h p239 p279 p149 p67
  let p227 : e227 x := Classical.byContradiction fun n227 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n53 : ¬ e53 x := fun p53 => c438 h p53 p227
  let n207 : ¬ e207 x := fun p207 => c2090 h p207 p227
  let n208 : ¬ e208 x := fun p208 => c2092 h p208 p227
  let n211 : ¬ e211 x := fun p211 => c2095 h p211 p227
  let p77 : e77 x := Classical.byContradiction fun n77 => c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let p94 : e94 x := Classical.byContradiction fun n94 => c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120
  let p212 : e212 x := Classical.byContradiction fun n212 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  c834 h p94 p212

theorem c2943 {x : ℕ → ℤ} (h : OddEvenBad x) : e271 x → (¬ e157 x) → e149 x → (¬ e147 x) → (¬ e145 x) → e67 x → False :=
  fun p271 n157 p149 n147 n145 p67 =>
  let n240 : ¬ e240 x := fun p240 => c1638 h p149 p240
  let n234 : ¬ e234 x := fun p234 => c1637 h p149 p234
  let n232 : ¬ e232 x := fun p232 => c1636 h p149 p232
  let n230 : ¬ e230 x := fun p230 => c1635 h p149 p230
  let n228 : ¬ e228 x := fun p228 => c1634 h p149 p228
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n61 : ¬ e61 x := fun p61 => c532 h p61 p149
  let n58 : ¬ e58 x := fun p58 => c507 h p58 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n49 : ¬ e49 x := fun p49 => c394 h p49 p149
  let n46 : ¬ e46 x := fun p46 => c375 h p46 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n137 : ¬ e137 x := fun p137 => c589 h p67 p137
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let n231 : ¬ e231 x := fun p231 => c2116 h p231 p271
  let p117 : e117 x := Classical.byContradiction fun n117 => c2942 h n117 p271 n157 p149 n147 n145 p67
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n233 : ¬ e233 x := fun p233 => c2656 h p117 p149 p233
  let p227 : e227 x := Classical.byContradiction fun n227 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let p229 : e229 x := Classical.byContradiction fun n229 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  c2106 h p227 p229

theorem c2944 {x : ℕ → ℤ} (h : OddEvenBad x) : e117 x → (¬ e157 x) → e149 x → (¬ e147 x) → (¬ e145 x) → e67 x → False :=
  fun p117 n157 p149 n147 n145 p67 =>
  let n240 : ¬ e240 x := fun p240 => c1638 h p149 p240
  let n234 : ¬ e234 x := fun p234 => c1637 h p149 p234
  let n232 : ¬ e232 x := fun p232 => c1636 h p149 p232
  let n230 : ¬ e230 x := fun p230 => c1635 h p149 p230
  let n228 : ¬ e228 x := fun p228 => c1634 h p149 p228
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n61 : ¬ e61 x := fun p61 => c532 h p61 p149
  let n58 : ¬ e58 x := fun p58 => c507 h p58 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n49 : ¬ e49 x := fun p49 => c394 h p49 p149
  let n46 : ¬ e46 x := fun p46 => c375 h p46 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n137 : ¬ e137 x := fun p137 => c589 h p67 p137
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n231 : ¬ e231 x := fun p231 => c2655 h p117 p149 p231
  let n233 : ¬ e233 x := fun p233 => c2656 h p117 p149 p233
  let p227 : e227 x := Classical.byContradiction fun n227 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let p229 : e229 x := Classical.byContradiction fun n229 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  c2106 h p227 p229

theorem c2945 {x : ℕ → ℤ} (h : OddEvenBad x) : e279 x → e227 x → (¬ e76 x) → (¬ e117 x) → e149 x → e67 x → False :=
  fun p279 p227 n76 n117 p149 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n211 : ¬ e211 x := fun p211 => c2095 h p211 p227
  let n208 : ¬ e208 x := fun p208 => c2092 h p208 p227
  let n207 : ¬ e207 x := fun p207 => c2090 h p207 p227
  let n53 : ¬ e53 x := fun p53 => c438 h p53 p227
  let n220 : ¬ e220 x := fun p220 => c1633 h p149 p220
  let n120 : ¬ e120 x := fun p120 => c1175 h p120 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n104 : ¬ e104 x := fun p104 => c1006 h p104 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n96 : ¬ e96 x := fun p96 => c889 h p96 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let n41 : ¬ e41 x := fun p41 => c253 h p41 p67
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let n75 : ¬ e75 x := fun p75 => c691 h p75 p279
  let n102 : ¬ e102 x := fun p102 => c962 h p102 p279
  let p77 : e77 x := Classical.byContradiction fun n77 => c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let p94 : e94 x := Classical.byContradiction fun n94 => c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120
  let p212 : e212 x := Classical.byContradiction fun n212 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  c834 h p94 p212

theorem c2946 {x : ℕ → ℤ} (h : OddEvenBad x) : e227 x → (¬ e76 x) → (¬ e117 x) → (¬ e271 x) → (¬ e157 x) → e149 x → e67 x → False :=
  fun p227 n76 n117 n271 n157 p149 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n280 : ¬ e280 x := fun p280 => c1643 h p149 p280
  let n272 : ¬ e272 x := fun p272 => c1641 h p149 p272
  let n268 : ¬ e268 x := fun p268 => c1639 h p149 p268
  let n220 : ¬ e220 x := fun p220 => c1633 h p149 p220
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let n41 : ¬ e41 x := fun p41 => c253 h p41 p67
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let n53 : ¬ e53 x := fun p53 => c438 h p53 p227
  let n207 : ¬ e207 x := fun p207 => c2090 h p207 p227
  let n208 : ¬ e208 x := fun p208 => c2092 h p208 p227
  let n211 : ¬ e211 x := fun p211 => c2095 h p211 p227
  let n279 : ¬ e279 x := fun p279 => c2945 h p279 p227 n76 n117 p149 p67
  let p267 : e267 x := Classical.byContradiction fun n267 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let n212 : ¬ e212 x := fun p212 => c2099 h p212 p267
  let p219 : e219 x := Classical.byContradiction fun n219 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  let n75 : ¬ e75 x := fun p75 => c688 h p75 p219
  let n77 : ¬ e77 x := fun p77 => c706 h p77 p219
  c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80

theorem c2947 {x : ℕ → ℤ} (h : OddEvenBad x) : e231 x → (¬ e76 x) → (¬ e117 x) → (¬ e271 x) → (¬ e157 x) → e149 x → e67 x → False :=
  fun p231 n76 n117 n271 n157 p149 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n280 : ¬ e280 x := fun p280 => c1643 h p149 p280
  let n272 : ¬ e272 x := fun p272 => c1641 h p149 p272
  let n268 : ¬ e268 x := fun p268 => c1639 h p149 p268
  let n220 : ¬ e220 x := fun p220 => c1633 h p149 p220
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n120 : ¬ e120 x := fun p120 => c1175 h p120 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n104 : ¬ e104 x := fun p104 => c1006 h p104 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n96 : ¬ e96 x := fun p96 => c889 h p96 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let n41 : ¬ e41 x := fun p41 => c253 h p41 p67
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let n53 : ¬ e53 x := fun p53 => c439 h p53 p231
  let n267 : ¬ e267 x := fun p267 => c2115 h p231 p267
  let p279 : e279 x := Classical.byContradiction fun n279 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let n75 : ¬ e75 x := fun p75 => c691 h p75 p279
  let n102 : ¬ e102 x := fun p102 => c962 h p102 p279
  let p77 : e77 x := Classical.byContradiction fun n77 => c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80
  let n118 : ¬ e118 x := fun p118 => c704 h p77 p118
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let p94 : e94 x := Classical.byContradiction fun n94 => c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n208 : ¬ e208 x := fun p208 => c833 h p94 p208
  let n212 : ¬ e212 x := fun p212 => c834 h p94 p212
  let n211 : ¬ e211 x := fun p211 => c2604 h p77 p94 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c2948 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e117 x) → (¬ e271 x) → (¬ e157 x) → e149 x → e67 x → False :=
  fun n76 n117 n271 n157 p149 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n240 : ¬ e240 x := fun p240 => c1638 h p149 p240
  let n232 : ¬ e232 x := fun p232 => c1636 h p149 p232
  let n228 : ¬ e228 x := fun p228 => c1634 h p149 p228
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n41 : ¬ e41 x := fun p41 => c253 h p41 p67
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let n227 : ¬ e227 x := fun p227 => c2946 h p227 n76 n117 n271 n157 p149 p67
  let n231 : ¬ e231 x := fun p231 => c2947 h p231 n76 n117 n271 n157 p149 p67
  let p239 : e239 x := Classical.byContradiction fun n239 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80

theorem c2949 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → e149 x → (¬ e147 x) → (¬ e145 x) → e67 x → False :=
  fun n157 p149 n147 n145 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n280 : ¬ e280 x := fun p280 => c1643 h p149 p280
  let n272 : ¬ e272 x := fun p272 => c1641 h p149 p272
  let n268 : ¬ e268 x := fun p268 => c1639 h p149 p268
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n120 : ¬ e120 x := fun p120 => c1175 h p120 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n104 : ¬ e104 x := fun p104 => c1006 h p104 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n96 : ¬ e96 x := fun p96 => c889 h p96 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let n271 : ¬ e271 x := fun p271 => c2943 h p271 n157 p149 n147 n145 p67
  let n117 : ¬ e117 x := fun p117 => c2944 h p117 n157 p149 n147 n145 p67
  let p76 : e76 x := Classical.byContradiction fun n76 => c2948 h n76 n117 n271 n157 p149 p67
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let n102 : ¬ e102 x := fun p102 => c2571 h p76 p102 p149
  let p94 : e94 x := Classical.byContradiction fun n94 => c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120
  let p267 : e267 x := Classical.byContradiction fun n267 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  c836 h p94 p267

theorem c2950 {x : ℕ → ℤ} (h : OddEvenBad x) : e118 x → (¬ e76 x) → (¬ e75 x) → (¬ e80 x) → (¬ e79 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e44 x) → (¬ e43 x) → (¬ e42 x) → (¬ e39 x) → e67 x → False :=
  fun p118 n76 n75 n80 n79 n78 n56 n55 n54 n52 n44 n43 n42 n39 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n41 : ¬ e41 x := fun p41 => c253 h p41 p67
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let n53 : ¬ e53 x := fun p53 => c436 h p53 p118
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80

theorem c2951 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → (¬ e212 x) → (¬ e117 x) → (¬ e76 x) → (¬ e75 x) → (¬ e220 x) → (¬ e119 x) → (¬ e103 x) → (¬ e101 x) → (¬ e95 x) → (¬ e80 x) → (¬ e79 x) → (¬ e78 x) → (¬ e56 x) → (¬ e55 x) → (¬ e54 x) → (¬ e52 x) → (¬ e44 x) → (¬ e43 x) → (¬ e42 x) → (¬ e39 x) → e67 x → False :=
  fun p94 n212 n117 n76 n75 n220 n119 n103 n101 n95 n80 n79 n78 n56 n55 n54 n52 n44 n43 n42 n39 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let n41 : ¬ e41 x := fun p41 => c253 h p41 p67
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let n53 : ¬ e53 x := fun p53 => c434 h p53 p94
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n208 : ¬ e208 x := fun p208 => c833 h p94 p208
  let p77 : e77 x := Classical.byContradiction fun n77 => c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n211 : ¬ e211 x := fun p211 => c2604 h p77 p94 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c2952 {x : ℕ → ℤ} (h : OddEvenBad x) : e149 x → (¬ e147 x) → (¬ e145 x) → e67 x → False :=
  fun p149 n147 n145 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n63 : ¬ e63 x := fun p63 => c546 h p63 p149
  let n66 : ¬ e66 x := fun p66 => c573 h p66 p149
  let n69 : ¬ e69 x := fun p69 => c614 h p69 p149
  let n72 : ¬ e72 x := fun p72 => c649 h p72 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n96 : ¬ e96 x := fun p96 => c889 h p96 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n104 : ¬ e104 x := fun p104 => c1006 h p104 p149
  let n109 : ¬ e109 x := fun p109 => c1043 h p109 p149
  let n111 : ¬ e111 x := fun p111 => c1056 h p111 p149
  let n112 : ¬ e112 x := fun p112 => c1081 h p112 p149
  let n113 : ¬ e113 x := fun p113 => c1088 h p113 p149
  let n115 : ¬ e115 x := fun p115 => c1119 h p115 p149
  let n116 : ¬ e116 x := fun p116 => c1132 h p116 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n120 : ¬ e120 x := fun p120 => c1175 h p120 p149
  let n220 : ¬ e220 x := fun p220 => c1633 h p149 p220
  let p157 : e157 x := Classical.byContradiction fun n157 => c2949 h n157 p149 n147 n145 p67
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n118 : ¬ e118 x := fun p118 => c2950 h p118 n76 n75 n80 n79 n78 n56 n55 n54 n52 n44 n43 n42 n39 p67
  let n94 : ¬ e94 x := fun p94 => c2951 h p94 n212 n117 n76 n75 n220 n119 n103 n101 n95 n80 n79 n78 n56 n55 n54 n52 n44 n43 n42 n39 p67
  let p102 : e102 x := Classical.byContradiction fun n102 => c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120
  let n110 : ¬ e110 x := fun p110 => c950 h p102 p110
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c2953 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → (¬ e111 x) → (¬ e95 x) → (¬ e149 x) → e67 x → False :=
  fun p308 n111 n95 n149 p67 =>
  let n175 : ¬ e175 x := fun p175 => c595 h p67 p175
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n151 : ¬ e151 x := fun p151 => c591 h p67 p151
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n13 : ¬ e13 x := fun p13 => c2937 h p13 n95 p308 p67 n163 n165 n167 n175
  c2922 h n13 n87 n175 n85 n111 p308 n149 p67 n127 n151 n135 n165 n167

theorem c2954 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e301 x) → (¬ e161 x) → (¬ e163 x) → (¬ e308 x) → (¬ e315 x) → (¬ e149 x) → e67 x → False :=
  fun n301 n161 n163 n308 n315 n149 p67 =>
  let n309 : ¬ e309 x := fun p309 => c602 h p67 p309
  let n307 : ¬ e307 x := fun p307 => c601 h p67 p307
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n175 : ¬ e175 x := fun p175 => c595 h p67 p175
  let n173 : ¬ e173 x := fun p173 => c594 h p67 p173
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n151 : ¬ e151 x := fun p151 => c591 h p67 p151
  let n139 : ¬ e139 x := fun p139 => c590 h p67 p139
  let n137 : ¬ e137 x := fun p137 => c589 h p67 p137
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let p316 : e316 x := Classical.byContradiction fun n316 => c2910 h n308 n315 n316 n301 n149 p67 n127 n163 n151 n135 n165 n167 n303 n309 n175
  let n302 : ¬ e302 x := fun p302 => c2218 h p302 p316
  let n310 : ¬ e310 x := fun p310 => c2249 h p310 p316
  c75 h n121 n161 n301 n123 n163 n302 n133 n173 n307 n135 n175 n308 n137 n177 n309 n139 n179 n310

theorem c2955 {x : ℕ → ℤ} (h : OddEvenBad x) : e301 x → (¬ e308 x) → (¬ e315 x) → (¬ e149 x) → e67 x → False :=
  fun p301 n308 n315 n149 p67 =>
  let n307 : ¬ e307 x := fun p307 => c601 h p67 p307
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n189 : ¬ e189 x := fun p189 => c598 h p67 p189
  let n175 : ¬ e175 x := fun p175 => c595 h p67 p175
  let n173 : ¬ e173 x := fun p173 => c594 h p67 p173
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n151 : ¬ e151 x := fun p151 => c591 h p67 p151
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n304 : ¬ e304 x := fun p304 => c2208 h p301 p304
  let n316 : ¬ e316 x := fun p316 => c2210 h p301 p316
  c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316

theorem c2956 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e301 x) → (¬ e315 x) → (¬ e175 x) → (¬ e308 x) → (¬ e149 x) → e67 x → (¬ e127 x) → (¬ e163 x) → (¬ e151 x) → (¬ e135 x) → (¬ e165 x) → (¬ e167 x) → (¬ e303 x) → (¬ e309 x) → False :=
  fun n301 n315 n175 n308 n149 p67 n127 n163 n151 n135 n165 n167 n303 n309 =>
  let p316 : e316 x := Classical.byContradiction fun n316 => c2910 h n308 n315 n316 n301 n149 p67 n127 n163 n151 n135 n165 n167 n303 n309 n175
  let p161 : e161 x := Classical.byContradiction fun n161 => c2954 h n301 n161 n163 n308 n315 n149 p67
  c1788 h p161 p316

theorem c2957 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e315 x) → (¬ e163 x) → (¬ e308 x) → (¬ e149 x) → e67 x → False :=
  fun n315 n163 n308 n149 p67 =>
  let n309 : ¬ e309 x := fun p309 => c602 h p67 p309
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n175 : ¬ e175 x := fun p175 => c595 h p67 p175
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n151 : ¬ e151 x := fun p151 => c591 h p67 p151
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n301 : ¬ e301 x := fun p301 => c2955 h p301 n308 n315 n149 p67
  c2956 h n301 n315 n175 n308 n149 p67 n127 n163 n151 n135 n165 n167 n303 n309

theorem c2958 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e315 x → (¬ e95 x) → e67 x → False :=
  fun p157 p315 n95 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n120 : ¬ e120 x := fun p120 => c1190 h p120 p315
  let n119 : ¬ e119 x := fun p119 => c1167 h p119 p315
  let n103 : ¬ e103 x := fun p103 => c992 h p103 p315
  let n102 : ¬ e102 x := fun p102 => c966 h p102 p315
  let n101 : ¬ e101 x := fun p101 => c948 h p101 p315
  let n96 : ¬ e96 x := fun p96 => c904 h p96 p315
  let n94 : ¬ e94 x := fun p94 => c843 h p94 p315
  let n79 : ¬ e79 x := fun p79 => c744 h p79 p315
  let n78 : ¬ e78 x := fun p78 => c722 h p78 p315
  let n55 : ¬ e55 x := fun p55 => c480 h p55 p315
  let n52 : ¬ e52 x := fun p52 => c433 h p52 p315
  let n44 : ¬ e44 x := fun p44 => c360 h p44 p315
  let n43 : ¬ e43 x := fun p43 => c329 h p43 p315
  let n42 : ¬ e42 x := fun p42 => c301 h p42 p315
  let n39 : ¬ e39 x := fun p39 => c210 h p39 p315
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let n54 : ¬ e54 x := fun p54 => c454 h p54 p157
  let n56 : ¬ e56 x := fun p56 => c488 h p56 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n80 : ¬ e80 x := fun p80 => c752 h p80 p157
  let n104 : ¬ e104 x := fun p104 => c1008 h p104 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let p118 : e118 x := Classical.byContradiction fun n118 => c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120
  c2950 h p118 n76 n75 n80 n79 n78 n56 n55 n54 n52 n44 n43 n42 n39 p67

theorem c2959 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e157 x) → (¬ e240 x) → (¬ e232 x) → (¬ e231 x) → (¬ e228 x) → (¬ e227 x) → (¬ e159 x) → (¬ e143 x) → (¬ e141 x) → (¬ e79 x) → (¬ e78 x) → (¬ e55 x) → (¬ e52 x) → (¬ e44 x) → (¬ e43 x) → (¬ e42 x) → (¬ e39 x) → e67 x → False :=
  fun n76 n157 n240 n232 n231 n228 n227 n159 n143 n141 n79 n78 n55 n52 n44 n43 n42 n39 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n41 : ¬ e41 x := fun p41 => c253 h p41 p67
  let n40 : ¬ e40 x := fun p40 => c219 h p40 p67
  let p239 : e239 x := Classical.byContradiction fun n239 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n53 : ¬ e53 x := fun p53 => c441 h p53 p239
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n56 : ¬ e56 x := fun p56 => c491 h p56 p239
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  let n77 : ¬ e77 x := fun p77 => c707 h p77 p239
  let n80 : ¬ e80 x := fun p80 => c755 h p80 p239
  c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80

theorem c2960 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → (¬ e95 x) → e67 x → False :=
  fun p315 n95 p67 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n93 : ¬ e93 x := fun p93 => c582 h p67 p93
  let n39 : ¬ e39 x := fun p39 => c210 h p39 p315
  let n42 : ¬ e42 x := fun p42 => c301 h p42 p315
  let n43 : ¬ e43 x := fun p43 => c329 h p43 p315
  let n44 : ¬ e44 x := fun p44 => c360 h p44 p315
  let n52 : ¬ e52 x := fun p52 => c433 h p52 p315
  let n55 : ¬ e55 x := fun p55 => c480 h p55 p315
  let n78 : ¬ e78 x := fun p78 => c722 h p78 p315
  let n79 : ¬ e79 x := fun p79 => c744 h p79 p315
  let n94 : ¬ e94 x := fun p94 => c843 h p94 p315
  let n96 : ¬ e96 x := fun p96 => c904 h p96 p315
  let n101 : ¬ e101 x := fun p101 => c948 h p101 p315
  let n102 : ¬ e102 x := fun p102 => c966 h p102 p315
  let n103 : ¬ e103 x := fun p103 => c992 h p103 p315
  let n119 : ¬ e119 x := fun p119 => c1167 h p119 p315
  let n120 : ¬ e120 x := fun p120 => c1190 h p120 p315
  let n141 : ¬ e141 x := fun p141 => c1552 h p141 p315
  let n143 : ¬ e143 x := fun p143 => c1581 h p143 p315
  let n159 : ¬ e159 x := fun p159 => c1773 h p159 p315
  let n160 : ¬ e160 x := fun p160 => c1784 h p160 p315
  let n227 : ¬ e227 x := fun p227 => c2107 h p227 p315
  let n228 : ¬ e228 x := fun p228 => c2109 h p228 p315
  let n231 : ¬ e231 x := fun p231 => c2117 h p231 p315
  let n232 : ¬ e232 x := fun p232 => c2119 h p232 p315
  let n240 : ¬ e240 x := fun p240 => c2140 h p240 p315
  let n157 : ¬ e157 x := fun p157 => c2958 h p157 p315 n95 p67
  let p76 : e76 x := Classical.byContradiction fun n76 => c2959 h n76 n157 n240 n232 n231 n228 n227 n159 n143 n141 n79 n78 n55 n52 n44 n43 n42 n39 p67
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n158 : ¬ e158 x := fun p158 => c698 h p76 p158
  let p104 : e104 x := Classical.byContradiction fun n104 => c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120
  let n134 : ¬ e134 x := fun p134 => c999 h p104 p134
  let n136 : ¬ e136 x := fun p136 => c1001 h p104 p136
  let n142 : ¬ e142 x := fun p142 => c1004 h p104 p142
  let n144 : ¬ e144 x := fun p144 => c1005 h p104 p144
  c24 h n39 n133 n134 n42 n135 n136 n51 n141 n142 n54 n143 n144 n75 n157 n158 n78 n159 n160

theorem c2961 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e308 x) → (¬ e315 x) → (¬ e149 x) → e67 x → False :=
  fun n308 n315 n149 p67 =>
  let n307 : ¬ e307 x := fun p307 => c601 h p67 p307
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n189 : ¬ e189 x := fun p189 => c598 h p67 p189
  let n175 : ¬ e175 x := fun p175 => c595 h p67 p175
  let n173 : ¬ e173 x := fun p173 => c594 h p67 p173
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n151 : ¬ e151 x := fun p151 => c591 h p67 p151
  let n135 : ¬ e135 x := fun p135 => c588 h p67 p135
  let n133 : ¬ e133 x := fun p133 => c587 h p67 p133
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let p163 : e163 x := Classical.byContradiction fun n163 => c2957 h n315 n163 n308 n149 p67
  let n304 : ¬ e304 x := fun p304 => c1791 h p163 p304
  let n316 : ¬ e316 x := fun p316 => c1793 h p163 p316
  c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316

theorem c2962 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e95 x) → (¬ e149 x) → e67 x → False :=
  fun n95 n149 p67 =>
  let n175 : ¬ e175 x := fun p175 => c595 h p67 p175
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n315 : ¬ e315 x := fun p315 => c2960 h p315 n95 p67
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n111 : ¬ e111 x := fun p111 => c2911 h p111 p308 p67 n163 n165 n167 n175
  c2953 h p308 n111 n95 n149 p67

theorem c2965 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → (¬ e159 x) → (¬ e157 x) → (¬ e149 x) → e67 x → False :=
  fun p153 n159 n157 n149 p67 =>
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n309 : ¬ e309 x := fun p309 => c602 h p67 p309
  let n175 : ¬ e175 x := fun p175 => c595 h p67 p175
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  c2936 h p95 n147 n145 n157 n159 p308 p67 n163 n165 n167 n309 n175

theorem c2968 {x : ℕ → ℤ} (h : OddEvenBad x) : e187 x → (¬ e183 x) → e101 x → (¬ e181 x) → (¬ e143 x) → (¬ e141 x) → e308 x → e67 x → False :=
  fun p187 n183 p101 n181 n143 n141 p308 p67 =>
  let n311 : ¬ e311 x := fun p311 => c946 h p101 p311
  let n193 : ¬ e193 x := fun p193 => c937 h p101 p193
  let n153 : ¬ e153 x := fun p153 => c931 h p101 p153
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n155 : ¬ e155 x := fun p155 => c1734 h p155 p187
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n317 : ¬ e317 x := fun p317 => c2018 h p187 p317
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c2969 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → e101 x → (¬ e181 x) → (¬ e143 x) → (¬ e141 x) → e308 x → e67 x → False :=
  fun n183 p101 n181 n143 n141 p308 p67 =>
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n153 : ¬ e153 x := fun p153 => c931 h p101 p153
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n313 : ¬ e313 x := fun p313 => c947 h p101 p313
  let n311 : ¬ e311 x := fun p311 => c946 h p101 p311
  let n193 : ¬ e193 x := fun p193 => c937 h p101 p193
  let n145 : ¬ e145 x := fun p145 => c929 h p101 p145
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let n187 : ¬ e187 x := fun p187 => c2968 h p187 n183 p101 n181 n143 n141 p308 p67
  let p185 : e185 x := Classical.byContradiction fun n185 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  let n155 : ¬ e155 x := fun p155 => c2791 h p155 n187 n183 n121 n123 p308 n141
  let n195 : ¬ e195 x := fun p195 => c2004 h p185 p195
  let n317 : ¬ e317 x := fun p317 => c2008 h p185 p317
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c2971 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e311 x) → (¬ e153 x) → (¬ e187 x) → (¬ e185 x) → (¬ e105 x) → (¬ e181 x) → (¬ e143 x) → (¬ e141 x) → (¬ e183 x) → (¬ e149 x) → e67 x → False :=
  fun n311 n153 n187 n185 n105 n181 n143 n141 n183 n149 p67 =>
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n155 : ¬ e155 x := fun p155 => c2791 h p155 n187 n183 n121 n123 p308 n141
  let n101 : ¬ e101 x := fun p101 => c2969 h n183 p101 n181 n143 n141 p308 p67
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n281 : ¬ e281 x := fun p281 => c874 h p95 p281
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  let n81 : ¬ e81 x := fun p81 => c760 h p81 p95
  let p313 : e313 x := Classical.byContradiction fun n313 => c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141
  let n195 : ¬ e195 x := fun p195 => c2072 h p195 p313
  let n291 : ¬ e291 x := fun p291 => c2196 h p291 p313
  let n293 : ¬ e293 x := fun p293 => c2201 h p293 p313
  let n294 : ¬ e294 x := fun p294 => c2203 h p294 p313
  let n317 : ¬ e317 x := fun p317 => c2252 h p313 p317
  let p292 : e292 x := Classical.byContradiction fun n292 => c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294
  let p193 : e193 x := Classical.byContradiction fun n193 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  c2058 h p193 p292

theorem c2972 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e153 x) → (¬ e187 x) → (¬ e185 x) → (¬ e105 x) → (¬ e181 x) → (¬ e143 x) → (¬ e141 x) → (¬ e183 x) → (¬ e149 x) → e67 x → False :=
  fun n153 n187 n185 n105 n181 n143 n141 n183 n149 p67 =>
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n155 : ¬ e155 x := fun p155 => c2791 h p155 n187 n183 n121 n123 p308 n141
  let n101 : ¬ e101 x := fun p101 => c2969 h n183 p101 n181 n143 n141 p308 p67
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n263 : ¬ e263 x := fun p263 => c2350 h p13 p263 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n261 : ¬ e261 x := fun p261 => c873 h p95 p261
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n87 : ¬ e87 x := fun p87 => c773 h p87 p95
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  let n81 : ¬ e81 x := fun p81 => c760 h p81 p95
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let p311 : e311 x := Classical.byContradiction fun n311 => c2971 h n311 n153 n187 n185 n105 n181 n143 n141 n183 n149 p67
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n272 : ¬ e272 x := fun p272 => c2167 h p272 p311
  let n274 : ¬ e274 x := fun p274 => c2168 h p274 p311
  let n278 : ¬ e278 x := fun p278 => c2172 h p278 p311
  let n113 : ¬ e113 x := fun p113 => c2651 h p113 p308 p311
  let n145 : ¬ e145 x := fun p145 => c2691 h p145 p308 p311
  let n273 : ¬ e273 x := fun p273 => c2726 h p273 p308 p311
  let n277 : ¬ e277 x := fun p277 => c2727 h p277 p308 p311
  let p264 : e264 x := Classical.byContradiction fun n264 => c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278
  let p262 : e262 x := Classical.byContradiction fun n262 => c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274
  c2153 h p262 p264

theorem c2973 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e187 x) → (¬ e185 x) → (¬ e105 x) → (¬ e181 x) → (¬ e143 x) → (¬ e141 x) → (¬ e183 x) → (¬ e149 x) → e67 x → False :=
  fun n187 n185 n105 n181 n143 n141 n183 n149 p67 =>
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n101 : ¬ e101 x := fun p101 => c2969 h n183 p101 n181 n143 n141 p308 p67
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n281 : ¬ e281 x := fun p281 => c874 h p95 p281
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  let n81 : ¬ e81 x := fun p81 => c760 h p81 p95
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let p153 : e153 x := Classical.byContradiction fun n153 => c2972 h n153 n187 n185 n105 n181 n143 n141 n183 n149 p67
  let n145 : ¬ e145 x := fun p145 => c1594 h p145 p153
  let n147 : ¬ e147 x := fun p147 => c1619 h p147 p153
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n311 : ¬ e311 x := fun p311 => c2709 h p153 p308 p311
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  let p313 : e313 x := Classical.byContradiction fun n313 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  let n293 : ¬ e293 x := fun p293 => c2201 h p293 p313
  let n294 : ¬ e294 x := fun p294 => c2203 h p294 p313
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c2974 {x : ℕ → ℤ} (h : OddEvenBad x) : e187 x → (¬ e181 x) → (¬ e143 x) → (¬ e141 x) → (¬ e183 x) → (¬ e149 x) → e67 x → False :=
  fun p187 n181 n143 n141 n183 n149 p67 =>
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n101 : ¬ e101 x := fun p101 => c2969 h n183 p101 n181 n143 n141 p308 p67
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n284 : ¬ e284 x := fun p284 => c2180 h p284 p308
  let n283 : ¬ e283 x := fun p283 => c875 h p95 p283
  let n87 : ¬ e87 x := fun p87 => c773 h p87 p95
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n155 : ¬ e155 x := fun p155 => c1734 h p155 p187
  let n193 : ¬ e193 x := fun p193 => c2012 h p187 p193
  let n195 : ¬ e195 x := fun p195 => c2013 h p187 p195
  let n298 : ¬ e298 x := fun p298 => c2016 h p187 p298
  let n311 : ¬ e311 x := fun p311 => c2017 h p187 p311
  let n317 : ¬ e317 x := fun p317 => c2018 h p187 p317
  let p153 : e153 x := Classical.byContradiction fun n153 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n113 : ¬ e113 x := fun p113 => c1090 h p113 p153
  let n297 : ¬ e297 x := fun p297 => c1716 h p153 p297
  let n291 : ¬ e291 x := fun p291 => c2708 h p153 p291 p308
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  c70 h n85 n165 n283 n87 n167 n284 n101 n181 n291 n103 n183 n292 n113 n193 n297 n115 n195 n298

theorem c2975 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e105 x) → (¬ e181 x) → (¬ e143 x) → (¬ e141 x) → (¬ e183 x) → (¬ e149 x) → e67 x → False :=
  fun n105 n181 n143 n141 n183 n149 p67 =>
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n187 : ¬ e187 x := fun p187 => c2974 h p187 n181 n143 n141 n183 n149 p67
  let n155 : ¬ e155 x := fun p155 => c2791 h p155 n187 n183 n121 n123 p308 n141
  let n101 : ¬ e101 x := fun p101 => c2969 h n183 p101 n181 n143 n141 p308 p67
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n263 : ¬ e263 x := fun p263 => c2350 h p13 p263 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n261 : ¬ e261 x := fun p261 => c873 h p95 p261
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n87 : ¬ e87 x := fun p87 => c773 h p87 p95
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  let n81 : ¬ e81 x := fun p81 => c760 h p81 p95
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let p185 : e185 x := Classical.byContradiction fun n185 => c2973 h n187 n185 n105 n181 n143 n141 n183 n149 p67
  let n145 : ¬ e145 x := fun p145 => c1598 h p145 p185
  let n193 : ¬ e193 x := fun p193 => c2003 h p185 p193
  let n195 : ¬ e195 x := fun p195 => c2004 h p185 p195
  let n317 : ¬ e317 x := fun p317 => c2008 h p185 p317
  let n153 : ¬ e153 x := fun p153 => c2700 h p153 p185 p308
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let p311 : e311 x := Classical.byContradiction fun n311 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n272 : ¬ e272 x := fun p272 => c2167 h p272 p311
  let n274 : ¬ e274 x := fun p274 => c2168 h p274 p311
  let n278 : ¬ e278 x := fun p278 => c2172 h p278 p311
  let n113 : ¬ e113 x := fun p113 => c2651 h p113 p308 p311
  let n273 : ¬ e273 x := fun p273 => c2726 h p273 p308 p311
  let n277 : ¬ e277 x := fun p277 => c2727 h p277 p308 p311
  let p262 : e262 x := Classical.byContradiction fun n262 => c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274
  let p264 : e264 x := Classical.byContradiction fun n264 => c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278
  c2153 h p262 p264

theorem c2977 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → (¬ e157 x) → (¬ e149 x) → e67 x → False :=
  fun p143 n157 n149 p67 =>
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n309 : ¬ e309 x := fun p309 => c602 h p67 p309
  let n175 : ¬ e175 x := fun p175 => c595 h p67 p175
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n145 : ¬ e145 x := fun p145 => c1561 h p143 p145
  let n147 : ¬ e147 x := fun p147 => c1562 h p143 p147
  let n159 : ¬ e159 x := fun p159 => c1568 h p143 p159
  c2936 h p95 n147 n145 n157 n159 p308 p67 n163 n165 n167 n309 n175

theorem c2978 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → (¬ e157 x) → (¬ e149 x) → e67 x → False :=
  fun p141 n157 n149 p67 =>
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n309 : ¬ e309 x := fun p309 => c602 h p67 p309
  let n175 : ¬ e175 x := fun p175 => c595 h p67 p175
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n145 : ¬ e145 x := fun p145 => c1509 h p141 p145
  let n147 : ¬ e147 x := fun p147 => c1511 h p141 p147
  let n159 : ¬ e159 x := fun p159 => c1519 h p141 p159
  c2936 h p95 n147 n145 n157 n159 p308 p67 n163 n165 n167 n309 n175

theorem c2979 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e159 x) → (¬ e157 x) → (¬ e149 x) → e67 x → False :=
  fun n159 n157 n149 p67 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  let n141 : ¬ e141 x := fun p141 => c2978 h p141 n157 n149 p67
  let n143 : ¬ e143 x := fun p143 => c2977 h p143 n157 n149 p67
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n316 : ¬ e316 x := fun p316 => c2244 h p308 p316
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n309 : ¬ e309 x := fun p309 => c602 h p67 p309
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n189 : ¬ e189 x := fun p189 => c598 h p67 p189
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n151 : ¬ e151 x := fun p151 => c591 h p67 p151
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n153 : ¬ e153 x := fun p153 => c2965 h p153 n159 n157 n149 p67
  let n147 : ¬ e147 x := fun p147 => c2935 h p147 n153 p308 n125 n127 n165 n167 n303
  let p145 : e145 x := Classical.byContradiction fun n145 => c2934 h n147 n145 n157 n159 n153 p95 p13 p308 n315 n316 n301 n149 p67 n127 n163 n151 n165 n167 n303 n309
  let n105 : ¬ e105 x := fun p105 => c1019 h p105 p145
  let n155 : ¬ e155 x := fun p155 => c1596 h p145 p155
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n197 : ¬ e197 x := fun p197 => c1601 h p145 p197
  let n317 : ¬ e317 x := fun p317 => c1612 h p145 p317
  let n181 : ¬ e181 x := fun p181 => c2685 h p145 p181 p308
  let p183 : e183 x := Classical.byContradiction fun n183 => c2975 h n105 n181 n143 n141 n183 n149 p67
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n319 : ¬ e319 x := fun p319 => c1992 h p183 p319
  c82 h n149 n189 n315 n151 n191 n316 n153 n193 n317 n155 n195 n318 n157 n197 n319 n159 n199 n320

theorem c2980 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → (¬ e157 x) → (¬ e149 x) → e67 x → False :=
  fun p145 n157 n149 p67 =>
  let p159 : e159 x := Classical.byContradiction fun n159 => c2979 h n159 n157 n149 p67
  let n181 : ¬ e181 x := fun p181 => c1767 h p159 p181
  let n141 : ¬ e141 x := fun p141 => c2978 h p141 n157 n149 p67
  let n143 : ¬ e143 x := fun p143 => c2977 h p143 n157 n149 p67
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n119 : ¬ e119 x := fun p119 => c2330 h p13 p119 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n111 : ¬ e111 x := fun p111 => c851 h p95 p111
  let n109 : ¬ e109 x := fun p109 => c849 h p95 p109
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n99 : ¬ e99 x := fun p99 => c846 h p95 p99
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n189 : ¬ e189 x := fun p189 => c598 h p67 p189
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let n105 : ¬ e105 x := fun p105 => c1019 h p105 p145
  let n185 : ¬ e185 x := fun p185 => c1598 h p145 p185
  let n193 : ¬ e193 x := fun p193 => c1600 h p145 p193
  let n197 : ¬ e197 x := fun p197 => c1601 h p145 p197
  let n293 : ¬ e293 x := fun p293 => c1610 h p145 p293
  let n294 : ¬ e294 x := fun p294 => c2340 h p13 p145 p294
  let p183 : e183 x := Classical.byContradiction fun n183 => c2975 h n105 n181 n143 n141 n183 n149 p67
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n299 : ¬ e299 x := fun p299 => c1986 h p183 p299
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let n113 : ¬ e113 x := fun p113 => c2647 h p113 p183 p308
  let n117 : ¬ e117 x := fun p117 => c2659 h p117 p183 p308
  let p290 : e290 x := Classical.byContradiction fun n290 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  let p296 : e296 x := Classical.byContradiction fun n296 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  c2193 h p290 p296

theorem c2981 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e105 x) → (¬ e157 x) → (¬ e149 x) → e67 x → False :=
  fun n105 n157 n149 p67 =>
  let p159 : e159 x := Classical.byContradiction fun n159 => c2979 h n159 n157 n149 p67
  let n181 : ¬ e181 x := fun p181 => c1767 h p159 p181
  let n141 : ¬ e141 x := fun p141 => c2978 h p141 n157 n149 p67
  let n143 : ¬ e143 x := fun p143 => c2977 h p143 n157 n149 p67
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n119 : ¬ e119 x := fun p119 => c2330 h p13 p119 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n111 : ¬ e111 x := fun p111 => c851 h p95 p111
  let n109 : ¬ e109 x := fun p109 => c849 h p95 p109
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n99 : ¬ e99 x := fun p99 => c846 h p95 p99
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n189 : ¬ e189 x := fun p189 => c598 h p67 p189
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let p183 : e183 x := Classical.byContradiction fun n183 => c2975 h n105 n181 n143 n141 n183 n149 p67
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
  let n113 : ¬ e113 x := fun p113 => c2647 h p113 p183 p308
  let n117 : ¬ e117 x := fun p117 => c2659 h p117 p183 p308
  let p290 : e290 x := Classical.byContradiction fun n290 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  let p296 : e296 x := Classical.byContradiction fun n296 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  c2193 h p290 p296

theorem c2982 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e157 x) → (¬ e149 x) → e67 x → False :=
  fun n157 n149 p67 =>
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n303 : ¬ e303 x := fun p303 => c600 h p67 p303
  let n167 : ¬ e167 x := fun p167 => c593 h p67 p167
  let n165 : ¬ e165 x := fun p165 => c592 h p67 p165
  let n127 : ¬ e127 x := fun p127 => c586 h p67 p127
  let n125 : ¬ e125 x := fun p125 => c585 h p67 p125
  let n123 : ¬ e123 x := fun p123 => c584 h p67 p123
  let n121 : ¬ e121 x := fun p121 => c583 h p67 p121
  let n143 : ¬ e143 x := fun p143 => c2977 h p143 n157 n149 p67
  let n141 : ¬ e141 x := fun p141 => c2978 h p141 n157 n149 p67
  let p159 : e159 x := Classical.byContradiction fun n159 => c2979 h n159 n157 n149 p67
  let n181 : ¬ e181 x := fun p181 => c1767 h p159 p181
  let n145 : ¬ e145 x := fun p145 => c2980 h p145 n157 n149 p67
  let p105 : e105 x := Classical.byContradiction fun n105 => c2981 h n105 n157 n149 p67
  let n153 : ¬ e153 x := fun p153 => c1021 h p105 p153
  let n193 : ¬ e193 x := fun p193 => c1023 h p105 p193
  let n317 : ¬ e317 x := fun p317 => c1024 h p105 p317
  let n183 : ¬ e183 x := fun p183 => c2641 h p105 p183 p308
  let n311 : ¬ e311 x := fun p311 => c2643 h p105 p308 p311
  let n187 : ¬ e187 x := fun p187 => c2974 h p187 n181 n143 n141 n183 n149 p67
  let n155 : ¬ e155 x := fun p155 => c2791 h p155 n187 n183 n121 n123 p308 n141
  let p195 : e195 x := Classical.byContradiction fun n195 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n185 : ¬ e185 x := fun p185 => c2004 h p185 p195
  let n313 : ¬ e313 x := fun p313 => c2072 h p195 p313
  let p147 : e147 x := Classical.byContradiction fun n147 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  c2935 h p147 n153 p308 n125 n127 n165 n167 n303

theorem c2983 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e149 x) → e67 x → False :=
  fun n149 p67 =>
  let n191 : ¬ e191 x := fun p191 => c599 h p67 p191
  let n189 : ¬ e189 x := fun p189 => c598 h p67 p189
  let n179 : ¬ e179 x := fun p179 => c597 h p67 p179
  let n177 : ¬ e177 x := fun p177 => c596 h p67 p177
  let p95 : e95 x := Classical.byContradiction fun n95 => c2962 h n95 n149 p67
  let n97 : ¬ e97 x := fun p97 => c844 h p95 p97
  let n99 : ¬ e99 x := fun p99 => c846 h p95 p99
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n109 : ¬ e109 x := fun p109 => c849 h p95 p109
  let n111 : ¬ e111 x := fun p111 => c851 h p95 p111
  let n315 : ¬ e315 x := fun p315 => c880 h p95 p315
  let p308 : e308 x := Classical.byContradiction fun n308 => c2961 h n308 n315 n149 p67
  let n289 : ¬ e289 x := fun p289 => c2192 h p289 p308
  let n295 : ¬ e295 x := fun p295 => c2204 h p295 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n119 : ¬ e119 x := fun p119 => c2330 h p13 p119 p308
  let p157 : e157 x := Classical.byContradiction fun n157 => c2982 h n157 n149 p67
  let n105 : ¬ e105 x := fun p105 => c1022 h p105 p157
  let n113 : ¬ e113 x := fun p113 => c1092 h p113 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n141 : ¬ e141 x := fun p141 => c1517 h p141 p157
  let n143 : ¬ e143 x := fun p143 => c1567 h p143 p157
  let n197 : ¬ e197 x := fun p197 => c1751 h p157 p197
  let n299 : ¬ e299 x := fun p299 => c1759 h p157 p299
  let n181 : ¬ e181 x := fun p181 => c2711 h p157 p181 p308
  let n293 : ¬ e293 x := fun p293 => c2626 h p95 p157 p293
  let p183 : e183 x := Classical.byContradiction fun n183 => c2975 h n105 n181 n143 n141 n183 n149 p67
  let n185 : ¬ e185 x := fun p185 => c1967 h p183 p185
  let n187 : ¬ e187 x := fun p187 => c1969 h p183 p187
  let n193 : ¬ e193 x := fun p193 => c1971 h p183 p193
  let n195 : ¬ e195 x := fun p195 => c1972 h p183 p195
  let n199 : ¬ e199 x := fun p199 => c1974 h p183 p199
  let n294 : ¬ e294 x := fun p294 => c1983 h p183 p294
  let n297 : ¬ e297 x := fun p297 => c1984 h p183 p297
  let n298 : ¬ e298 x := fun p298 => c1985 h p183 p298
  let n300 : ¬ e300 x := fun p300 => c1987 h p183 p300
  let p290 : e290 x := Classical.byContradiction fun n290 => c72 h n97 n177 n289 n99 n179 n290 n105 n185 n293 n107 n187 n294 n117 n197 n299 n119 n199 n300
  let p296 : e296 x := Classical.byContradiction fun n296 => c73 h n109 n189 n295 n111 n191 n296 n113 n193 n297 n115 n195 n298 n117 n197 n299 n119 n199 n300
  c2193 h p290 p296

theorem c2984 {x : ℕ → ℤ} (h : OddEvenBad x) : e67 x → False :=
  fun p67 =>
  let p149 : e149 x := Classical.byContradiction fun n149 => c2983 h n149 p67
  let n145 : ¬ e145 x := fun p145 => c1593 h p145 p149
  let n147 : ¬ e147 x := fun p147 => c1618 h p147 p149
  c2952 h p149 n147 n145 p67

theorem c2986 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e308 x → False :=
  fun p191 p308 =>
  let n10 : ¬ e10 x := fun p10 => c2288 h p10 p191 p308
  let n11 : ¬ e11 x := fun p11 => c2314 h p11 p191 p308
  let n13 : ¬ e13 x := fun p13 => c2346 h p13 p191 p308
  c2773 h n11 n10 n13

theorem c2989 {x : ℕ → ℤ} (h : OddEvenBad x) : e118 x → e157 x → e149 x → False :=
  fun p118 p157 p149 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n74 : ¬ e74 x := fun p74 => c682 h p74 p157
  let n73 : ¬ e73 x := fun p73 => c666 h p73 p157
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n72 : ¬ e72 x := fun p72 => c649 h p72 p149
  let n70 : ¬ e70 x := fun p70 => c624 h p70 p149
  let n69 : ¬ e69 x := fun p69 => c614 h p69 p149
  let n66 : ¬ e66 x := fun p66 => c573 h p66 p149
  let n64 : ¬ e64 x := fun p64 => c559 h p64 p149
  let n63 : ¬ e63 x := fun p63 => c546 h p63 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n40 : ¬ e40 x := fun p40 => c232 h p40 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n53 : ¬ e53 x := fun p53 => c436 h p53 p118
  let n71 : ¬ e71 x := fun p71 => c638 h p71 p118
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  let p41 : e41 x := Classical.byContradiction fun n41 => c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let n68 : ¬ e68 x := fun p68 => c254 h p41 p68
  c13 h n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n79 n80

theorem c2990 {x : ℕ → ℤ} (h : OddEvenBad x) : e94 x → e157 x → e149 x → False :=
  fun p94 p157 p149 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n212 : ¬ e212 x := fun p212 => c1753 h p157 p212
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n76 : ¬ e76 x := fun p76 => c697 h p76 p157
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n220 : ¬ e220 x := fun p220 => c1633 h p149 p220
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n93 : ¬ e93 x := fun p93 => c804 h p93 p149
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n40 : ¬ e40 x := fun p40 => c232 h p40 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n41 : ¬ e41 x := fun p41 => c258 h p41 p94
  let n53 : ¬ e53 x := fun p53 => c434 h p53 p94
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n208 : ¬ e208 x := fun p208 => c833 h p94 p208
  let p77 : e77 x := Classical.byContradiction fun n77 => c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80
  let n219 : ¬ e219 x := fun p219 => c706 h p77 p219
  let n211 : ¬ e211 x := fun p211 => c2604 h p77 p94 p211
  c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220

theorem c2991 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e149 x → False :=
  fun p157 p149 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n120 : ¬ e120 x := fun p120 => c1175 h p120 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n116 : ¬ e116 x := fun p116 => c1132 h p116 p149
  let n115 : ¬ e115 x := fun p115 => c1119 h p115 p149
  let n113 : ¬ e113 x := fun p113 => c1088 h p113 p149
  let n112 : ¬ e112 x := fun p112 => c1081 h p112 p149
  let n111 : ¬ e111 x := fun p111 => c1056 h p111 p149
  let n109 : ¬ e109 x := fun p109 => c1043 h p109 p149
  let n104 : ¬ e104 x := fun p104 => c1006 h p104 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n96 : ¬ e96 x := fun p96 => c889 h p96 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n93 : ¬ e93 x := fun p93 => c804 h p93 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n72 : ¬ e72 x := fun p72 => c649 h p72 p149
  let n69 : ¬ e69 x := fun p69 => c614 h p69 p149
  let n66 : ¬ e66 x := fun p66 => c573 h p66 p149
  let n63 : ¬ e63 x := fun p63 => c546 h p63 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n75 : ¬ e75 x := fun p75 => c686 h p75 p157
  let n117 : ¬ e117 x := fun p117 => c1138 h p117 p157
  let n118 : ¬ e118 x := fun p118 => c2989 h p118 p157 p149
  let n94 : ¬ e94 x := fun p94 => c2990 h p94 p157 p149
  let p102 : e102 x := Classical.byContradiction fun n102 => c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120
  let n110 : ¬ e110 x := fun p110 => c950 h p102 p110
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c2992 {x : ℕ → ℤ} (h : OddEvenBad x) : e102 x → (¬ e75 x) → (¬ e117 x) → e149 x → False :=
  fun p102 n75 n117 p149 =>
  let n120 : ¬ e120 x := fun p120 => c1175 h p120 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n116 : ¬ e116 x := fun p116 => c1132 h p116 p149
  let n115 : ¬ e115 x := fun p115 => c1119 h p115 p149
  let n113 : ¬ e113 x := fun p113 => c1088 h p113 p149
  let n112 : ¬ e112 x := fun p112 => c1081 h p112 p149
  let n111 : ¬ e111 x := fun p111 => c1056 h p111 p149
  let n109 : ¬ e109 x := fun p109 => c1043 h p109 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n72 : ¬ e72 x := fun p72 => c649 h p72 p149
  let n69 : ¬ e69 x := fun p69 => c614 h p69 p149
  let n66 : ¬ e66 x := fun p66 => c573 h p66 p149
  let n63 : ¬ e63 x := fun p63 => c546 h p63 p149
  let n110 : ¬ e110 x := fun p110 => c950 h p102 p110
  let n114 : ¬ e114 x := fun p114 => c951 h p102 p114
  let n118 : ¬ e118 x := fun p118 => c952 h p102 p118
  c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120

theorem c2993 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e76 x) → (¬ e118 x) → (¬ e75 x) → (¬ e117 x) → e149 x → False :=
  fun n76 n118 n75 n117 p149 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n113 : ¬ e113 x := fun p113 => c1088 h p113 p149
  let n69 : ¬ e69 x := fun p69 => c614 h p69 p149
  let n116 : ¬ e116 x := fun p116 => c1132 h p116 p149
  let n115 : ¬ e115 x := fun p115 => c1119 h p115 p149
  let n72 : ¬ e72 x := fun p72 => c649 h p72 p149
  let n120 : ¬ e120 x := fun p120 => c1175 h p120 p149
  let n66 : ¬ e66 x := fun p66 => c573 h p66 p149
  let n112 : ¬ e112 x := fun p112 => c1081 h p112 p149
  let n109 : ¬ e109 x := fun p109 => c1043 h p109 p149
  let n111 : ¬ e111 x := fun p111 => c1056 h p111 p149
  let n63 : ¬ e63 x := fun p63 => c546 h p63 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n104 : ¬ e104 x := fun p104 => c1006 h p104 p149
  let n96 : ¬ e96 x := fun p96 => c889 h p96 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let n93 : ¬ e93 x := fun p93 => c804 h p93 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n102 : ¬ e102 x := fun p102 => c2992 h p102 n75 n117 p149
  let p94 : e94 x := Classical.byContradiction fun n94 => c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120
  let n110 : ¬ e110 x := fun p110 => c825 h p94 p110
  let p114 : e114 x := Classical.byContradiction fun n114 => c20 h n63 n109 n110 n66 n111 n112 n69 n113 n114 n72 n115 n116 n75 n117 n118 n78 n119 n120
  let n219 : ¬ e219 x := fun p219 => c1108 h p114 p219
  let n212 : ¬ e212 x := fun p212 => c834 h p94 p212
  let n208 : ¬ e208 x := fun p208 => c833 h p94 p208
  let n207 : ¬ e207 x := fun p207 => c832 h p94 p207
  let n53 : ¬ e53 x := fun p53 => c434 h p53 p94
  let n41 : ¬ e41 x := fun p41 => c258 h p41 p94
  let n220 : ¬ e220 x := fun p220 => c1633 h p149 p220
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n40 : ¬ e40 x := fun p40 => c232 h p40 p149
  let p77 : e77 x := Classical.byContradiction fun n77 => c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80
  let p211 : e211 x := Classical.byContradiction fun n211 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  c2604 h p77 p94 p211

theorem c2994 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e118 x) → (¬ e75 x) → (¬ e117 x) → e149 x → False :=
  fun n118 n75 n117 p149 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n102 : ¬ e102 x := fun p102 => c2992 h p102 n75 n117 p149
  let n157 : ¬ e157 x := fun p157 => c2991 h p157 p149
  let n280 : ¬ e280 x := fun p280 => c1643 h p149 p280
  let n274 : ¬ e274 x := fun p274 => c1642 h p149 p274
  let n272 : ¬ e272 x := fun p272 => c1641 h p149 p272
  let n270 : ¬ e270 x := fun p270 => c1640 h p149 p270
  let n268 : ¬ e268 x := fun p268 => c1639 h p149 p268
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n147 : ¬ e147 x := fun p147 => c1618 h p147 p149
  let n145 : ¬ e145 x := fun p145 => c1593 h p145 p149
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n139 : ¬ e139 x := fun p139 => c1468 h p139 p149
  let n137 : ¬ e137 x := fun p137 => c1445 h p137 p149
  let n135 : ¬ e135 x := fun p135 => c1381 h p135 p149
  let n133 : ¬ e133 x := fun p133 => c1322 h p133 p149
  let n120 : ¬ e120 x := fun p120 => c1175 h p120 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n107 : ¬ e107 x := fun p107 => c1034 h p107 p149
  let n105 : ¬ e105 x := fun p105 => c1020 h p105 p149
  let n104 : ¬ e104 x := fun p104 => c1006 h p104 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n99 : ¬ e99 x := fun p99 => c917 h p99 p149
  let n97 : ¬ e97 x := fun p97 => c907 h p97 p149
  let n96 : ¬ e96 x := fun p96 => c889 h p96 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n93 : ¬ e93 x := fun p93 => c804 h p93 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let p94 : e94 x := Classical.byContradiction fun n94 => c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120
  let n267 : ¬ e267 x := fun p267 => c836 h p94 p267
  let n269 : ¬ e269 x := fun p269 => c837 h p94 p269
  let p76 : e76 x := Classical.byContradiction fun n76 => c2993 h n76 n118 n75 n117 p149
  let n279 : ¬ e279 x := fun p279 => c701 h p76 p279
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let p273 : e273 x := Classical.byContradiction fun n273 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  c2162 h p271 p273

theorem c2995 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e75 x) → (¬ e117 x) → e149 x → False :=
  fun n75 n117 p149 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  let n80 : ¬ e80 x := fun p80 => c749 h p80 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n78 : ¬ e78 x := fun p78 => c714 h p78 p149
  let n72 : ¬ e72 x := fun p72 => c649 h p72 p149
  let n70 : ¬ e70 x := fun p70 => c624 h p70 p149
  let n69 : ¬ e69 x := fun p69 => c614 h p69 p149
  let n66 : ¬ e66 x := fun p66 => c573 h p66 p149
  let n64 : ¬ e64 x := fun p64 => c559 h p64 p149
  let n63 : ¬ e63 x := fun p63 => c546 h p63 p149
  let n56 : ¬ e56 x := fun p56 => c486 h p56 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n54 : ¬ e54 x := fun p54 => c452 h p54 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n44 : ¬ e44 x := fun p44 => c347 h p44 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n42 : ¬ e42 x := fun p42 => c287 h p42 p149
  let n40 : ¬ e40 x := fun p40 => c232 h p40 p149
  let n39 : ¬ e39 x := fun p39 => c194 h p39 p149
  let p118 : e118 x := Classical.byContradiction fun n118 => c2994 h n118 n75 n117 p149
  let n53 : ¬ e53 x := fun p53 => c436 h p53 p118
  let n71 : ¬ e71 x := fun p71 => c638 h p71 p118
  let n76 : ¬ e76 x := fun p76 => c696 h p76 p118
  let n77 : ¬ e77 x := fun p77 => c704 h p77 p118
  let p41 : e41 x := Classical.byContradiction fun n41 => c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80
  let n65 : ¬ e65 x := fun p65 => c251 h p41 p65
  let n68 : ¬ e68 x := fun p68 => c254 h p41 p68
  let n73 : ¬ e73 x := fun p73 => c255 h p41 p73
  let n74 : ¬ e74 x := fun p74 => c256 h p41 p74
  c13 h n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n79 n80

theorem c2996 {x : ℕ → ℤ} (h : OddEvenBad x) : e231 x → (¬ e117 x) → e149 x → False :=
  fun p231 n117 p149 =>
  let p75 : e75 x := Classical.byContradiction fun n75 => c2995 h n75 n117 p149
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n157 : ¬ e157 x := fun p157 => c2991 h p157 p149
  let n280 : ¬ e280 x := fun p280 => c1643 h p149 p280
  let n272 : ¬ e272 x := fun p272 => c1641 h p149 p272
  let n268 : ¬ e268 x := fun p268 => c1639 h p149 p268
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n135 : ¬ e135 x := fun p135 => c1381 h p135 p149
  let n133 : ¬ e133 x := fun p133 => c1322 h p133 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n93 : ¬ e93 x := fun p93 => c804 h p93 p149
  let n267 : ¬ e267 x := fun p267 => c2115 h p231 p267
  let n271 : ¬ e271 x := fun p271 => c2116 h p231 p271
  c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280

theorem c2997 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e117 x) → e149 x → False :=
  fun n117 p149 =>
  let n157 : ¬ e157 x := fun p157 => c2991 h p157 p149
  let n280 : ¬ e280 x := fun p280 => c1643 h p149 p280
  let n274 : ¬ e274 x := fun p274 => c1642 h p149 p274
  let n272 : ¬ e272 x := fun p272 => c1641 h p149 p272
  let n270 : ¬ e270 x := fun p270 => c1640 h p149 p270
  let n268 : ¬ e268 x := fun p268 => c1639 h p149 p268
  let n240 : ¬ e240 x := fun p240 => c1638 h p149 p240
  let n234 : ¬ e234 x := fun p234 => c1637 h p149 p234
  let n232 : ¬ e232 x := fun p232 => c1636 h p149 p232
  let n230 : ¬ e230 x := fun p230 => c1635 h p149 p230
  let n228 : ¬ e228 x := fun p228 => c1634 h p149 p228
  let n220 : ¬ e220 x := fun p220 => c1633 h p149 p220
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n147 : ¬ e147 x := fun p147 => c1618 h p147 p149
  let n145 : ¬ e145 x := fun p145 => c1593 h p145 p149
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n139 : ¬ e139 x := fun p139 => c1468 h p139 p149
  let n137 : ¬ e137 x := fun p137 => c1445 h p137 p149
  let n135 : ¬ e135 x := fun p135 => c1381 h p135 p149
  let n133 : ¬ e133 x := fun p133 => c1322 h p133 p149
  let n119 : ¬ e119 x := fun p119 => c1154 h p119 p149
  let n107 : ¬ e107 x := fun p107 => c1034 h p107 p149
  let n105 : ¬ e105 x := fun p105 => c1020 h p105 p149
  let n103 : ¬ e103 x := fun p103 => c978 h p103 p149
  let n101 : ¬ e101 x := fun p101 => c930 h p101 p149
  let n99 : ¬ e99 x := fun p99 => c917 h p99 p149
  let n97 : ¬ e97 x := fun p97 => c907 h p97 p149
  let n95 : ¬ e95 x := fun p95 => c860 h p95 p149
  let n93 : ¬ e93 x := fun p93 => c804 h p93 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n61 : ¬ e61 x := fun p61 => c532 h p61 p149
  let n58 : ¬ e58 x := fun p58 => c507 h p58 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n49 : ¬ e49 x := fun p49 => c394 h p49 p149
  let n46 : ¬ e46 x := fun p46 => c375 h p46 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n40 : ¬ e40 x := fun p40 => c232 h p40 p149
  let p75 : e75 x := Classical.byContradiction fun n75 => c2995 h n75 n117 p149
  let n76 : ¬ e76 x := fun p76 => c684 h p75 p76
  let n219 : ¬ e219 x := fun p219 => c688 h p75 p219
  let n239 : ¬ e239 x := fun p239 => c689 h p75 p239
  let n279 : ¬ e279 x := fun p279 => c691 h p75 p279
  let n231 : ¬ e231 x := fun p231 => c2996 h p231 n117 p149
  let p227 : e227 x := Classical.byContradiction fun n227 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let n207 : ¬ e207 x := fun p207 => c2090 h p207 p227
  let n208 : ¬ e208 x := fun p208 => c2092 h p208 p227
  let n211 : ¬ e211 x := fun p211 => c2095 h p211 p227
  let n229 : ¬ e229 x := fun p229 => c2106 h p227 p229
  let p212 : e212 x := Classical.byContradiction fun n212 => c38 h n40 n93 n207 n43 n95 n208 n52 n101 n211 n55 n103 n212 n76 n117 n219 n79 n119 n220
  let p233 : e233 x := Classical.byContradiction fun n233 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  let n267 : ¬ e267 x := fun p267 => c2099 h p212 p267
  let n273 : ¬ e273 x := fun p273 => c2121 h p233 p273
  let p271 : e271 x := Classical.byContradiction fun n271 => c62 h n93 n133 n267 n95 n135 n268 n101 n141 n271 n103 n143 n272 n117 n157 n279 n119 n159 n280
  let p269 : e269 x := Classical.byContradiction fun n269 => c64 h n97 n137 n269 n99 n139 n270 n105 n145 n273 n107 n147 n274 n117 n157 n279 n119 n159 n280
  c2161 h p269 p271

theorem c2998 {x : ℕ → ℤ} (h : OddEvenBad x) : e149 x → False :=
  fun p149 =>
  let n40 : ¬ e40 x := fun p40 => c232 h p40 p149
  let n43 : ¬ e43 x := fun p43 => c315 h p43 p149
  let n46 : ¬ e46 x := fun p46 => c375 h p46 p149
  let n49 : ¬ e49 x := fun p49 => c394 h p49 p149
  let n52 : ¬ e52 x := fun p52 => c425 h p52 p149
  let n55 : ¬ e55 x := fun p55 => c471 h p55 p149
  let n58 : ¬ e58 x := fun p58 => c507 h p58 p149
  let n61 : ¬ e61 x := fun p61 => c532 h p61 p149
  let n79 : ¬ e79 x := fun p79 => c731 h p79 p149
  let n133 : ¬ e133 x := fun p133 => c1322 h p133 p149
  let n135 : ¬ e135 x := fun p135 => c1381 h p135 p149
  let n137 : ¬ e137 x := fun p137 => c1445 h p137 p149
  let n139 : ¬ e139 x := fun p139 => c1468 h p139 p149
  let n141 : ¬ e141 x := fun p141 => c1513 h p141 p149
  let n143 : ¬ e143 x := fun p143 => c1563 h p143 p149
  let n145 : ¬ e145 x := fun p145 => c1593 h p145 p149
  let n147 : ¬ e147 x := fun p147 => c1618 h p147 p149
  let n159 : ¬ e159 x := fun p159 => c1632 h p149 p159
  let n228 : ¬ e228 x := fun p228 => c1634 h p149 p228
  let n230 : ¬ e230 x := fun p230 => c1635 h p149 p230
  let n232 : ¬ e232 x := fun p232 => c1636 h p149 p232
  let n234 : ¬ e234 x := fun p234 => c1637 h p149 p234
  let n240 : ¬ e240 x := fun p240 => c1638 h p149 p240
  let n157 : ¬ e157 x := fun p157 => c2991 h p157 p149
  let p117 : e117 x := Classical.byContradiction fun n117 => c2997 h n117 p149
  let n76 : ¬ e76 x := fun p76 => c695 h p76 p117
  let n239 : ¬ e239 x := fun p239 => c1141 h p117 p239
  let n231 : ¬ e231 x := fun p231 => c2655 h p117 p149 p231
  let n233 : ¬ e233 x := fun p233 => c2656 h p117 p149 p233
  let p227 : e227 x := Classical.byContradiction fun n227 => c45 h n40 n133 n227 n43 n135 n228 n52 n141 n231 n55 n143 n232 n76 n157 n239 n79 n159 n240
  let p229 : e229 x := Classical.byContradiction fun n229 => c48 h n46 n137 n229 n49 n139 n230 n58 n145 n233 n61 n147 n234 n76 n157 n239 n79 n159 n240
  c2106 h p227 p229

theorem c2999 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e13 x) → e296 x → e308 x → (¬ e109 x) → (¬ e111 x) → (¬ e127 x) → (¬ e125 x) → (¬ e267 x) → (¬ e268 x) → (¬ e133 x) → (¬ e135 x) → (¬ e93 x) → (¬ e95 x) → False :=
  fun n13 p296 p308 n109 n111 n127 n125 n267 n268 n133 n135 n93 n95 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n87 : ¬ e87 x := fun p87 => c2924 h p87 p308
  let n11 : ¬ e11 x := fun p11 => c2858 h p11 p296 n85 n87 p308
  let n264 : ¬ e264 x := fun p264 => c2724 h p264 p296 p308
  let n276 : ¬ e276 x := fun p276 => c2169 h p276 p296
  let n151 : ¬ e151 x := fun p151 => c2851 h p296 p151 n13 p308
  let p10 : e10 x := Classical.byContradiction fun n10 => c2773 h n11 n10 n13
  let n263 : ¬ e263 x := fun p263 => c2290 h p10 p263 p308
  let n275 : ¬ e275 x := fun p275 => c2292 h p10 p275 p308
  c60 h n85 n125 n263 n87 n127 n264 n93 n133 n267 n95 n135 n268 n109 n149 n275 n111 n151 n276

theorem c3004 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → (¬ e71 x) → (¬ e53 x) → e117 x → False :=
  fun p303 n71 n53 p117 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  let n74 : ¬ e74 x := fun p74 => c678 h p74 p117
  let n73 : ¬ e73 x := fun p73 => c655 h p73 p117
  let n72 : ¬ e72 x := fun p72 => c644 h p72 p117
  let n70 : ¬ e70 x := fun p70 => c623 h p70 p117
  let n69 : ¬ e69 x := fun p69 => c613 h p69 p117
  let n56 : ¬ e56 x := fun p56 => c483 h p56 p117
  let n55 : ¬ e55 x := fun p55 => c462 h p55 p117
  let n54 : ¬ e54 x := fun p54 => c446 h p54 p117
  let n52 : ¬ e52 x := fun p52 => c421 h p52 p117
  let n27 : ¬ e27 x := fun p27 => c114 h p27 p303
  let n28 : ¬ e28 x := fun p28 => c126 h p28 p303
  let n29 : ¬ e29 x := fun p29 => c131 h p29 p303
  let n30 : ¬ e30 x := fun p30 => c141 h p30 p303
  let n31 : ¬ e31 x := fun p31 => c152 h p31 p303
  let n32 : ¬ e32 x := fun p32 => c156 h p32 p303
  c9 h n27 n28 n29 n30 n31 n32 n51 n52 n53 n54 n55 n56 n69 n70 n71 n72 n73 n74

theorem c3018 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e21 x) → (¬ e23 x) → (¬ e60 x) → (¬ e22 x) → (¬ e62 x) → (¬ e24 x) → (¬ e25 x) → (¬ e26 x) → (¬ e52 x) → (¬ e53 x) → (¬ e54 x) → (¬ e55 x) → (¬ e56 x) → (¬ e57 x) → (¬ e58 x) → (¬ e59 x) → (¬ e61 x) → False :=
  fun n21 n23 n60 n22 n62 n24 n25 n26 n52 n53 n54 n55 n56 n57 n58 n59 n61 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c7 h n21 n22 n23 n24 n25 n26 n51 n52 n53 n54 n55 n56 n57 n58 n59 n60 n61 n62

theorem c3019 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e29 x) → (¬ e65 x) → (¬ e66 x) → (¬ e68 x) → (¬ e30 x) → (¬ e27 x) → (¬ e31 x) → (¬ e32 x) → (¬ e39 x) → (¬ e40 x) → (¬ e41 x) → (¬ e42 x) → (¬ e43 x) → (¬ e28 x) → (¬ e64 x) → (¬ e63 x) → (¬ e44 x) → False :=
  fun n29 n65 n66 n68 n30 n27 n31 n32 n39 n40 n41 n42 n43 n28 n64 n63 n44 =>
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c8 h n27 n28 n29 n30 n31 n32 n39 n40 n41 n42 n43 n44 n63 n64 n65 n66 n67 n68

theorem c3020 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e29 x) → (¬ e32 x) → (¬ e72 x) → (¬ e74 x) → (¬ e71 x) → (¬ e30 x) → (¬ e31 x) → (¬ e27 x) → (¬ e52 x) → (¬ e28 x) → (¬ e54 x) → (¬ e55 x) → (¬ e56 x) → (¬ e69 x) → (¬ e70 x) → (¬ e53 x) → (¬ e73 x) → False :=
  fun n29 n32 n72 n74 n71 n30 n31 n27 n52 n28 n54 n55 n56 n69 n70 n53 n73 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c9 h n27 n28 n29 n30 n31 n32 n51 n52 n53 n54 n55 n56 n69 n70 n71 n72 n73 n74

theorem c3021 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e77 x) → (¬ e40 x) → (¬ e78 x) → (¬ e42 x) → (¬ e41 x) → (¬ e39 x) → (¬ e54 x) → (¬ e79 x) → (¬ e43 x) → (¬ e53 x) → (¬ e44 x) → (¬ e55 x) → (¬ e80 x) → (¬ e56 x) → (¬ e75 x) → (¬ e76 x) → (¬ e52 x) → False :=
  fun n77 n40 n78 n42 n41 n39 n54 n79 n43 n53 n44 n55 n80 n56 n75 n76 n52 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c10 h n39 n40 n41 n42 n43 n44 n51 n52 n53 n54 n55 n56 n75 n76 n77 n78 n79 n80

theorem c3022 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e38 x) → (¬ e33 x) → (¬ e66 x) → (¬ e68 x) → (¬ e36 x) → (¬ e34 x) → (¬ e35 x) → (¬ e37 x) → (¬ e45 x) → (¬ e46 x) → (¬ e47 x) → (¬ e48 x) → (¬ e49 x) → (¬ e50 x) → (¬ e64 x) → (¬ e63 x) → (¬ e65 x) → False :=
  fun n38 n33 n66 n68 n36 n34 n35 n37 n45 n46 n47 n48 n49 n50 n64 n63 n65 =>
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c11 h n33 n34 n35 n36 n37 n38 n45 n46 n47 n48 n49 n50 n63 n64 n65 n66 n67 n68

theorem c3023 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e65 x) → (¬ e77 x) → (¬ e63 x) → (¬ e64 x) → (¬ e68 x) → (¬ e66 x) → (¬ e70 x) → (¬ e71 x) → (¬ e72 x) → (¬ e73 x) → (¬ e74 x) → (¬ e80 x) → (¬ e76 x) → (¬ e75 x) → (¬ e69 x) → (¬ e78 x) → (¬ e79 x) → False :=
  fun n65 n77 n63 n64 n68 n66 n70 n71 n72 n73 n74 n80 n76 n75 n69 n78 n79 =>
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c13 h n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n79 n80

theorem c3024 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e24 x) → (¬ e84 x) → (¬ e106 x) → (¬ e21 x) → (¬ e81 x) → (¬ e82 x) → (¬ e83 x) → (¬ e108 x) → (¬ e54 x) → (¬ e101 x) → (¬ e102 x) → (¬ e57 x) → (¬ e103 x) → (¬ e104 x) → (¬ e60 x) → (¬ e105 x) → (¬ e107 x) → False :=
  fun n24 n84 n106 n21 n81 n82 n83 n108 n54 n101 n102 n57 n103 n104 n60 n105 n107 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c14 h n21 n81 n82 n24 n83 n84 n51 n101 n102 n54 n103 n104 n57 n105 n106 n60 n107 n108

theorem c3025 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e88 x) → (¬ e114 x) → (¬ e27 x) → (¬ e30 x) → (¬ e86 x) → (¬ e116 x) → (¬ e85 x) → (¬ e87 x) → (¬ e54 x) → (¬ e101 x) → (¬ e102 x) → (¬ e69 x) → (¬ e103 x) → (¬ e104 x) → (¬ e72 x) → (¬ e113 x) → (¬ e115 x) → False :=
  fun n88 n114 n27 n30 n86 n116 n85 n87 n54 n101 n102 n69 n103 n104 n72 n113 n115 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c16 h n27 n85 n86 n30 n87 n88 n51 n101 n102 n54 n103 n104 n69 n113 n114 n72 n115 n116

theorem c3026 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e96 x) → (¬ e104 x) → (¬ e102 x) → (¬ e42 x) → (¬ e95 x) → (¬ e93 x) → (¬ e39 x) → (¬ e118 x) → (¬ e94 x) → (¬ e101 x) → (¬ e120 x) → (¬ e75 x) → (¬ e117 x) → (¬ e103 x) → (¬ e78 x) → (¬ e54 x) → (¬ e119 x) → False :=
  fun n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c17 h n39 n93 n94 n42 n95 n96 n51 n101 n102 n54 n103 n104 n75 n117 n118 n78 n119 n120

theorem c3027 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e21 x) → (¬ e24 x) → (¬ e148 x) → (¬ e146 x) → (¬ e123 x) → (¬ e121 x) → (¬ e122 x) → (¬ e124 x) → (¬ e54 x) → (¬ e141 x) → (¬ e142 x) → (¬ e57 x) → (¬ e143 x) → (¬ e144 x) → (¬ e60 x) → (¬ e145 x) → (¬ e147 x) → False :=
  fun n21 n24 n148 n146 n123 n121 n122 n124 n54 n141 n142 n57 n143 n144 n60 n145 n147 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c21 h n21 n121 n122 n24 n123 n124 n51 n141 n142 n54 n143 n144 n57 n145 n146 n60 n147 n148

theorem c3028 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e128 x) → (¬ e30 x) → (¬ e152 x) → (¬ e150 x) → (¬ e127 x) → (¬ e63 x) → (¬ e39 x) → (¬ e133 x) → (¬ e125 x) → (¬ e42 x) → (¬ e135 x) → (¬ e126 x) → (¬ e27 x) → (¬ e134 x) → (¬ e66 x) → (¬ e151 x) → (¬ e136 x) → False :=
  fun n128 n30 n152 n150 n127 n63 n39 n133 n125 n42 n135 n126 n27 n134 n66 n151 n136 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  c22 h n27 n125 n126 n30 n127 n128 n39 n133 n134 n42 n135 n136 n63 n149 n150 n66 n151 n152

theorem c3029 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e128 x) → (¬ e27 x) → (¬ e155 x) → (¬ e156 x) → (¬ e30 x) → (¬ e127 x) → (¬ e154 x) → (¬ e125 x) → (¬ e126 x) → (¬ e54 x) → (¬ e141 x) → (¬ e69 x) → (¬ e153 x) → (¬ e143 x) → (¬ e72 x) → (¬ e144 x) → (¬ e142 x) → False :=
  fun n128 n27 n155 n156 n30 n127 n154 n125 n126 n54 n141 n69 n153 n143 n72 n144 n142 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c23 h n27 n125 n126 n30 n127 n128 n51 n141 n142 n54 n143 n144 n69 n153 n154 n72 n155 n156

theorem c3030 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e144 x) → (¬ e160 x) → (¬ e159 x) → (¬ e142 x) → (¬ e135 x) → (¬ e133 x) → (¬ e39 x) → (¬ e42 x) → (¬ e54 x) → (¬ e141 x) → (¬ e136 x) → (¬ e75 x) → (¬ e157 x) → (¬ e143 x) → (¬ e78 x) → (¬ e134 x) → (¬ e158 x) → False :=
  fun n144 n160 n159 n142 n135 n133 n39 n42 n54 n141 n136 n75 n157 n143 n78 n134 n158 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c24 h n39 n133 n134 n42 n135 n136 n51 n141 n142 n54 n143 n144 n75 n157 n158 n78 n159 n160

theorem c3031 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e150 x) → (¬ e63 x) → (¬ e75 x) → (¬ e153 x) → (¬ e151 x) → (¬ e66 x) → (¬ e156 x) → (¬ e157 x) → (¬ e154 x) → (¬ e152 x) → (¬ e155 x) → (¬ e69 x) → (¬ e72 x) → (¬ e158 x) → (¬ e78 x) → (¬ e159 x) → (¬ e160 x) → False :=
  fun n150 n63 n75 n153 n151 n66 n156 n157 n154 n152 n155 n69 n72 n158 n78 n159 n160 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  c27 h n63 n149 n150 n66 n151 n152 n69 n153 n154 n72 n155 n156 n75 n157 n158 n78 n159 n160

theorem c3032 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e24 x) → (¬ e182 x) → (¬ e187 x) → (¬ e186 x) → (¬ e161 x) → (¬ e21 x) → (¬ e163 x) → (¬ e162 x) → (¬ e54 x) → (¬ e164 x) → (¬ e181 x) → (¬ e57 x) → (¬ e183 x) → (¬ e184 x) → (¬ e60 x) → (¬ e185 x) → (¬ e188 x) → False :=
  fun n24 n182 n187 n186 n161 n21 n163 n162 n54 n164 n181 n57 n183 n184 n60 n185 n188 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c29 h n21 n161 n162 n24 n163 n164 n51 n181 n182 n54 n183 n184 n57 n185 n186 n60 n187 n188

theorem c3033 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e194 x) → (¬ e27 x) → (¬ e195 x) → (¬ e196 x) → (¬ e167 x) → (¬ e165 x) → (¬ e69 x) → (¬ e166 x) → (¬ e168 x) → (¬ e72 x) → (¬ e181 x) → (¬ e182 x) → (¬ e54 x) → (¬ e183 x) → (¬ e184 x) → (¬ e30 x) → (¬ e193 x) → False :=
  fun n194 n27 n195 n196 n167 n165 n69 n166 n168 n72 n181 n182 n54 n183 n184 n30 n193 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c31 h n27 n165 n166 n30 n167 n168 n51 n181 n182 n54 n183 n184 n69 n193 n194 n72 n195 n196

theorem c3034 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e184 x) → (¬ e182 x) → (¬ e199 x) → (¬ e198 x) → (¬ e175 x) → (¬ e173 x) → (¬ e174 x) → (¬ e75 x) → (¬ e54 x) → (¬ e39 x) → (¬ e176 x) → (¬ e42 x) → (¬ e197 x) → (¬ e183 x) → (¬ e78 x) → (¬ e181 x) → (¬ e200 x) → False :=
  fun n184 n182 n199 n198 n175 n173 n174 n75 n54 n39 n176 n42 n197 n183 n78 n181 n200 =>
  let n51 : ¬ e51 x := fun p51 => c2909 h p51
  c32 h n39 n173 n174 n42 n175 n176 n51 n181 n182 n54 n183 n184 n75 n197 n198 n78 n199 n200

theorem c3035 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e204 x) → (¬ e215 x) → (¬ e28 x) → (¬ e216 x) → (¬ e85 x) → (¬ e31 x) → (¬ e40 x) → (¬ e93 x) → (¬ e208 x) → (¬ e43 x) → (¬ e95 x) → (¬ e87 x) → (¬ e64 x) → (¬ e109 x) → (¬ e203 x) → (¬ e111 x) → (¬ e207 x) → False :=
  fun n204 n215 n28 n216 n85 n31 n40 n93 n208 n43 n95 n87 n64 n109 n203 n111 n207 =>
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c36 h n28 n85 n203 n31 n87 n204 n40 n93 n207 n43 n95 n208 n64 n109 n215 n67 n111 n216

theorem c3036 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e205 x) → (¬ e206 x) → (¬ e215 x) → (¬ e34 x) → (¬ e210 x) → (¬ e89 x) → (¬ e37 x) → (¬ e97 x) → (¬ e46 x) → (¬ e49 x) → (¬ e91 x) → (¬ e99 x) → (¬ e209 x) → (¬ e109 x) → (¬ e64 x) → (¬ e111 x) → (¬ e216 x) → False :=
  fun n205 n206 n215 n34 n210 n89 n37 n97 n46 n49 n91 n99 n209 n109 n64 n111 n216 =>
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c39 h n34 n89 n205 n37 n91 n206 n46 n97 n209 n49 n99 n210 n64 n109 n215 n67 n111 n216

theorem c3037 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e215 x) → (¬ e217 x) → (¬ e115 x) → (¬ e109 x) → (¬ e76 x) → (¬ e111 x) → (¬ e70 x) → (¬ e113 x) → (¬ e73 x) → (¬ e216 x) → (¬ e218 x) → (¬ e64 x) → (¬ e117 x) → (¬ e219 x) → (¬ e79 x) → (¬ e119 x) → (¬ e220 x) → False :=
  fun n215 n217 n115 n109 n76 n111 n70 n113 n73 n216 n218 n64 n117 n219 n79 n119 n220 =>
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c41 h n64 n109 n215 n67 n111 n216 n70 n113 n217 n73 n115 n218 n76 n117 n219 n79 n119 n220

theorem c3038 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e224 x) → (¬ e223 x) → (¬ e235 x) → (¬ e228 x) → (¬ e227 x) → (¬ e31 x) → (¬ e127 x) → (¬ e133 x) → (¬ e28 x) → (¬ e43 x) → (¬ e125 x) → (¬ e135 x) → (¬ e64 x) → (¬ e40 x) → (¬ e151 x) → (¬ e236 x) → False :=
  fun n224 n223 n235 n228 n227 n31 n127 n133 n28 n43 n125 n135 n64 n40 n151 n236 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c43 h n28 n125 n223 n31 n127 n224 n40 n133 n227 n43 n135 n228 n64 n149 n235 n67 n151 n236

theorem c3039 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e34 x) → (¬ e226 x) → (¬ e235 x) → (¬ e230 x) → (¬ e225 x) → (¬ e229 x) → (¬ e129 x) → (¬ e137 x) → (¬ e131 x) → (¬ e46 x) → (¬ e139 x) → (¬ e37 x) → (¬ e64 x) → (¬ e49 x) → (¬ e151 x) → (¬ e236 x) → False :=
  fun n34 n226 n235 n230 n225 n229 n129 n137 n131 n46 n139 n37 n64 n49 n151 n236 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c46 h n34 n129 n225 n37 n131 n226 n46 n137 n229 n49 n139 n230 n64 n149 n235 n67 n151 n236

theorem c3040 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e238 x) → (¬ e64 x) → (¬ e159 x) → (¬ e79 x) → (¬ e151 x) → (¬ e237 x) → (¬ e155 x) → (¬ e70 x) → (¬ e73 x) → (¬ e240 x) → (¬ e236 x) → (¬ e153 x) → (¬ e157 x) → (¬ e76 x) → (¬ e239 x) → (¬ e235 x) → False :=
  fun n238 n64 n159 n79 n151 n237 n155 n70 n73 n240 n236 n153 n157 n76 n239 n235 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c49 h n64 n149 n235 n67 n151 n236 n70 n153 n237 n73 n155 n238 n76 n157 n239 n79 n159 n240

theorem c3041 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e248 x) → (¬ e247 x) → (¬ e191 x) → (¬ e256 x) → (¬ e167 x) → (¬ e165 x) → (¬ e40 x) → (¬ e173 x) → (¬ e28 x) → (¬ e31 x) → (¬ e175 x) → (¬ e64 x) → (¬ e189 x) → (¬ e243 x) → (¬ e244 x) → (¬ e255 x) → (¬ e43 x) → False :=
  fun n248 n247 n191 n256 n167 n165 n40 n173 n28 n31 n175 n64 n189 n243 n244 n255 n43 =>
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c51 h n28 n165 n243 n31 n167 n244 n40 n173 n247 n43 n175 n248 n64 n189 n255 n67 n191 n256

theorem c3042 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e257 x) → (¬ e255 x) → (¬ e64 x) → (¬ e260 x) → (¬ e195 x) → (¬ e189 x) → (¬ e191 x) → (¬ e70 x) → (¬ e256 x) → (¬ e259 x) → (¬ e258 x) → (¬ e193 x) → (¬ e197 x) → (¬ e76 x) → (¬ e79 x) → (¬ e199 x) → (¬ e73 x) → False :=
  fun n257 n255 n64 n260 n195 n189 n191 n70 n256 n259 n258 n193 n197 n76 n79 n199 n73 =>
  let n67 : ¬ e67 x := fun p67 => c2984 h p67
  c56 h n64 n189 n255 n67 n191 n256 n70 n193 n257 n73 n195 n258 n76 n197 n259 n79 n199 n260

theorem c3043 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e275 x) → (¬ e264 x) → (¬ e85 x) → (¬ e87 x) → (¬ e127 x) → (¬ e125 x) → (¬ e93 x) → (¬ e133 x) → (¬ e276 x) → (¬ e95 x) → (¬ e135 x) → (¬ e263 x) → (¬ e109 x) → (¬ e267 x) → (¬ e151 x) → (¬ e111 x) → (¬ e268 x) → False :=
  fun n275 n264 n85 n87 n127 n125 n93 n133 n276 n95 n135 n263 n109 n267 n151 n111 n268 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  c60 h n85 n125 n263 n87 n127 n264 n93 n133 n267 n95 n135 n268 n109 n149 n275 n111 n151 n276

theorem c3044 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e89 x) → (¬ e265 x) → (¬ e111 x) → (¬ e91 x) → (¬ e99 x) → (¬ e270 x) → (¬ e276 x) → (¬ e137 x) → (¬ e97 x) → (¬ e131 x) → (¬ e266 x) → (¬ e129 x) → (¬ e109 x) → (¬ e139 x) → (¬ e269 x) → (¬ e151 x) → (¬ e275 x) → False :=
  fun n89 n265 n111 n91 n99 n270 n276 n137 n97 n131 n266 n129 n109 n139 n269 n151 n275 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  c63 h n89 n129 n265 n91 n131 n266 n97 n137 n269 n99 n139 n270 n109 n149 n275 n111 n151 n276

theorem c3045 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e278 x) → (¬ e151 x) → (¬ e113 x) → (¬ e280 x) → (¬ e119 x) → (¬ e276 x) → (¬ e117 x) → (¬ e153 x) → (¬ e275 x) → (¬ e279 x) → (¬ e277 x) → (¬ e109 x) → (¬ e159 x) → (¬ e157 x) → (¬ e115 x) → (¬ e155 x) → (¬ e111 x) → False :=
  fun n278 n151 n113 n280 n119 n276 n117 n153 n275 n279 n277 n109 n159 n157 n115 n155 n111 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  c65 h n109 n149 n275 n111 n151 n276 n113 n153 n277 n115 n155 n278 n117 n157 n279 n119 n159 n280

theorem c3046 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e304 x) → (¬ e316 x) → (¬ e135 x) → (¬ e167 x) → (¬ e151 x) → (¬ e315 x) → (¬ e173 x) → (¬ e307 x) → (¬ e165 x) → (¬ e303 x) → (¬ e133 x) → (¬ e175 x) → (¬ e191 x) → (¬ e308 x) → (¬ e189 x) → (¬ e127 x) → (¬ e125 x) → False :=
  fun n304 n316 n135 n167 n151 n315 n173 n307 n165 n303 n133 n175 n191 n308 n189 n127 n125 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  c77 h n125 n165 n303 n127 n167 n304 n133 n173 n307 n135 n175 n308 n149 n189 n315 n151 n191 n316

theorem c3047 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e183 x) → (¬ e181 x) → (¬ e307 x) → (¬ e199 x) → (¬ e175 x) → (¬ e312 x) → (¬ e159 x) → (¬ e173 x) → (¬ e133 x) → (¬ e143 x) → (¬ e311 x) → (¬ e308 x) → (¬ e157 x) → (¬ e197 x) → (¬ e141 x) → (¬ e135 x) → (¬ e319 x) → False :=
  fun n183 n181 n307 n199 n175 n312 n159 n173 n133 n143 n311 n308 n157 n197 n141 n135 n319 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  c79 h n133 n173 n307 n135 n175 n308 n141 n181 n311 n143 n183 n312 n157 n197 n319 n159 n199 n320

theorem c3048 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e313 x) → (¬ e187 x) → (¬ e309 x) → (¬ e199 x) → (¬ e179 x) → (¬ e159 x) → (¬ e137 x) → (¬ e177 x) → (¬ e157 x) → (¬ e147 x) → (¬ e319 x) → (¬ e139 x) → (¬ e185 x) → (¬ e197 x) → (¬ e145 x) → (¬ e314 x) → (¬ e310 x) → False :=
  fun n313 n187 n309 n199 n179 n159 n137 n177 n157 n147 n319 n139 n185 n197 n145 n314 n310 =>
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  c81 h n137 n177 n309 n139 n179 n310 n145 n185 n313 n147 n187 n314 n157 n197 n319 n159 n199 n320

theorem c3049 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e317 x) → (¬ e193 x) → (¬ e315 x) → (¬ e159 x) → (¬ e189 x) → (¬ e157 x) → (¬ e155 x) → (¬ e195 x) → (¬ e191 x) → (¬ e199 x) → (¬ e318 x) → (¬ e319 x) → (¬ e197 x) → (¬ e151 x) → (¬ e316 x) → (¬ e153 x) → False :=
  fun n317 n193 n315 n159 n189 n157 n155 n195 n191 n199 n318 n319 n197 n151 n316 n153 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  let n320 : ¬ e320 x := fun p320 => c2758 h p320
  c82 h n149 n189 n315 n151 n191 n316 n153 n193 n317 n155 n195 n318 n157 n197 n319 n159 n199 n320

theorem c3050 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e279 x) → (¬ e277 x) → (¬ e275 x) → e135 x → (¬ e157 x) → (¬ e113 x) → (¬ e109 x) → (¬ e153 x) → (¬ e117 x) → False :=
  fun n279 n277 n275 p135 n157 n113 n109 n153 n117 =>
  let n149 : ¬ e149 x := fun p149 => c2998 h p149
  c2738 h p135 n279 n277 n275 n157 n149 n113 n109 n153 n117

theorem c3055 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e117 x) → (¬ e120 x) → (¬ e119 x) → (¬ e103 x) → (¬ e101 x) → (¬ e96 x) → (¬ e95 x) → (¬ e78 x) → (¬ e42 x) → (¬ e39 x) → (¬ e93 x) → (¬ e102 x) → (¬ e104 x) → (¬ e94 x) → False :=
  fun p239 n117 n120 n119 n103 n101 n96 n95 n78 n42 n39 n93 n102 n104 n94 =>
  let n54 : ¬ e54 x := fun p54 => c458 h p54 p239
  let n75 : ¬ e75 x := fun p75 => c689 h p75 p239
  let n118 : ¬ e118 x := fun p118 => c1145 h p118 p239
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c3064 {x : ℕ → ℤ} (h : OddEvenBad x) : e76 x → (¬ e96 x) → (¬ e120 x) → (¬ e103 x) → (¬ e101 x) → (¬ e119 x) → (¬ e39 x) → (¬ e42 x) → (¬ e93 x) → (¬ e95 x) → (¬ e78 x) → (¬ e117 x) → (¬ e102 x) → (¬ e104 x) → (¬ e94 x) → False :=
  fun p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94 =>
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c3067 {x : ℕ → ℤ} (h : OddEvenBad x) : e109 x → e308 x → False :=
  fun p109 p308 =>
  let n10 : ¬ e10 x := fun p10 => c2278 h p10 p109 p308
  let n11 : ¬ e11 x := fun p11 => c2307 h p11 p109 p308
  let n13 : ¬ e13 x := fun p13 => c2328 h p13 p109 p308
  c2773 h n11 n10 n13

theorem c3073 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → e303 x → (¬ e93 x) → (¬ e104 x) → (¬ e94 x) → False :=
  fun p239 p303 n93 n104 n94 =>
  let n120 : ¬ e120 x := fun p120 => c1187 h p120 p303
  let n119 : ¬ e119 x := fun p119 => c1164 h p119 p303
  let n102 : ¬ e102 x := fun p102 => c963 h p102 p303
  let n101 : ¬ e101 x := fun p101 => c943 h p101 p303
  let n96 : ¬ e96 x := fun p96 => c901 h p96 p303
  let n95 : ¬ e95 x := fun p95 => c877 h p95 p303
  let n42 : ¬ e42 x := fun p42 => c298 h p42 p303
  let n39 : ¬ e39 x := fun p39 => c207 h p39 p303
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n103 : ¬ e103 x := fun p103 => c987 h p103 p239
  let n117 : ¬ e117 x := fun p117 => c1141 h p117 p239
  c3055 h p239 n117 n120 n119 n103 n101 n96 n95 n78 n42 n39 n93 n102 n104 n94

theorem c3077 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → e189 x → (¬ e93 x) → (¬ e104 x) → (¬ e94 x) → False :=
  fun p239 p189 n93 n104 n94 =>
  let n120 : ¬ e120 x := fun p120 => c1185 h p120 p189
  let n119 : ¬ e119 x := fun p119 => c1162 h p119 p189
  let n103 : ¬ e103 x := fun p103 => c985 h p103 p189
  let n101 : ¬ e101 x := fun p101 => c936 h p101 p189
  let n96 : ¬ e96 x := fun p96 => c895 h p96 p189
  let n95 : ¬ e95 x := fun p95 => c867 h p95 p189
  let n78 : ¬ e78 x := fun p78 => c718 h p78 p189
  let n42 : ¬ e42 x := fun p42 => c293 h p42 p189
  let n39 : ¬ e39 x := fun p39 => c199 h p39 p189
  let n102 : ¬ e102 x := fun p102 => c956 h p102 p239
  let n117 : ¬ e117 x := fun p117 => c1141 h p117 p239
  c3055 h p239 n117 n120 n119 n103 n101 n96 n95 n78 n42 n39 n93 n102 n104 n94

theorem c3091 {x : ℕ → ℤ} (h : OddEvenBad x) : e239 x → (¬ e120 x) → (¬ e119 x) → (¬ e103 x) → (¬ e102 x) → (¬ e101 x) → (¬ e96 x) → (¬ e95 x) → (¬ e42 x) → (¬ e39 x) → (¬ e93 x) → (¬ e104 x) → (¬ e94 x) → False :=
  fun p239 n120 n119 n103 n102 n101 n96 n95 n42 n39 n93 n104 n94 =>
  let n78 : ¬ e78 x := fun p78 => c721 h p78 p239
  let n117 : ¬ e117 x := fun p117 => c1141 h p117 p239
  c3055 h p239 n117 n120 n119 n103 n101 n96 n95 n78 n42 n39 n93 n102 n104 n94

theorem c3108 {x : ℕ → ℤ} (h : OddEvenBad x) : e109 x → (¬ e96 x) → (¬ e119 x) → e76 x → (¬ e104 x) → (¬ e94 x) → False :=
  fun p109 n96 n119 p76 n104 n94 =>
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n39 : ¬ e39 x := fun p39 => c188 h p39 p109
  let n42 : ¬ e42 x := fun p42 => c278 h p42 p109
  let n93 : ¬ e93 x := fun p93 => c794 h p93 p109
  let n95 : ¬ e95 x := fun p95 => c849 h p95 p109
  let n101 : ¬ e101 x := fun p101 => c921 h p101 p109
  let n103 : ¬ e103 x := fun p103 => c967 h p103 p109
  let n120 : ¬ e120 x := fun p120 => c1042 h p109 p120
  let n102 : ¬ e102 x := fun p102 => c2568 h p76 p102 p109
  c3064 h p76 n96 n120 n103 n101 n119 n39 n42 n93 n95 n78 n117 n102 n104 n94

theorem c3121 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → (¬ e42 x) → (¬ e120 x) → (¬ e95 x) → (¬ e93 x) → (¬ e96 x) → (¬ e119 x) → e76 x → (¬ e104 x) → (¬ e94 x) → False :=
  fun p309 n42 n120 n95 n93 n96 n119 p76 n104 n94 =>
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n39 : ¬ e39 x := fun p39 => c209 h p39 p309
  let n101 : ¬ e101 x := fun p101 => c945 h p101 p309
  let n102 : ¬ e102 x := fun p102 => c965 h p102 p309
  let n103 : ¬ e103 x := fun p103 => c991 h p103 p309
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c3124 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → (¬ e42 x) → (¬ e120 x) → (¬ e96 x) → (¬ e95 x) → (¬ e93 x) → (¬ e119 x) → e76 x → (¬ e104 x) → (¬ e94 x) → False :=
  fun p307 n42 n120 n96 n95 n93 n119 p76 n104 n94 =>
  let n118 : ¬ e118 x := fun p118 => c696 h p76 p118
  let n117 : ¬ e117 x := fun p117 => c695 h p76 p117
  let n78 : ¬ e78 x := fun p78 => c694 h p76 p78
  let n75 : ¬ e75 x := fun p75 => c684 h p75 p76
  let n54 : ¬ e54 x := fun p54 => c445 h p54 p76
  let n39 : ¬ e39 x := fun p39 => c208 h p39 p307
  let n101 : ¬ e101 x := fun p101 => c944 h p101 p307
  let n102 : ¬ e102 x := fun p102 => c964 h p102 p307
  let n103 : ¬ e103 x := fun p103 => c990 h p103 p307
  c3026 h n96 n104 n102 n42 n95 n93 n39 n118 n94 n101 n120 n75 n117 n103 n78 n54 n119

theorem c3144 {x : ℕ → ℤ} (h : OddEvenBad x) : e155 x → (¬ e141 x) → (¬ e183 x) → e308 x → False :=
  fun p155 n141 n183 p308 =>
  let n187 : ¬ e187 x := fun p187 => c1734 h p155 p187
  c2828 h p155 n183 n187 p308 n141

theorem c3147 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → (¬ e311 x) → (¬ e181 x) → (¬ e143 x) → (¬ e187 x) → (¬ e141 x) → (¬ e183 x) → (¬ e103 x) → (¬ e147 x) → (¬ e314 x) → (¬ e312 x) → (¬ e302 x) → (¬ e301 x) → (¬ e282 x) → (¬ e163 x) → (¬ e161 x) → e95 x → (¬ e123 x) → False :=
  fun p193 n311 n181 n143 n187 n141 n183 n103 n147 n314 n312 n302 n301 n282 n163 n161 p95 n123 =>
  let n281 : ¬ e281 x := fun p281 => c874 h p95 p281
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  let n81 : ¬ e81 x := fun p81 => c760 h p81 p95
  let n101 : ¬ e101 x := fun p101 => c937 h p101 p193
  let n105 : ¬ e105 x := fun p105 => c1023 h p105 p193
  let n145 : ¬ e145 x := fun p145 => c1600 h p145 p193
  let n185 : ¬ e185 x := fun p185 => c2003 h p185 p193
  let n292 : ¬ e292 x := fun p292 => c2058 h p193 p292
  let n294 : ¬ e294 x := fun p294 => c2059 h p193 p294
  let p313 : e313 x := Classical.byContradiction fun n313 => c76 h n121 n161 n301 n123 n163 n302 n141 n181 n311 n143 n183 n312 n145 n185 n313 n147 n187 n314
  let n291 : ¬ e291 x := fun p291 => c2196 h p291 p313
  let n293 : ¬ e293 x := fun p293 => c2201 h p293 p313
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c3149 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → (¬ e187 x) → (¬ e141 x) → (¬ e183 x) → (¬ e147 x) → e13 x → e308 x → (¬ e121 x) → False :=
  fun p195 n187 n141 n183 n147 p13 p308 n121 =>
  let n181 : ¬ e181 x := fun p181 => c1940 h p181 p195
  let n185 : ¬ e185 x := fun p185 => c2004 h p185 p195
  let n311 : ¬ e311 x := fun p311 => c2071 h p195 p311
  let n313 : ¬ e313 x := fun p313 => c2072 h p195 p313
  let n143 : ¬ e143 x := fun p143 => c2682 h p143 p195 p308
  c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141

theorem c3150 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e185 x) → (¬ e147 x) → (¬ e311 x) → (¬ e143 x) → (¬ e181 x) → (¬ e195 x) → (¬ e187 x) → (¬ e141 x) → (¬ e183 x) → e308 x → e95 x → False :=
  fun n185 n147 n311 n143 n181 n195 n187 n141 n183 p308 p95 =>
  let n123 : ¬ e123 x := fun p123 => c854 h p95 p123
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n193 : ¬ e193 x := fun p193 => c3147 h p193 n311 n181 n143 n187 n141 n183 n103 n147 n314 n312 n302 n301 n282 n163 n161 p95 n123
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n303 : ¬ e303 x := fun p303 => c877 h p95 p303
  let n281 : ¬ e281 x := fun p281 => c874 h p95 p281
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  let n81 : ¬ e81 x := fun p81 => c760 h p81 p95
  let p313 : e313 x := Classical.byContradiction fun n313 => c2793 h n185 n147 n313 n311 n181 n143 n187 n183 n121 p13 p308 n141
  let n101 : ¬ e101 x := fun p101 => c947 h p101 p313
  let n291 : ¬ e291 x := fun p291 => c2196 h p291 p313
  let n293 : ¬ e293 x := fun p293 => c2201 h p293 p313
  let n294 : ¬ e294 x := fun p294 => c2203 h p294 p313
  let n317 : ¬ e317 x := fun p317 => c2252 h p313 p317
  let p153 : e153 x := Classical.byContradiction fun n153 => c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318
  let n105 : ¬ e105 x := fun p105 => c1021 h p105 p153
  let n292 : ¬ e292 x := fun p292 => c2344 h p13 p153 p292
  c68 h n81 n161 n281 n83 n163 n282 n101 n181 n291 n103 n183 n292 n105 n185 n293 n107 n187 n294

theorem c3151 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e147 x) → (¬ e311 x) → (¬ e143 x) → (¬ e181 x) → (¬ e195 x) → (¬ e187 x) → (¬ e141 x) → (¬ e183 x) → e308 x → e95 x → False :=
  fun n147 n311 n143 n181 n195 n187 n141 n183 p308 p95 =>
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n318 : ¬ e318 x := fun p318 => c2245 h p308 p318
  let n314 : ¬ e314 x := fun p314 => c2243 h p308 p314
  let n312 : ¬ e312 x := fun p312 => c2242 h p308 p312
  let n304 : ¬ e304 x := fun p304 => c2226 h p304 p308
  let n302 : ¬ e302 x := fun p302 => c2214 h p302 p308
  let n301 : ¬ e301 x := fun p301 => c2209 h p301 p308
  let n282 : ¬ e282 x := fun p282 => c2178 h p282 p308
  let n163 : ¬ e163 x := fun p163 => c1792 h p163 p308
  let n161 : ¬ e161 x := fun p161 => c1787 h p161 p308
  let n303 : ¬ e303 x := fun p303 => c877 h p95 p303
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n123 : ¬ e123 x := fun p123 => c854 h p95 p123
  let n193 : ¬ e193 x := fun p193 => c3147 h p193 n311 n181 n143 n187 n141 n183 n103 n147 n314 n312 n302 n301 n282 n163 n161 p95 n123
  let p185 : e185 x := Classical.byContradiction fun n185 => c3150 h n185 n147 n311 n143 n181 n195 n187 n141 n183 p308 p95
  let n317 : ¬ e317 x := fun p317 => c2008 h p185 p317
  let n153 : ¬ e153 x := fun p153 => c2700 h p153 p185 p308
  c78 h n125 n165 n303 n127 n167 n304 n141 n181 n311 n143 n183 n312 n153 n193 n317 n155 n195 n318

theorem c3152 {x : ℕ → ℤ} (h : OddEvenBad x) : e147 x → e308 x → e95 x → False :=
  fun p147 p308 p95 =>
  let n303 : ¬ e303 x := fun p303 => c877 h p95 p303
  let n167 : ¬ e167 x := fun p167 => c862 h p95 p167
  let n165 : ¬ e165 x := fun p165 => c861 h p95 p165
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n153 : ¬ e153 x := fun p153 => c1619 h p147 p153
  c2935 h p147 n153 p308 n125 n127 n165 n167 n303

theorem c3153 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e143 x) → (¬ e181 x) → (¬ e187 x) → (¬ e141 x) → (¬ e183 x) → e308 x → e95 x → False :=
  fun n143 n181 n187 n141 n183 p308 p95 =>
  let n121 : ¬ e121 x := fun p121 => c853 h p95 p121
  let p13 : e13 x := Classical.byContradiction fun n13 => c2778 h p95 n13 p308
  let n147 : ¬ e147 x := fun p147 => c3152 h p147 p308 p95
  let n195 : ¬ e195 x := fun p195 => c3149 h p195 n187 n141 n183 n147 p13 p308 n121
  let n155 : ¬ e155 x := fun p155 => c3144 h p155 n141 n183 p308
  let n263 : ¬ e263 x := fun p263 => c2350 h p13 p263 p308
  let n103 : ¬ e103 x := fun p103 => c2326 h p13 p103 p308
  let n115 : ¬ e115 x := fun p115 => c2329 h p13 p115 p308
  let n85 : ¬ e85 x := fun p85 => c2925 h p85 p308
  let n261 : ¬ e261 x := fun p261 => c873 h p95 p261
  let n127 : ¬ e127 x := fun p127 => c856 h p95 p127
  let n125 : ¬ e125 x := fun p125 => c855 h p95 p125
  let n123 : ¬ e123 x := fun p123 => c854 h p95 p123
  let n107 : ¬ e107 x := fun p107 => c848 h p95 p107
  let n87 : ¬ e87 x := fun p87 => c773 h p87 p95
  let n83 : ¬ e83 x := fun p83 => c764 h p83 p95
  let n81 : ¬ e81 x := fun p81 => c760 h p81 p95
  let p311 : e311 x := Classical.byContradiction fun n311 => c3151 h n147 n311 n143 n181 n195 n187 n141 n183 p308 p95
  let n101 : ¬ e101 x := fun p101 => c946 h p101 p311
  let n271 : ¬ e271 x := fun p271 => c2165 h p271 p311
  let n272 : ¬ e272 x := fun p272 => c2167 h p272 p311
  let n274 : ¬ e274 x := fun p274 => c2168 h p274 p311
  let n278 : ¬ e278 x := fun p278 => c2172 h p278 p311
  let n113 : ¬ e113 x := fun p113 => c2651 h p113 p308 p311
  let n105 : ¬ e105 x := fun p105 => c2643 h p105 p308 p311
  let n145 : ¬ e145 x := fun p145 => c2691 h p145 p308 p311
  let n273 : ¬ e273 x := fun p273 => c2726 h p273 p308 p311
  let n277 : ¬ e277 x := fun p277 => c2727 h p277 p308 p311
  let n153 : ¬ e153 x := fun p153 => c2709 h p153 p308 p311
  let p264 : e264 x := Classical.byContradiction fun n264 => c61 h n85 n125 n263 n87 n127 n264 n101 n141 n271 n103 n143 n272 n113 n153 n277 n115 n155 n278
  let p262 : e262 x := Classical.byContradiction fun n262 => c59 h n81 n121 n261 n83 n123 n262 n101 n141 n271 n103 n143 n272 n105 n145 n273 n107 n147 n274
  c2153 h p262 p264


end Erdos789.Ten
