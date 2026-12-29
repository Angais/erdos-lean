import ErdosNotes.P789.Ten.Atoms

/-!
The displayed pairs or triples of equations contradict strict ordering.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c2277 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e95 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2278 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e109 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2279 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e125 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2280 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e127 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2281 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e133 x → e288 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2282 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e133 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2283 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e133 x → e316 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2284 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e141 x → e184 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2285 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e151 x → e180 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2286 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e151 x → e256 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2287 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e151 x → e296 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2288 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e191 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2289 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e191 x → e310 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2290 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e263 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2291 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e267 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2292 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e275 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2293 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e22 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2294 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e25 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2295 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e28 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2296 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e30 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2297 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e31 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2298 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e31 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2299 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e34 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2300 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e37 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2301 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e43 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2302 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e85 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2303 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e87 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2304 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e93 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2305 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e93 x → e312 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2306 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e95 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2307 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e109 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2308 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e127 x → e316 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2309 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e133 x → e288 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2310 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e141 x → e252 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2311 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e151 x → e180 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2312 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e151 x → e192 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2313 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e171 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2314 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e191 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2315 {x : ℕ → ℤ} (h : OddEvenBad x) : e11 x → e191 x → e310 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2316 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e31 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2317 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e43 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2318 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e81 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2319 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e83 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2320 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e85 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2321 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e87 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2322 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e93 x → e312 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2323 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e95 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2324 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e97 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2325 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e99 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2326 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e103 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2327 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e107 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2328 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e109 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2329 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e115 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2330 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e119 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2331 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e123 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2333 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e127 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2334 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e133 x → e288 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2335 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e133 x → e316 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2336 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e141 x → e292 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2337 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e141 x → e294 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2338 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e141 x → e298 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2339 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e145 x → e292 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2340 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e145 x → e294 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2341 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e151 x → e250 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2342 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e151 x → e256 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2343 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e151 x → e288 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2344 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e153 x → e292 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2345 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e179 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2346 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e191 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2347 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e191 x → e310 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2348 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e193 x → e217 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2349 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e261 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2350 {x : ℕ → ℤ} (h : OddEvenBad x) : e13 x → e263 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2351 {x : ℕ → ℤ} (h : OddEvenBad x) : e15 x → e43 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2352 {x : ℕ → ℤ} (h : OddEvenBad x) : e16 x → e21 x → e63 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2353 {x : ℕ → ℤ} (h : OddEvenBad x) : e16 x → e25 x → e46 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2354 {x : ℕ → ℤ} (h : OddEvenBad x) : e16 x → e25 x → e63 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2355 {x : ℕ → ℤ} (h : OddEvenBad x) : e16 x → e28 x → e46 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2356 {x : ℕ → ℤ} (h : OddEvenBad x) : e16 x → e30 x → e64 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2357 {x : ℕ → ℤ} (h : OddEvenBad x) : e16 x → e46 x → e83 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2358 {x : ℕ → ℤ} (h : OddEvenBad x) : e16 x → e91 x → e95 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2359 {x : ℕ → ℤ} (h : OddEvenBad x) : e16 x → e113 x → e123 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2360 {x : ℕ → ℤ} (h : OddEvenBad x) : e16 x → e131 x → e135 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2361 {x : ℕ → ℤ} (h : OddEvenBad x) : e16 x → e135 x → e171 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2362 {x : ℕ → ℤ} (h : OddEvenBad x) : e17 x → e25 x → e153 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2363 {x : ℕ → ℤ} (h : OddEvenBad x) : e17 x → e83 x → e153 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2364 {x : ℕ → ℤ} (h : OddEvenBad x) : e17 x → e95 x → e113 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2365 {x : ℕ → ℤ} (h : OddEvenBad x) : e17 x → e113 x → e123 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2366 {x : ℕ → ℤ} (h : OddEvenBad x) : e17 x → e135 x → e145 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2367 {x : ℕ → ℤ} (h : OddEvenBad x) : e17 x → e135 x → e153 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2368 {x : ℕ → ℤ} (h : OddEvenBad x) : e17 x → e135 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2369 {x : ℕ → ℤ} (h : OddEvenBad x) : e17 x → e139 x → e153 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2370 {x : ℕ → ℤ} (h : OddEvenBad x) : e17 x → e139 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2371 {x : ℕ → ℤ} (h : OddEvenBad x) : e17 x → e141 x → e151 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2372 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e25 x → e117 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2373 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e30 x → e75 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2374 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e76 x → e123 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2375 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e95 x → e113 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2376 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e135 x → e153 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2377 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e135 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2378 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e139 x → e153 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2379 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e139 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2380 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e141 x → e151 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2381 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e176 x → e185 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2382 {x : ℕ → ℤ} (h : OddEvenBad x) : e18 x → e185 x → e191 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2383 {x : ℕ → ℤ} (h : OddEvenBad x) : e19 x → e25 x → e76 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2384 {x : ℕ → ℤ} (h : OddEvenBad x) : e19 x → e28 x → e76 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2385 {x : ℕ → ℤ} (h : OddEvenBad x) : e19 x → e83 x → e117 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2386 {x : ℕ → ℤ} (h : OddEvenBad x) : e19 x → e97 x → e113 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2387 {x : ℕ → ℤ} (h : OddEvenBad x) : e19 x → e113 x → e135 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2388 {x : ℕ → ℤ} (h : OddEvenBad x) : e19 x → e133 x → e153 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2389 {x : ℕ → ℤ} (h : OddEvenBad x) : e19 x → e135 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2390 {x : ℕ → ℤ} (h : OddEvenBad x) : e19 x → e139 x → e153 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2391 {x : ℕ → ℤ} (h : OddEvenBad x) : e19 x → e139 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2392 {x : ℕ → ℤ} (h : OddEvenBad x) : e19 x → e141 x → e191 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2393 {x : ℕ → ℤ} (h : OddEvenBad x) : e20 x → e95 x → e113 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2394 {x : ℕ → ℤ} (h : OddEvenBad x) : e20 x → e97 x → e113 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2395 {x : ℕ → ℤ} (h : OddEvenBad x) : e20 x → e113 x → e135 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2396 {x : ℕ → ℤ} (h : OddEvenBad x) : e20 x → e133 x → e153 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2397 {x : ℕ → ℤ} (h : OddEvenBad x) : e20 x → e135 x → e153 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2398 {x : ℕ → ℤ} (h : OddEvenBad x) : e20 x → e139 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2399 {x : ℕ → ℤ} (h : OddEvenBad x) : e20 x → e141 x → e151 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2400 {x : ℕ → ℤ} (h : OddEvenBad x) : e20 x → e181 x → e191 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2401 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e41 x → e46 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2402 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e94 x → e97 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2403 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e131 x → e164 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2404 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e131 x → e244 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2405 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e176 x → e199 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega


end Erdos789.Ten
