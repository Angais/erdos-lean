import ErdosNotes.P789.Ten.Atoms

/-!
The displayed pairs or triples of equations contradict strict ordering.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c2406 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e180 x → e248 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2407 {x : ℕ → ℤ} (h : OddEvenBad x) : e24 x → e184 x → e187 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2408 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e41 x → e63 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2409 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e44 x → e151 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2410 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e94 x → e97 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2411 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e94 x → e113 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2412 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e106 x → e113 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2413 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e113 x → e207 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2414 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e113 x → e211 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2415 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e139 x → e228 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2416 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e153 x → e231 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2417 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e153 x → e233 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2418 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e63 x → e94 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2419 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e151 x → e176 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2420 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e151 x → e248 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2421 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e153 x → e233 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2422 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e176 x → e191 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2423 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e182 x → e193 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2424 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e184 x → e195 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2425 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e191 x → e208 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2426 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e191 x → e288 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2427 {x : ℕ → ℤ} (h : OddEvenBad x) : e29 x → e153 x → e231 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2428 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e41 x → e63 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2429 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e94 x → e97 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2430 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e94 x → e113 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2431 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e139 x → e228 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2432 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e153 x → e231 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2433 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e153 x → e233 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2434 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e41 x → e63 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2435 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e63 x → e94 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2436 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e153 x → e231 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2437 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e153 x → e233 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2438 {x : ℕ → ℤ} (h : OddEvenBad x) : e32 x → e41 x → e63 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2439 {x : ℕ → ℤ} (h : OddEvenBad x) : e32 x → e153 x → e231 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2440 {x : ℕ → ℤ} (h : OddEvenBad x) : e32 x → e153 x → e233 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2441 {x : ℕ → ℤ} (h : OddEvenBad x) : e34 x → e172 x → e191 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2442 {x : ℕ → ℤ} (h : OddEvenBad x) : e36 x → e94 x → e113 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2443 {x : ℕ → ℤ} (h : OddEvenBad x) : e37 x → e41 x → e45 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2444 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e76 x → e114 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2445 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e139 x → e224 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2446 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e139 x → e228 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2447 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e151 x → e204 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2448 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e175 x → e224 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2449 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e179 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2450 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e117 x → e233 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2452 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e117 x → e273 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2453 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e139 x → e262 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2454 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e139 x → e264 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2455 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e139 x → e268 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2456 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e151 x → e244 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2457 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e153 x → e271 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2458 {x : ℕ → ℤ} (h : OddEvenBad x) : e40 x → e179 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2459 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → e63 x → e165 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2460 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → e102 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2461 {x : ℕ → ℤ} (h : OddEvenBad x) : e41 x → e118 x → e211 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2462 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e53 x → e76 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2463 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e59 x → e76 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2464 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e71 x → e76 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2465 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e139 x → e224 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2466 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e139 x → e228 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2467 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e142 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2468 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e146 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2469 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e179 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2470 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e182 x → e197 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2471 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e186 x → e197 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2472 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e191 x → e224 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2473 {x : ℕ → ℤ} (h : OddEvenBad x) : e42 x → e191 x → e228 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2474 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → e139 x → e264 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2475 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → e139 x → e268 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2476 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → e157 x → e291 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2477 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → e179 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2478 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → e191 x → e264 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2479 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → e191 x → e268 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2480 {x : ℕ → ℤ} (h : OddEvenBad x) : e43 x → e197 x → e317 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2481 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → e139 x → e224 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2482 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → e139 x → e228 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2483 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → e179 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2484 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → e191 x → e224 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2485 {x : ℕ → ℤ} (h : OddEvenBad x) : e44 x → e191 x → e228 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2486 {x : ℕ → ℤ} (h : OddEvenBad x) : e45 x → e133 x → e206 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2487 {x : ℕ → ℤ} (h : OddEvenBad x) : e45 x → e133 x → e226 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2488 {x : ℕ → ℤ} (h : OddEvenBad x) : e45 x → e135 x → e206 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2489 {x : ℕ → ℤ} (h : OddEvenBad x) : e45 x → e135 x → e226 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2490 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → e81 x → e203 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2491 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → e117 x → e211 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2492 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → e117 x → e217 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2493 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → e133 x → e222 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2494 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → e133 x → e262 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2495 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → e133 x → e266 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2496 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → e135 x → e204 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2497 {x : ℕ → ℤ} (h : OddEvenBad x) : e46 x → e135 x → e262 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2498 {x : ℕ → ℤ} (h : OddEvenBad x) : e53 x → e64 x → e117 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2499 {x : ℕ → ℤ} (h : OddEvenBad x) : e53 x → e117 x → e133 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2500 {x : ℕ → ℤ} (h : OddEvenBad x) : e59 x → e63 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2501 {x : ℕ → ℤ} (h : OddEvenBad x) : e59 x → e64 x → e117 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2502 {x : ℕ → ℤ} (h : OddEvenBad x) : e59 x → e64 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2503 {x : ℕ → ℤ} (h : OddEvenBad x) : e59 x → e136 x → e231 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2504 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e71 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2505 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e76 x → e277 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2506 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e87 x → e94 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2507 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e88 x → e93 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2508 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e94 x → e125 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2509 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e94 x → e204 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2510 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e102 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2511 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e106 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2512 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e117 x → e237 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2513 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e128 x → e133 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2514 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e135 x → e168 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2515 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e135 x → e224 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2516 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e139 x → e226 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2517 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e157 x → e194 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2518 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e157 x → e257 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2519 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e197 x → e317 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2520 {x : ℕ → ℤ} (h : OddEvenBad x) : e63 x → e199 x → e258 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2521 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e75 x → e277 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2522 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e75 x → e317 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2523 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e94 x → e121 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2524 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e114 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2525 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e128 x → e135 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2526 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e128 x → e139 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2527 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e132 x → e139 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2528 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e133 x → e224 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2530 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e168 x → e199 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2531 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e184 x → e199 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2532 {x : ℕ → ℤ} (h : OddEvenBad x) : e64 x → e196 x → e199 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2533 {x : ℕ → ℤ} (h : OddEvenBad x) : e66 x → e117 x → e237 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2534 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → e183 x → e296 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2535 {x : ℕ → ℤ} (h : OddEvenBad x) : e70 x → e187 x → e296 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega


end Erdos789.Ten
