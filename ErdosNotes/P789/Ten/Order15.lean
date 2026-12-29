import ErdosNotes.P789.Ten.Atoms

/-!
The displayed pairs or triples of equations contradict strict ordering.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c2016 {x : ℕ → ℤ} (h : OddEvenBad x) : e187 x → e298 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2017 {x : ℕ → ℤ} (h : OddEvenBad x) : e187 x → e311 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2018 {x : ℕ → ℤ} (h : OddEvenBad x) : e187 x → e317 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2019 {x : ℕ → ℤ} (h : OddEvenBad x) : e187 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2020 {x : ℕ → ℤ} (h : OddEvenBad x) : e188 x → e197 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2021 {x : ℕ → ℤ} (h : OddEvenBad x) : e188 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2022 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e236 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2023 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e238 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2024 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e240 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2025 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e276 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2026 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e288 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2027 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e290 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2028 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2029 {x : ℕ → ℤ} (h : OddEvenBad x) : e189 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2030 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e195 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2031 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e196 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2032 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e199 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2033 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e200 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2034 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e216 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2035 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e236 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2036 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e238 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2037 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e240 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2038 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e243 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2039 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e249 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2040 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e260 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2041 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e276 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2042 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e278 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2043 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e280 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2044 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e287 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2045 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e289 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2046 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e300 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2047 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e301 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2048 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2050 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e318 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2051 {x : ℕ → ℤ} (h : OddEvenBad x) : e191 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2052 {x : ℕ → ℤ} (h : OddEvenBad x) : e192 x → e260 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2053 {x : ℕ → ℤ} (h : OddEvenBad x) : e192 x → e296 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2054 {x : ℕ → ℤ} (h : OddEvenBad x) : e192 x → e300 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2055 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → e197 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2056 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → e199 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2057 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → e200 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2058 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → e292 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2059 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → e294 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2060 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → e312 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2061 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → e314 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2062 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → e319 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2063 {x : ℕ → ℤ} (h : OddEvenBad x) : e193 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2064 {x : ℕ → ℤ} (h : OddEvenBad x) : e194 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2065 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → e197 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2066 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → e199 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2067 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → e200 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2069 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2070 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2071 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → e311 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2072 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → e313 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2073 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → e319 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2074 {x : ℕ → ℤ} (h : OddEvenBad x) : e195 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2075 {x : ℕ → ℤ} (h : OddEvenBad x) : e196 x → e318 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2076 {x : ℕ → ℤ} (h : OddEvenBad x) : e196 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2077 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → e292 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2078 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → e294 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2079 {x : ℕ → ℤ} (h : OddEvenBad x) : e197 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2080 {x : ℕ → ℤ} (h : OddEvenBad x) : e198 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2081 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2082 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2083 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2084 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → e311 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2085 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → e313 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2086 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → e317 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2087 {x : ℕ → ℤ} (h : OddEvenBad x) : e199 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2088 {x : ℕ → ℤ} (h : OddEvenBad x) : e200 x → e300 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2089 {x : ℕ → ℤ} (h : OddEvenBad x) : e200 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2090 {x : ℕ → ℤ} (h : OddEvenBad x) : e207 x → e227 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2091 {x : ℕ → ℤ} (h : OddEvenBad x) : e207 x → e267 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2092 {x : ℕ → ℤ} (h : OddEvenBad x) : e208 x → e227 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2093 {x : ℕ → ℤ} (h : OddEvenBad x) : e208 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2094 {x : ℕ → ℤ} (h : OddEvenBad x) : e211 x → e217 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2095 {x : ℕ → ℤ} (h : OddEvenBad x) : e211 x → e227 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2096 {x : ℕ → ℤ} (h : OddEvenBad x) : e211 x → e237 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2097 {x : ℕ → ℤ} (h : OddEvenBad x) : e211 x → e267 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2098 {x : ℕ → ℤ} (h : OddEvenBad x) : e212 x → e237 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2099 {x : ℕ → ℤ} (h : OddEvenBad x) : e212 x → e267 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2100 {x : ℕ → ℤ} (h : OddEvenBad x) : e217 x → e239 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2101 {x : ℕ → ℤ} (h : OddEvenBad x) : e219 x → e239 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2102 {x : ℕ → ℤ} (h : OddEvenBad x) : e220 x → e237 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2103 {x : ℕ → ℤ} (h : OddEvenBad x) : e220 x → e239 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2104 {x : ℕ → ℤ} (h : OddEvenBad x) : e223 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2105 {x : ℕ → ℤ} (h : OddEvenBad x) : e224 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2106 {x : ℕ → ℤ} (h : OddEvenBad x) : e227 x → e229 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2107 {x : ℕ → ℤ} (h : OddEvenBad x) : e227 x → e315 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2108 {x : ℕ → ℤ} (h : OddEvenBad x) : e228 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2109 {x : ℕ → ℤ} (h : OddEvenBad x) : e228 x → e315 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2110 {x : ℕ → ℤ} (h : OddEvenBad x) : e229 x → e235 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2111 {x : ℕ → ℤ} (h : OddEvenBad x) : e229 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2112 {x : ℕ → ℤ} (h : OddEvenBad x) : e230 x → e235 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2113 {x : ℕ → ℤ} (h : OddEvenBad x) : e230 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2114 {x : ℕ → ℤ} (h : OddEvenBad x) : e231 x → e237 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2115 {x : ℕ → ℤ} (h : OddEvenBad x) : e231 x → e267 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2116 {x : ℕ → ℤ} (h : OddEvenBad x) : e231 x → e271 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2117 {x : ℕ → ℤ} (h : OddEvenBad x) : e231 x → e315 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2118 {x : ℕ → ℤ} (h : OddEvenBad x) : e232 x → e237 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2119 {x : ℕ → ℤ} (h : OddEvenBad x) : e232 x → e315 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2120 {x : ℕ → ℤ} (h : OddEvenBad x) : e233 x → e235 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2121 {x : ℕ → ℤ} (h : OddEvenBad x) : e233 x → e273 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2122 {x : ℕ → ℤ} (h : OddEvenBad x) : e233 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2123 {x : ℕ → ℤ} (h : OddEvenBad x) : e234 x → e235 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2124 {x : ℕ → ℤ} (h : OddEvenBad x) : e234 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2125 {x : ℕ → ℤ} (h : OddEvenBad x) : e236 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2126 {x : ℕ → ℤ} (h : OddEvenBad x) : e236 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2127 {x : ℕ → ℤ} (h : OddEvenBad x) : e236 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2128 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → e275 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2129 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → e277 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2130 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → e278 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2131 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → e279 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2132 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → e280 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2133 {x : ℕ → ℤ} (h : OddEvenBad x) : e237 x → e319 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2134 {x : ℕ → ℤ} (h : OddEvenBad x) : e238 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2135 {x : ℕ → ℤ} (h : OddEvenBad x) : e238 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2136 {x : ℕ → ℤ} (h : OddEvenBad x) : e238 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2137 {x : ℕ → ℤ} (h : OddEvenBad x) : e240 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2138 {x : ℕ → ℤ} (h : OddEvenBad x) : e240 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2139 {x : ℕ → ℤ} (h : OddEvenBad x) : e240 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2140 {x : ℕ → ℤ} (h : OddEvenBad x) : e240 x → e315 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2141 {x : ℕ → ℤ} (h : OddEvenBad x) : e241 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2142 {x : ℕ → ℤ} (h : OddEvenBad x) : e242 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2143 {x : ℕ → ℤ} (h : OddEvenBad x) : e243 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2144 {x : ℕ → ℤ} (h : OddEvenBad x) : e244 x → e248 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2145 {x : ℕ → ℤ} (h : OddEvenBad x) : e244 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega


end Erdos789.Ten
