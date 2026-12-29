import ErdosNotes.P789.Ten.Atoms

/-!
The displayed pairs or triples of equations contradict strict ordering.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c2146 {x : ℕ → ℤ} (h : OddEvenBad x) : e245 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2147 {x : ℕ → ℤ} (h : OddEvenBad x) : e246 x → e256 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2148 {x : ℕ → ℤ} (h : OddEvenBad x) : e246 x → e296 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2149 {x : ℕ → ℤ} (h : OddEvenBad x) : e248 x → e250 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2150 {x : ℕ → ℤ} (h : OddEvenBad x) : e248 x → e254 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2151 {x : ℕ → ℤ} (h : OddEvenBad x) : e250 x → e256 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2152 {x : ℕ → ℤ} (h : OddEvenBad x) : e252 x → e292 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2153 {x : ℕ → ℤ} (h : OddEvenBad x) : e262 x → e264 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2154 {x : ℕ → ℤ} (h : OddEvenBad x) : e262 x → e282 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2155 {x : ℕ → ℤ} (h : OddEvenBad x) : e264 x → e268 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2156 {x : ℕ → ℤ} (h : OddEvenBad x) : e264 x → e270 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2157 {x : ℕ → ℤ} (h : OddEvenBad x) : e266 x → e282 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2158 {x : ℕ → ℤ} (h : OddEvenBad x) : e267 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2160 {x : ℕ → ℤ} (h : OddEvenBad x) : e268 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2161 {x : ℕ → ℤ} (h : OddEvenBad x) : e269 x → e271 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2162 {x : ℕ → ℤ} (h : OddEvenBad x) : e271 x → e273 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2163 {x : ℕ → ℤ} (h : OddEvenBad x) : e271 x → e287 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2164 {x : ℕ → ℤ} (h : OddEvenBad x) : e271 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2165 {x : ℕ → ℤ} (h : OddEvenBad x) : e271 x → e311 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2166 {x : ℕ → ℤ} (h : OddEvenBad x) : e272 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2167 {x : ℕ → ℤ} (h : OddEvenBad x) : e272 x → e311 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2168 {x : ℕ → ℤ} (h : OddEvenBad x) : e274 x → e311 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2169 {x : ℕ → ℤ} (h : OddEvenBad x) : e276 x → e296 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2170 {x : ℕ → ℤ} (h : OddEvenBad x) : e276 x → e301 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2171 {x : ℕ → ℤ} (h : OddEvenBad x) : e276 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2172 {x : ℕ → ℤ} (h : OddEvenBad x) : e278 x → e311 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2173 {x : ℕ → ℤ} (h : OddEvenBad x) : e280 x → e287 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2176 {x : ℕ → ℤ} (h : OddEvenBad x) : e281 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2177 {x : ℕ → ℤ} (h : OddEvenBad x) : e282 x → e302 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2178 {x : ℕ → ℤ} (h : OddEvenBad x) : e282 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2179 {x : ℕ → ℤ} (h : OddEvenBad x) : e283 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2180 {x : ℕ → ℤ} (h : OddEvenBad x) : e284 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2181 {x : ℕ → ℤ} (h : OddEvenBad x) : e285 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2182 {x : ℕ → ℤ} (h : OddEvenBad x) : e286 x → e290 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2183 {x : ℕ → ℤ} (h : OddEvenBad x) : e286 x → e296 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2184 {x : ℕ → ℤ} (h : OddEvenBad x) : e287 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2185 {x : ℕ → ℤ} (h : OddEvenBad x) : e287 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2186 {x : ℕ → ℤ} (h : OddEvenBad x) : e288 x → e296 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2187 {x : ℕ → ℤ} (h : OddEvenBad x) : e288 x → e298 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2188 {x : ℕ → ℤ} (h : OddEvenBad x) : e288 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2189 {x : ℕ → ℤ} (h : OddEvenBad x) : e288 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2190 {x : ℕ → ℤ} (h : OddEvenBad x) : e288 x → e312 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2191 {x : ℕ → ℤ} (h : OddEvenBad x) : e288 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2192 {x : ℕ → ℤ} (h : OddEvenBad x) : e289 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2193 {x : ℕ → ℤ} (h : OddEvenBad x) : e290 x → e296 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2194 {x : ℕ → ℤ} (h : OddEvenBad x) : e291 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2195 {x : ℕ → ℤ} (h : OddEvenBad x) : e291 x → e312 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2196 {x : ℕ → ℤ} (h : OddEvenBad x) : e291 x → e313 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2197 {x : ℕ → ℤ} (h : OddEvenBad x) : e291 x → e317 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2198 {x : ℕ → ℤ} (h : OddEvenBad x) : e291 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2199 {x : ℕ → ℤ} (h : OddEvenBad x) : e292 x → e312 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2200 {x : ℕ → ℤ} (h : OddEvenBad x) : e292 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2201 {x : ℕ → ℤ} (h : OddEvenBad x) : e293 x → e313 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2202 {x : ℕ → ℤ} (h : OddEvenBad x) : e293 x → e317 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2203 {x : ℕ → ℤ} (h : OddEvenBad x) : e294 x → e313 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2204 {x : ℕ → ℤ} (h : OddEvenBad x) : e295 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2205 {x : ℕ → ℤ} (h : OddEvenBad x) : e299 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2206 {x : ℕ → ℤ} (h : OddEvenBad x) : e300 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2207 {x : ℕ → ℤ} (h : OddEvenBad x) : e300 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2208 {x : ℕ → ℤ} (h : OddEvenBad x) : e301 x → e304 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2209 {x : ℕ → ℤ} (h : OddEvenBad x) : e301 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2210 {x : ℕ → ℤ} (h : OddEvenBad x) : e301 x → e316 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2211 {x : ℕ → ℤ} (h : OddEvenBad x) : e301 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2212 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → e304 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2213 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → e306 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2214 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2215 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → e310 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2216 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → e312 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2217 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → e314 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2218 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → e316 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2219 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → e318 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2220 {x : ℕ → ℤ} (h : OddEvenBad x) : e302 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2221 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2222 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → e311 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2223 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → e312 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2224 {x : ℕ → ℤ} (h : OddEvenBad x) : e303 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2225 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → e306 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2226 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → e308 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2227 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → e310 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2228 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → e312 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2229 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → e314 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2230 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → e316 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2231 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → e318 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2232 {x : ℕ → ℤ} (h : OddEvenBad x) : e304 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2233 {x : ℕ → ℤ} (h : OddEvenBad x) : e305 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2234 {x : ℕ → ℤ} (h : OddEvenBad x) : e306 x → e310 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2235 {x : ℕ → ℤ} (h : OddEvenBad x) : e306 x → e316 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2236 {x : ℕ → ℤ} (h : OddEvenBad x) : e306 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2237 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → e316 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2238 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → e318 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2239 {x : ℕ → ℤ} (h : OddEvenBad x) : e307 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2240 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2241 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e310 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2242 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e312 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2243 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e314 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2244 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e316 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2245 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e318 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2246 {x : ℕ → ℤ} (h : OddEvenBad x) : e308 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2247 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → e316 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2248 {x : ℕ → ℤ} (h : OddEvenBad x) : e309 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2249 {x : ℕ → ℤ} (h : OddEvenBad x) : e310 x → e316 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2250 {x : ℕ → ℤ} (h : OddEvenBad x) : e310 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2251 {x : ℕ → ℤ} (h : OddEvenBad x) : e311 x → e313 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2252 {x : ℕ → ℤ} (h : OddEvenBad x) : e313 x → e317 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2253 {x : ℕ → ℤ} (h : OddEvenBad x) : e315 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2254 {x : ℕ → ℤ} (h : OddEvenBad x) : e316 x → e320 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2255 {x : ℕ → ℤ} (h : OddEvenBad x) : e317 x → e319 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2256 {x : ℕ → ℤ} (h : OddEvenBad x) : e1 x → e53 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2257 {x : ℕ → ℤ} (h : OddEvenBad x) : e1 x → e77 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2258 {x : ℕ → ℤ} (h : OddEvenBad x) : e2 x → e39 x → e216 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2259 {x : ℕ → ℤ} (h : OddEvenBad x) : e2 x → e40 x → e96 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2260 {x : ℕ → ℤ} (h : OddEvenBad x) : e2 x → e53 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2261 {x : ℕ → ℤ} (h : OddEvenBad x) : e3 x → e53 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2262 {x : ℕ → ℤ} (h : OddEvenBad x) : e3 x → e77 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2263 {x : ℕ → ℤ} (h : OddEvenBad x) : e4 x → e43 x → e151 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2264 {x : ℕ → ℤ} (h : OddEvenBad x) : e4 x → e53 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2265 {x : ℕ → ℤ} (h : OddEvenBad x) : e4 x → e77 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2266 {x : ℕ → ℤ} (h : OddEvenBad x) : e5 x → e53 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2267 {x : ℕ → ℤ} (h : OddEvenBad x) : e5 x → e77 x → e157 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2268 {x : ℕ → ℤ} (h : OddEvenBad x) : e8 x → e43 x → e244 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2269 {x : ℕ → ℤ} (h : OddEvenBad x) : e8 x → e81 x → e151 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2270 {x : ℕ → ℤ} (h : OddEvenBad x) : e8 x → e113 x → e252 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2271 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e30 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2272 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e83 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2273 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e85 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2274 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e87 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2275 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e93 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2276 {x : ℕ → ℤ} (h : OddEvenBad x) : e10 x → e93 x → e312 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega


end Erdos789.Ten
