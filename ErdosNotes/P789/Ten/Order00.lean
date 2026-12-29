import ErdosNotes.P789.Ten.Atoms

/-!
The displayed pairs or triples of equations contradict strict ordering.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c83 {x : ℕ → ℤ} (h : OddEvenBad x) : e1 x → e2 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c84 {x : ℕ → ℤ} (h : OddEvenBad x) : e2 x → e3 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c85 {x : ℕ → ℤ} (h : OddEvenBad x) : e2 x → e4 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c86 {x : ℕ → ℤ} (h : OddEvenBad x) : e3 x → e4 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c87 {x : ℕ → ℤ} (h : OddEvenBad x) : e4 x → e6 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c88 {x : ℕ → ℤ} (h : OddEvenBad x) : e4 x → e7 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c89 {x : ℕ → ℤ} (h : OddEvenBad x) : e6 x → e8 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c90 {x : ℕ → ℤ} (h : OddEvenBad x) : e6 x → e15 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c91 {x : ℕ → ℤ} (h : OddEvenBad x) : e7 x → e8 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c92 {x : ℕ → ℤ} (h : OddEvenBad x) : e7 x → e15 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c93 {x : ℕ → ℤ} (h : OddEvenBad x) : e8 x → e12 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c94 {x : ℕ → ℤ} (h : OddEvenBad x) : e8 x → e14 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c95 {x : ℕ → ℤ} (h : OddEvenBad x) : e9 x → e15 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c96 {x : ℕ → ℤ} (h : OddEvenBad x) : e12 x → e14 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c97 {x : ℕ → ℤ} (h : OddEvenBad x) : e12 x → e15 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c98 {x : ℕ → ℤ} (h : OddEvenBad x) : e21 x → e22 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c99 {x : ℕ → ℤ} (h : OddEvenBad x) : e21 x → e42 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c100 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e24 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c101 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e28 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c102 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e31 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c103 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e42 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c104 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e81 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c105 {x : ℕ → ℤ} (h : OddEvenBad x) : e22 x → e82 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c106 {x : ℕ → ℤ} (h : OddEvenBad x) : e23 x → e42 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c107 {x : ℕ → ℤ} (h : OddEvenBad x) : e24 x → e42 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c108 {x : ℕ → ℤ} (h : OddEvenBad x) : e25 x → e42 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c109 {x : ℕ → ℤ} (h : OddEvenBad x) : e26 x → e32 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c110 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e33 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c111 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e36 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c112 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e42 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c113 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e121 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c114 {x : ℕ → ℤ} (h : OddEvenBad x) : e27 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c115 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e30 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c116 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e34 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c117 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e37 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c118 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e39 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c119 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e40 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c120 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e42 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c121 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e44 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c122 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e81 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c123 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e85 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c124 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e121 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c125 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e225 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c126 {x : ℕ → ℤ} (h : OddEvenBad x) : e28 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c127 {x : ℕ → ℤ} (h : OddEvenBad x) : e29 x → e37 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c128 {x : ℕ → ℤ} (h : OddEvenBad x) : e29 x → e41 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c129 {x : ℕ → ℤ} (h : OddEvenBad x) : e29 x → e42 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c130 {x : ℕ → ℤ} (h : OddEvenBad x) : e29 x → e86 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c131 {x : ℕ → ℤ} (h : OddEvenBad x) : e29 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c132 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e31 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c133 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e33 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c134 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e36 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c135 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e42 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c136 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e81 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c137 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e83 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c138 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e121 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c139 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e123 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c140 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e127 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c141 {x : ℕ → ℤ} (h : OddEvenBad x) : e30 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c142 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e36 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c143 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e37 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c144 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e38 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c145 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e42 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c146 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e44 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c147 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e49 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c148 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e50 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c149 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e81 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c150 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e121 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c151 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e123 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c152 {x : ℕ → ℤ} (h : OddEvenBad x) : e31 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c153 {x : ℕ → ℤ} (h : OddEvenBad x) : e32 x → e81 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c154 {x : ℕ → ℤ} (h : OddEvenBad x) : e32 x → e83 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c155 {x : ℕ → ℤ} (h : OddEvenBad x) : e32 x → e121 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c156 {x : ℕ → ℤ} (h : OddEvenBad x) : e32 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c157 {x : ℕ → ℤ} (h : OddEvenBad x) : e33 x → e34 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c158 {x : ℕ → ℤ} (h : OddEvenBad x) : e33 x → e39 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c159 {x : ℕ → ℤ} (h : OddEvenBad x) : e34 x → e39 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c160 {x : ℕ → ℤ} (h : OddEvenBad x) : e34 x → e40 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c161 {x : ℕ → ℤ} (h : OddEvenBad x) : e34 x → e45 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c162 {x : ℕ → ℤ} (h : OddEvenBad x) : e34 x → e46 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c163 {x : ℕ → ℤ} (h : OddEvenBad x) : e34 x → e49 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c164 {x : ℕ → ℤ} (h : OddEvenBad x) : e35 x → e39 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c165 {x : ℕ → ℤ} (h : OddEvenBad x) : e36 x → e127 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c166 {x : ℕ → ℤ} (h : OddEvenBad x) : e36 x → e131 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c167 {x : ℕ → ℤ} (h : OddEvenBad x) : e37 x → e81 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c168 {x : ℕ → ℤ} (h : OddEvenBad x) : e37 x → e83 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c169 {x : ℕ → ℤ} (h : OddEvenBad x) : e37 x → e89 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c170 {x : ℕ → ℤ} (h : OddEvenBad x) : e37 x → e91 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c171 {x : ℕ → ℤ} (h : OddEvenBad x) : e37 x → e123 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c172 {x : ℕ → ℤ} (h : OddEvenBad x) : e37 x → e127 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c173 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e40 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c174 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e45 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c175 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e46 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c176 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e47 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c177 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e48 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c178 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e63 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c179 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e64 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c180 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e65 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c181 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e66 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c182 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e85 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c183 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e89 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c184 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e90 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c185 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e93 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c186 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e97 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c187 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e98 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c188 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e109 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c189 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e110 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c190 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e121 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c191 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e125 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c192 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e133 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c193 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e137 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c194 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e149 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c195 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e150 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c196 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e165 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c197 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e173 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c198 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e177 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c199 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e189 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c200 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e203 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c201 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e207 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c202 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e215 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c203 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e223 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c204 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e227 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c205 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e235 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c206 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e267 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c207 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e303 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c208 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e307 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c209 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e309 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c210 {x : ℕ → ℤ} (h : OddEvenBad x) : e39 x → e315 x → False :=
  fun a b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega


end Erdos789.Ten
