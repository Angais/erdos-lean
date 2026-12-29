import ErdosNotes.P789.Ten.Prelude

/-!
These 320 equalities describe possible collisions for the sorted ten terms.
Each clause asserts that its equations cannot all fail. The generated proof
uses only the 82 positive clauses needed by the final derivation.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem no5 {a1 a2 a3 a4 a5 : Prop} (d : a1 ∨ a2 ∨ a3 ∨ a4 ∨ a5) :
    (¬ a1) → (¬ a2) → (¬ a3) → (¬ a4) → (¬ a5) → False :=
  fun h1 h2 h3 h4 h5 =>
    Or.elim d h1 fun d => Or.elim d h2 fun d => Or.elim d h3 fun d => Or.elim d h4 fun d => h5 d

theorem no18 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : Prop} (d : a1 ∨ a2 ∨ a3 ∨ a4 ∨ a5 ∨ a6 ∨ a7 ∨ a8 ∨ a9 ∨ a10 ∨ a11 ∨ a12 ∨ a13 ∨ a14 ∨ a15 ∨ a16 ∨ a17 ∨ a18) :
    (¬ a1) → (¬ a2) → (¬ a3) → (¬ a4) → (¬ a5) → (¬ a6) → (¬ a7) → (¬ a8) → (¬ a9) → (¬ a10) → (¬ a11) → (¬ a12) → (¬ a13) → (¬ a14) → (¬ a15) → (¬ a16) → (¬ a17) → (¬ a18) → False :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
    Or.elim d h1 fun d => Or.elim d h2 fun d => Or.elim d h3 fun d => Or.elim d h4 fun d => Or.elim d h5 fun d => Or.elim d h6 fun d => Or.elim d h7 fun d => Or.elim d h8 fun d => Or.elim d h9 fun d => Or.elim d h10 fun d => Or.elim d h11 fun d => Or.elim d h12 fun d => Or.elim d h13 fun d => Or.elim d h14 fun d => Or.elim d h15 fun d => Or.elim d h16 fun d => Or.elim d h17 fun d => h18 d

abbrev e1 (x : ℕ → ℤ) := x 0 + x 1 = x 2
abbrev e2 (x : ℕ → ℤ) := x 0 + x 1 = x 3
abbrev e3 (x : ℕ → ℤ) := x 0 + x 2 = x 3
abbrev e4 (x : ℕ → ℤ) := x 1 + x 2 = x 3
abbrev e5 (x : ℕ → ℤ) := x 0 + x 1 + x 2 = x 3
abbrev e6 (x : ℕ → ℤ) := x 0 + x 1 = x 4
abbrev e7 (x : ℕ → ℤ) := x 0 + x 2 = x 4
abbrev e8 (x : ℕ → ℤ) := x 1 + x 2 = x 4
abbrev e9 (x : ℕ → ℤ) := x 0 + x 1 + x 2 = x 4
abbrev e10 (x : ℕ → ℤ) := x 0 + x 3 = x 4
abbrev e11 (x : ℕ → ℤ) := x 1 + x 3 = x 4
abbrev e12 (x : ℕ → ℤ) := x 0 + x 1 + x 3 = x 4
abbrev e13 (x : ℕ → ℤ) := x 2 + x 3 = x 4
abbrev e14 (x : ℕ → ℤ) := x 0 + x 2 + x 3 = x 4
abbrev e15 (x : ℕ → ℤ) := x 1 + x 2 + x 3 = x 4
abbrev e16 (x : ℕ → ℤ) := x 5 + x 6 + x 7 = x 8
abbrev e17 (x : ℕ → ℤ) := x 5 + x 6 + x 7 = x 9
abbrev e18 (x : ℕ → ℤ) := x 5 + x 6 + x 8 = x 9
abbrev e19 (x : ℕ → ℤ) := x 5 + x 7 + x 8 = x 9
abbrev e20 (x : ℕ → ℤ) := x 6 + x 7 + x 8 = x 9
abbrev e21 (x : ℕ → ℤ) := x 6 - x 5 = x 0
abbrev e22 (x : ℕ → ℤ) := x 6 - x 5 = x 1
abbrev e23 (x : ℕ → ℤ) := x 6 - x 5 = x 0 + x 1
abbrev e24 (x : ℕ → ℤ) := x 5 + x 6 = x 0
abbrev e25 (x : ℕ → ℤ) := x 5 + x 6 = x 1
abbrev e26 (x : ℕ → ℤ) := x 5 + x 6 = x 1 - x 0
abbrev e27 (x : ℕ → ℤ) := x 7 - x 5 = x 0
abbrev e28 (x : ℕ → ℤ) := x 7 - x 5 = x 1
abbrev e29 (x : ℕ → ℤ) := x 7 - x 5 = x 0 + x 1
abbrev e30 (x : ℕ → ℤ) := x 5 + x 7 = x 0
abbrev e31 (x : ℕ → ℤ) := x 5 + x 7 = x 1
abbrev e32 (x : ℕ → ℤ) := x 5 + x 7 = x 1 - x 0
abbrev e33 (x : ℕ → ℤ) := x 7 - x 6 = x 0
abbrev e34 (x : ℕ → ℤ) := x 7 - x 6 = x 1
abbrev e35 (x : ℕ → ℤ) := x 7 - x 6 = x 0 + x 1
abbrev e36 (x : ℕ → ℤ) := x 6 + x 7 = x 0
abbrev e37 (x : ℕ → ℤ) := x 6 + x 7 = x 1
abbrev e38 (x : ℕ → ℤ) := x 6 + x 7 = x 1 - x 0
abbrev e39 (x : ℕ → ℤ) := x 8 - x 5 = x 0
abbrev e40 (x : ℕ → ℤ) := x 8 - x 5 = x 1
abbrev e41 (x : ℕ → ℤ) := x 8 - x 5 = x 0 + x 1
abbrev e42 (x : ℕ → ℤ) := x 5 + x 8 = x 0
abbrev e43 (x : ℕ → ℤ) := x 5 + x 8 = x 1
abbrev e44 (x : ℕ → ℤ) := x 5 + x 8 = x 1 - x 0
abbrev e45 (x : ℕ → ℤ) := x 8 - x 6 = x 0
abbrev e46 (x : ℕ → ℤ) := x 8 - x 6 = x 1
abbrev e47 (x : ℕ → ℤ) := x 8 - x 6 = x 0 + x 1
abbrev e48 (x : ℕ → ℤ) := x 6 + x 8 = x 0
abbrev e49 (x : ℕ → ℤ) := x 6 + x 8 = x 1
abbrev e50 (x : ℕ → ℤ) := x 6 + x 8 = x 1 - x 0
abbrev e51 (x : ℕ → ℤ) := x 9 - x 5 = x 0
abbrev e52 (x : ℕ → ℤ) := x 9 - x 5 = x 1
abbrev e53 (x : ℕ → ℤ) := x 9 - x 5 = x 0 + x 1
abbrev e54 (x : ℕ → ℤ) := x 5 + x 9 = x 0
abbrev e55 (x : ℕ → ℤ) := x 5 + x 9 = x 1
abbrev e56 (x : ℕ → ℤ) := x 5 + x 9 = x 1 - x 0
abbrev e57 (x : ℕ → ℤ) := x 9 - x 6 = x 0
abbrev e58 (x : ℕ → ℤ) := x 9 - x 6 = x 1
abbrev e59 (x : ℕ → ℤ) := x 9 - x 6 = x 0 + x 1
abbrev e60 (x : ℕ → ℤ) := x 6 + x 9 = x 0
abbrev e61 (x : ℕ → ℤ) := x 6 + x 9 = x 1
abbrev e62 (x : ℕ → ℤ) := x 6 + x 9 = x 1 - x 0
abbrev e63 (x : ℕ → ℤ) := x 8 - x 7 = x 0
abbrev e64 (x : ℕ → ℤ) := x 8 - x 7 = x 1
abbrev e65 (x : ℕ → ℤ) := x 8 - x 7 = x 0 + x 1
abbrev e66 (x : ℕ → ℤ) := x 7 + x 8 = x 0
abbrev e67 (x : ℕ → ℤ) := x 7 + x 8 = x 1
abbrev e68 (x : ℕ → ℤ) := x 7 + x 8 = x 1 - x 0
abbrev e69 (x : ℕ → ℤ) := x 9 - x 7 = x 0
abbrev e70 (x : ℕ → ℤ) := x 9 - x 7 = x 1
abbrev e71 (x : ℕ → ℤ) := x 9 - x 7 = x 0 + x 1
abbrev e72 (x : ℕ → ℤ) := x 7 + x 9 = x 0
abbrev e73 (x : ℕ → ℤ) := x 7 + x 9 = x 1
abbrev e74 (x : ℕ → ℤ) := x 7 + x 9 = x 1 - x 0
abbrev e75 (x : ℕ → ℤ) := x 9 - x 8 = x 0
abbrev e76 (x : ℕ → ℤ) := x 9 - x 8 = x 1
abbrev e77 (x : ℕ → ℤ) := x 9 - x 8 = x 0 + x 1
abbrev e78 (x : ℕ → ℤ) := x 8 + x 9 = x 0
abbrev e79 (x : ℕ → ℤ) := x 8 + x 9 = x 1
abbrev e80 (x : ℕ → ℤ) := x 8 + x 9 = x 1 - x 0
abbrev e81 (x : ℕ → ℤ) := x 6 - x 5 = x 2
abbrev e82 (x : ℕ → ℤ) := x 6 - x 5 = x 0 + x 2
abbrev e83 (x : ℕ → ℤ) := x 5 + x 6 = x 2
abbrev e84 (x : ℕ → ℤ) := x 5 + x 6 = x 2 - x 0
abbrev e85 (x : ℕ → ℤ) := x 7 - x 5 = x 2
abbrev e86 (x : ℕ → ℤ) := x 7 - x 5 = x 0 + x 2
abbrev e87 (x : ℕ → ℤ) := x 5 + x 7 = x 2
abbrev e88 (x : ℕ → ℤ) := x 5 + x 7 = x 2 - x 0
abbrev e89 (x : ℕ → ℤ) := x 7 - x 6 = x 2
abbrev e90 (x : ℕ → ℤ) := x 7 - x 6 = x 0 + x 2
abbrev e91 (x : ℕ → ℤ) := x 6 + x 7 = x 2
abbrev e92 (x : ℕ → ℤ) := x 6 + x 7 = x 2 - x 0
abbrev e93 (x : ℕ → ℤ) := x 8 - x 5 = x 2
abbrev e94 (x : ℕ → ℤ) := x 8 - x 5 = x 0 + x 2
abbrev e95 (x : ℕ → ℤ) := x 5 + x 8 = x 2
abbrev e96 (x : ℕ → ℤ) := x 5 + x 8 = x 2 - x 0
abbrev e97 (x : ℕ → ℤ) := x 8 - x 6 = x 2
abbrev e98 (x : ℕ → ℤ) := x 8 - x 6 = x 0 + x 2
abbrev e99 (x : ℕ → ℤ) := x 6 + x 8 = x 2
abbrev e100 (x : ℕ → ℤ) := x 6 + x 8 = x 2 - x 0
abbrev e101 (x : ℕ → ℤ) := x 9 - x 5 = x 2
abbrev e102 (x : ℕ → ℤ) := x 9 - x 5 = x 0 + x 2
abbrev e103 (x : ℕ → ℤ) := x 5 + x 9 = x 2
abbrev e104 (x : ℕ → ℤ) := x 5 + x 9 = x 2 - x 0
abbrev e105 (x : ℕ → ℤ) := x 9 - x 6 = x 2
abbrev e106 (x : ℕ → ℤ) := x 9 - x 6 = x 0 + x 2
abbrev e107 (x : ℕ → ℤ) := x 6 + x 9 = x 2
abbrev e108 (x : ℕ → ℤ) := x 6 + x 9 = x 2 - x 0
abbrev e109 (x : ℕ → ℤ) := x 8 - x 7 = x 2
abbrev e110 (x : ℕ → ℤ) := x 8 - x 7 = x 0 + x 2
abbrev e111 (x : ℕ → ℤ) := x 7 + x 8 = x 2
abbrev e112 (x : ℕ → ℤ) := x 7 + x 8 = x 2 - x 0
abbrev e113 (x : ℕ → ℤ) := x 9 - x 7 = x 2
abbrev e114 (x : ℕ → ℤ) := x 9 - x 7 = x 0 + x 2
abbrev e115 (x : ℕ → ℤ) := x 7 + x 9 = x 2
abbrev e116 (x : ℕ → ℤ) := x 7 + x 9 = x 2 - x 0
abbrev e117 (x : ℕ → ℤ) := x 9 - x 8 = x 2
abbrev e118 (x : ℕ → ℤ) := x 9 - x 8 = x 0 + x 2
abbrev e119 (x : ℕ → ℤ) := x 8 + x 9 = x 2
abbrev e120 (x : ℕ → ℤ) := x 8 + x 9 = x 2 - x 0
abbrev e121 (x : ℕ → ℤ) := x 6 - x 5 = x 3
abbrev e122 (x : ℕ → ℤ) := x 6 - x 5 = x 0 + x 3
abbrev e123 (x : ℕ → ℤ) := x 5 + x 6 = x 3
abbrev e124 (x : ℕ → ℤ) := x 5 + x 6 = x 3 - x 0
abbrev e125 (x : ℕ → ℤ) := x 7 - x 5 = x 3
abbrev e126 (x : ℕ → ℤ) := x 7 - x 5 = x 0 + x 3
abbrev e127 (x : ℕ → ℤ) := x 5 + x 7 = x 3
abbrev e128 (x : ℕ → ℤ) := x 5 + x 7 = x 3 - x 0
abbrev e129 (x : ℕ → ℤ) := x 7 - x 6 = x 3
abbrev e130 (x : ℕ → ℤ) := x 7 - x 6 = x 0 + x 3
abbrev e131 (x : ℕ → ℤ) := x 6 + x 7 = x 3
abbrev e132 (x : ℕ → ℤ) := x 6 + x 7 = x 3 - x 0
abbrev e133 (x : ℕ → ℤ) := x 8 - x 5 = x 3
abbrev e134 (x : ℕ → ℤ) := x 8 - x 5 = x 0 + x 3
abbrev e135 (x : ℕ → ℤ) := x 5 + x 8 = x 3
abbrev e136 (x : ℕ → ℤ) := x 5 + x 8 = x 3 - x 0
abbrev e137 (x : ℕ → ℤ) := x 8 - x 6 = x 3
abbrev e138 (x : ℕ → ℤ) := x 8 - x 6 = x 0 + x 3
abbrev e139 (x : ℕ → ℤ) := x 6 + x 8 = x 3
abbrev e140 (x : ℕ → ℤ) := x 6 + x 8 = x 3 - x 0
abbrev e141 (x : ℕ → ℤ) := x 9 - x 5 = x 3
abbrev e142 (x : ℕ → ℤ) := x 9 - x 5 = x 0 + x 3
abbrev e143 (x : ℕ → ℤ) := x 5 + x 9 = x 3
abbrev e144 (x : ℕ → ℤ) := x 5 + x 9 = x 3 - x 0
abbrev e145 (x : ℕ → ℤ) := x 9 - x 6 = x 3
abbrev e146 (x : ℕ → ℤ) := x 9 - x 6 = x 0 + x 3
abbrev e147 (x : ℕ → ℤ) := x 6 + x 9 = x 3
abbrev e148 (x : ℕ → ℤ) := x 6 + x 9 = x 3 - x 0
abbrev e149 (x : ℕ → ℤ) := x 8 - x 7 = x 3
abbrev e150 (x : ℕ → ℤ) := x 8 - x 7 = x 0 + x 3
abbrev e151 (x : ℕ → ℤ) := x 7 + x 8 = x 3
abbrev e152 (x : ℕ → ℤ) := x 7 + x 8 = x 3 - x 0
abbrev e153 (x : ℕ → ℤ) := x 9 - x 7 = x 3
abbrev e154 (x : ℕ → ℤ) := x 9 - x 7 = x 0 + x 3
abbrev e155 (x : ℕ → ℤ) := x 7 + x 9 = x 3
abbrev e156 (x : ℕ → ℤ) := x 7 + x 9 = x 3 - x 0
abbrev e157 (x : ℕ → ℤ) := x 9 - x 8 = x 3
abbrev e158 (x : ℕ → ℤ) := x 9 - x 8 = x 0 + x 3
abbrev e159 (x : ℕ → ℤ) := x 8 + x 9 = x 3
abbrev e160 (x : ℕ → ℤ) := x 8 + x 9 = x 3 - x 0
abbrev e161 (x : ℕ → ℤ) := x 6 - x 5 = x 4
abbrev e162 (x : ℕ → ℤ) := x 6 - x 5 = x 0 + x 4
abbrev e163 (x : ℕ → ℤ) := x 5 + x 6 = x 4
abbrev e164 (x : ℕ → ℤ) := x 5 + x 6 = x 4 - x 0
abbrev e165 (x : ℕ → ℤ) := x 7 - x 5 = x 4
abbrev e166 (x : ℕ → ℤ) := x 7 - x 5 = x 0 + x 4
abbrev e167 (x : ℕ → ℤ) := x 5 + x 7 = x 4
abbrev e168 (x : ℕ → ℤ) := x 5 + x 7 = x 4 - x 0
abbrev e169 (x : ℕ → ℤ) := x 7 - x 6 = x 4
abbrev e170 (x : ℕ → ℤ) := x 7 - x 6 = x 0 + x 4
abbrev e171 (x : ℕ → ℤ) := x 6 + x 7 = x 4
abbrev e172 (x : ℕ → ℤ) := x 6 + x 7 = x 4 - x 0
abbrev e173 (x : ℕ → ℤ) := x 8 - x 5 = x 4
abbrev e174 (x : ℕ → ℤ) := x 8 - x 5 = x 0 + x 4
abbrev e175 (x : ℕ → ℤ) := x 5 + x 8 = x 4
abbrev e176 (x : ℕ → ℤ) := x 5 + x 8 = x 4 - x 0
abbrev e177 (x : ℕ → ℤ) := x 8 - x 6 = x 4
abbrev e178 (x : ℕ → ℤ) := x 8 - x 6 = x 0 + x 4
abbrev e179 (x : ℕ → ℤ) := x 6 + x 8 = x 4
abbrev e180 (x : ℕ → ℤ) := x 6 + x 8 = x 4 - x 0
abbrev e181 (x : ℕ → ℤ) := x 9 - x 5 = x 4
abbrev e182 (x : ℕ → ℤ) := x 9 - x 5 = x 0 + x 4
abbrev e183 (x : ℕ → ℤ) := x 5 + x 9 = x 4
abbrev e184 (x : ℕ → ℤ) := x 5 + x 9 = x 4 - x 0
abbrev e185 (x : ℕ → ℤ) := x 9 - x 6 = x 4
abbrev e186 (x : ℕ → ℤ) := x 9 - x 6 = x 0 + x 4
abbrev e187 (x : ℕ → ℤ) := x 6 + x 9 = x 4
abbrev e188 (x : ℕ → ℤ) := x 6 + x 9 = x 4 - x 0
abbrev e189 (x : ℕ → ℤ) := x 8 - x 7 = x 4
abbrev e190 (x : ℕ → ℤ) := x 8 - x 7 = x 0 + x 4
abbrev e191 (x : ℕ → ℤ) := x 7 + x 8 = x 4
abbrev e192 (x : ℕ → ℤ) := x 7 + x 8 = x 4 - x 0
abbrev e193 (x : ℕ → ℤ) := x 9 - x 7 = x 4
abbrev e194 (x : ℕ → ℤ) := x 9 - x 7 = x 0 + x 4
abbrev e195 (x : ℕ → ℤ) := x 7 + x 9 = x 4
abbrev e196 (x : ℕ → ℤ) := x 7 + x 9 = x 4 - x 0
abbrev e197 (x : ℕ → ℤ) := x 9 - x 8 = x 4
abbrev e198 (x : ℕ → ℤ) := x 9 - x 8 = x 0 + x 4
abbrev e199 (x : ℕ → ℤ) := x 8 + x 9 = x 4
abbrev e200 (x : ℕ → ℤ) := x 8 + x 9 = x 4 - x 0
abbrev e201 (x : ℕ → ℤ) := x 6 - x 5 = x 1 + x 2
abbrev e202 (x : ℕ → ℤ) := x 5 + x 6 = x 2 - x 1
abbrev e203 (x : ℕ → ℤ) := x 7 - x 5 = x 1 + x 2
abbrev e204 (x : ℕ → ℤ) := x 5 + x 7 = x 2 - x 1
abbrev e205 (x : ℕ → ℤ) := x 7 - x 6 = x 1 + x 2
abbrev e206 (x : ℕ → ℤ) := x 6 + x 7 = x 2 - x 1
abbrev e207 (x : ℕ → ℤ) := x 8 - x 5 = x 1 + x 2
abbrev e208 (x : ℕ → ℤ) := x 5 + x 8 = x 2 - x 1
abbrev e209 (x : ℕ → ℤ) := x 8 - x 6 = x 1 + x 2
abbrev e210 (x : ℕ → ℤ) := x 6 + x 8 = x 2 - x 1
abbrev e211 (x : ℕ → ℤ) := x 9 - x 5 = x 1 + x 2
abbrev e212 (x : ℕ → ℤ) := x 5 + x 9 = x 2 - x 1
abbrev e213 (x : ℕ → ℤ) := x 9 - x 6 = x 1 + x 2
abbrev e214 (x : ℕ → ℤ) := x 6 + x 9 = x 2 - x 1
abbrev e215 (x : ℕ → ℤ) := x 8 - x 7 = x 1 + x 2
abbrev e216 (x : ℕ → ℤ) := x 7 + x 8 = x 2 - x 1
abbrev e217 (x : ℕ → ℤ) := x 9 - x 7 = x 1 + x 2
abbrev e218 (x : ℕ → ℤ) := x 7 + x 9 = x 2 - x 1
abbrev e219 (x : ℕ → ℤ) := x 9 - x 8 = x 1 + x 2
abbrev e220 (x : ℕ → ℤ) := x 8 + x 9 = x 2 - x 1
abbrev e221 (x : ℕ → ℤ) := x 6 - x 5 = x 1 + x 3
abbrev e222 (x : ℕ → ℤ) := x 5 + x 6 = x 3 - x 1
abbrev e223 (x : ℕ → ℤ) := x 7 - x 5 = x 1 + x 3
abbrev e224 (x : ℕ → ℤ) := x 5 + x 7 = x 3 - x 1
abbrev e225 (x : ℕ → ℤ) := x 7 - x 6 = x 1 + x 3
abbrev e226 (x : ℕ → ℤ) := x 6 + x 7 = x 3 - x 1
abbrev e227 (x : ℕ → ℤ) := x 8 - x 5 = x 1 + x 3
abbrev e228 (x : ℕ → ℤ) := x 5 + x 8 = x 3 - x 1
abbrev e229 (x : ℕ → ℤ) := x 8 - x 6 = x 1 + x 3
abbrev e230 (x : ℕ → ℤ) := x 6 + x 8 = x 3 - x 1
abbrev e231 (x : ℕ → ℤ) := x 9 - x 5 = x 1 + x 3
abbrev e232 (x : ℕ → ℤ) := x 5 + x 9 = x 3 - x 1
abbrev e233 (x : ℕ → ℤ) := x 9 - x 6 = x 1 + x 3
abbrev e234 (x : ℕ → ℤ) := x 6 + x 9 = x 3 - x 1
abbrev e235 (x : ℕ → ℤ) := x 8 - x 7 = x 1 + x 3
abbrev e236 (x : ℕ → ℤ) := x 7 + x 8 = x 3 - x 1
abbrev e237 (x : ℕ → ℤ) := x 9 - x 7 = x 1 + x 3
abbrev e238 (x : ℕ → ℤ) := x 7 + x 9 = x 3 - x 1
abbrev e239 (x : ℕ → ℤ) := x 9 - x 8 = x 1 + x 3
abbrev e240 (x : ℕ → ℤ) := x 8 + x 9 = x 3 - x 1
abbrev e241 (x : ℕ → ℤ) := x 6 - x 5 = x 1 + x 4
abbrev e242 (x : ℕ → ℤ) := x 5 + x 6 = x 4 - x 1
abbrev e243 (x : ℕ → ℤ) := x 7 - x 5 = x 1 + x 4
abbrev e244 (x : ℕ → ℤ) := x 5 + x 7 = x 4 - x 1
abbrev e245 (x : ℕ → ℤ) := x 7 - x 6 = x 1 + x 4
abbrev e246 (x : ℕ → ℤ) := x 6 + x 7 = x 4 - x 1
abbrev e247 (x : ℕ → ℤ) := x 8 - x 5 = x 1 + x 4
abbrev e248 (x : ℕ → ℤ) := x 5 + x 8 = x 4 - x 1
abbrev e249 (x : ℕ → ℤ) := x 8 - x 6 = x 1 + x 4
abbrev e250 (x : ℕ → ℤ) := x 6 + x 8 = x 4 - x 1
abbrev e251 (x : ℕ → ℤ) := x 9 - x 5 = x 1 + x 4
abbrev e252 (x : ℕ → ℤ) := x 5 + x 9 = x 4 - x 1
abbrev e253 (x : ℕ → ℤ) := x 9 - x 6 = x 1 + x 4
abbrev e254 (x : ℕ → ℤ) := x 6 + x 9 = x 4 - x 1
abbrev e255 (x : ℕ → ℤ) := x 8 - x 7 = x 1 + x 4
abbrev e256 (x : ℕ → ℤ) := x 7 + x 8 = x 4 - x 1
abbrev e257 (x : ℕ → ℤ) := x 9 - x 7 = x 1 + x 4
abbrev e258 (x : ℕ → ℤ) := x 7 + x 9 = x 4 - x 1
abbrev e259 (x : ℕ → ℤ) := x 9 - x 8 = x 1 + x 4
abbrev e260 (x : ℕ → ℤ) := x 8 + x 9 = x 4 - x 1
abbrev e261 (x : ℕ → ℤ) := x 6 - x 5 = x 2 + x 3
abbrev e262 (x : ℕ → ℤ) := x 5 + x 6 = x 3 - x 2
abbrev e263 (x : ℕ → ℤ) := x 7 - x 5 = x 2 + x 3
abbrev e264 (x : ℕ → ℤ) := x 5 + x 7 = x 3 - x 2
abbrev e265 (x : ℕ → ℤ) := x 7 - x 6 = x 2 + x 3
abbrev e266 (x : ℕ → ℤ) := x 6 + x 7 = x 3 - x 2
abbrev e267 (x : ℕ → ℤ) := x 8 - x 5 = x 2 + x 3
abbrev e268 (x : ℕ → ℤ) := x 5 + x 8 = x 3 - x 2
abbrev e269 (x : ℕ → ℤ) := x 8 - x 6 = x 2 + x 3
abbrev e270 (x : ℕ → ℤ) := x 6 + x 8 = x 3 - x 2
abbrev e271 (x : ℕ → ℤ) := x 9 - x 5 = x 2 + x 3
abbrev e272 (x : ℕ → ℤ) := x 5 + x 9 = x 3 - x 2
abbrev e273 (x : ℕ → ℤ) := x 9 - x 6 = x 2 + x 3
abbrev e274 (x : ℕ → ℤ) := x 6 + x 9 = x 3 - x 2
abbrev e275 (x : ℕ → ℤ) := x 8 - x 7 = x 2 + x 3
abbrev e276 (x : ℕ → ℤ) := x 7 + x 8 = x 3 - x 2
abbrev e277 (x : ℕ → ℤ) := x 9 - x 7 = x 2 + x 3
abbrev e278 (x : ℕ → ℤ) := x 7 + x 9 = x 3 - x 2
abbrev e279 (x : ℕ → ℤ) := x 9 - x 8 = x 2 + x 3
abbrev e280 (x : ℕ → ℤ) := x 8 + x 9 = x 3 - x 2
abbrev e281 (x : ℕ → ℤ) := x 6 - x 5 = x 2 + x 4
abbrev e282 (x : ℕ → ℤ) := x 5 + x 6 = x 4 - x 2
abbrev e283 (x : ℕ → ℤ) := x 7 - x 5 = x 2 + x 4
abbrev e284 (x : ℕ → ℤ) := x 5 + x 7 = x 4 - x 2
abbrev e285 (x : ℕ → ℤ) := x 7 - x 6 = x 2 + x 4
abbrev e286 (x : ℕ → ℤ) := x 6 + x 7 = x 4 - x 2
abbrev e287 (x : ℕ → ℤ) := x 8 - x 5 = x 2 + x 4
abbrev e288 (x : ℕ → ℤ) := x 5 + x 8 = x 4 - x 2
abbrev e289 (x : ℕ → ℤ) := x 8 - x 6 = x 2 + x 4
abbrev e290 (x : ℕ → ℤ) := x 6 + x 8 = x 4 - x 2
abbrev e291 (x : ℕ → ℤ) := x 9 - x 5 = x 2 + x 4
abbrev e292 (x : ℕ → ℤ) := x 5 + x 9 = x 4 - x 2
abbrev e293 (x : ℕ → ℤ) := x 9 - x 6 = x 2 + x 4
abbrev e294 (x : ℕ → ℤ) := x 6 + x 9 = x 4 - x 2
abbrev e295 (x : ℕ → ℤ) := x 8 - x 7 = x 2 + x 4
abbrev e296 (x : ℕ → ℤ) := x 7 + x 8 = x 4 - x 2
abbrev e297 (x : ℕ → ℤ) := x 9 - x 7 = x 2 + x 4
abbrev e298 (x : ℕ → ℤ) := x 7 + x 9 = x 4 - x 2
abbrev e299 (x : ℕ → ℤ) := x 9 - x 8 = x 2 + x 4
abbrev e300 (x : ℕ → ℤ) := x 8 + x 9 = x 4 - x 2
abbrev e301 (x : ℕ → ℤ) := x 6 - x 5 = x 3 + x 4
abbrev e302 (x : ℕ → ℤ) := x 5 + x 6 = x 4 - x 3
abbrev e303 (x : ℕ → ℤ) := x 7 - x 5 = x 3 + x 4
abbrev e304 (x : ℕ → ℤ) := x 5 + x 7 = x 4 - x 3
abbrev e305 (x : ℕ → ℤ) := x 7 - x 6 = x 3 + x 4
abbrev e306 (x : ℕ → ℤ) := x 6 + x 7 = x 4 - x 3
abbrev e307 (x : ℕ → ℤ) := x 8 - x 5 = x 3 + x 4
abbrev e308 (x : ℕ → ℤ) := x 5 + x 8 = x 4 - x 3
abbrev e309 (x : ℕ → ℤ) := x 8 - x 6 = x 3 + x 4
abbrev e310 (x : ℕ → ℤ) := x 6 + x 8 = x 4 - x 3
abbrev e311 (x : ℕ → ℤ) := x 9 - x 5 = x 3 + x 4
abbrev e312 (x : ℕ → ℤ) := x 5 + x 9 = x 4 - x 3
abbrev e313 (x : ℕ → ℤ) := x 9 - x 6 = x 3 + x 4
abbrev e314 (x : ℕ → ℤ) := x 6 + x 9 = x 4 - x 3
abbrev e315 (x : ℕ → ℤ) := x 8 - x 7 = x 3 + x 4
abbrev e316 (x : ℕ → ℤ) := x 7 + x 8 = x 4 - x 3
abbrev e317 (x : ℕ → ℤ) := x 9 - x 7 = x 3 + x 4
abbrev e318 (x : ℕ → ℤ) := x 7 + x 9 = x 4 - x 3
abbrev e319 (x : ℕ → ℤ) := x 9 - x 8 = x 3 + x 4
abbrev e320 (x : ℕ → ℤ) := x 8 + x 9 = x 4 - x 3

theorem c1 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e1 x) → (¬ e2 x) → (¬ e3 x) → (¬ e4 x) → (¬ e5 x) → False :=
  no5 (four_even h 0 1 2 3 (by decide))

theorem c2 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e1 x) → (¬ e6 x) → (¬ e7 x) → (¬ e8 x) → (¬ e9 x) → False :=
  no5 (four_even h 0 1 2 4 (by decide))

theorem c3 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e2 x) → (¬ e6 x) → (¬ e10 x) → (¬ e11 x) → (¬ e12 x) → False :=
  no5 (four_even h 0 1 3 4 (by decide))

theorem c4 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e3 x) → (¬ e7 x) → (¬ e10 x) → (¬ e13 x) → (¬ e14 x) → False :=
  no5 (four_even h 0 2 3 4 (by decide))

theorem c5 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e4 x) → (¬ e8 x) → (¬ e11 x) → (¬ e13 x) → (¬ e15 x) → False :=
  no5 (four_even h 1 2 3 4 (by decide))

theorem c6 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e16 x) → (¬ e17 x) → (¬ e18 x) → (¬ e19 x) → (¬ e20 x) → False :=
  no5 (five_odd h)

theorem c7 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e21 x) → (¬ e22 x) → (¬ e23 x) → (¬ e24 x) → (¬ e25 x) → (¬ e26 x) → (¬ e51 x) → (¬ e52 x) → (¬ e53 x) → (¬ e54 x) → (¬ e55 x) → (¬ e56 x) → (¬ e57 x) → (¬ e58 x) → (¬ e59 x) → (¬ e60 x) → (¬ e61 x) → (¬ e62 x) → False :=
  no18 (mixed h 0 1 5 6 9 (by decide))

theorem c8 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e27 x) → (¬ e28 x) → (¬ e29 x) → (¬ e30 x) → (¬ e31 x) → (¬ e32 x) → (¬ e39 x) → (¬ e40 x) → (¬ e41 x) → (¬ e42 x) → (¬ e43 x) → (¬ e44 x) → (¬ e63 x) → (¬ e64 x) → (¬ e65 x) → (¬ e66 x) → (¬ e67 x) → (¬ e68 x) → False :=
  no18 (mixed h 0 1 5 7 8 (by decide))

theorem c9 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e27 x) → (¬ e28 x) → (¬ e29 x) → (¬ e30 x) → (¬ e31 x) → (¬ e32 x) → (¬ e51 x) → (¬ e52 x) → (¬ e53 x) → (¬ e54 x) → (¬ e55 x) → (¬ e56 x) → (¬ e69 x) → (¬ e70 x) → (¬ e71 x) → (¬ e72 x) → (¬ e73 x) → (¬ e74 x) → False :=
  no18 (mixed h 0 1 5 7 9 (by decide))

theorem c10 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e40 x) → (¬ e41 x) → (¬ e42 x) → (¬ e43 x) → (¬ e44 x) → (¬ e51 x) → (¬ e52 x) → (¬ e53 x) → (¬ e54 x) → (¬ e55 x) → (¬ e56 x) → (¬ e75 x) → (¬ e76 x) → (¬ e77 x) → (¬ e78 x) → (¬ e79 x) → (¬ e80 x) → False :=
  no18 (mixed h 0 1 5 8 9 (by decide))

theorem c11 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e33 x) → (¬ e34 x) → (¬ e35 x) → (¬ e36 x) → (¬ e37 x) → (¬ e38 x) → (¬ e45 x) → (¬ e46 x) → (¬ e47 x) → (¬ e48 x) → (¬ e49 x) → (¬ e50 x) → (¬ e63 x) → (¬ e64 x) → (¬ e65 x) → (¬ e66 x) → (¬ e67 x) → (¬ e68 x) → False :=
  no18 (mixed h 0 1 6 7 8 (by decide))

theorem c12 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e45 x) → (¬ e46 x) → (¬ e47 x) → (¬ e48 x) → (¬ e49 x) → (¬ e50 x) → (¬ e57 x) → (¬ e58 x) → (¬ e59 x) → (¬ e60 x) → (¬ e61 x) → (¬ e62 x) → (¬ e75 x) → (¬ e76 x) → (¬ e77 x) → (¬ e78 x) → (¬ e79 x) → (¬ e80 x) → False :=
  no18 (mixed h 0 1 6 8 9 (by decide))

theorem c13 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e64 x) → (¬ e65 x) → (¬ e66 x) → (¬ e67 x) → (¬ e68 x) → (¬ e69 x) → (¬ e70 x) → (¬ e71 x) → (¬ e72 x) → (¬ e73 x) → (¬ e74 x) → (¬ e75 x) → (¬ e76 x) → (¬ e77 x) → (¬ e78 x) → (¬ e79 x) → (¬ e80 x) → False :=
  no18 (mixed h 0 1 7 8 9 (by decide))

theorem c14 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e21 x) → (¬ e81 x) → (¬ e82 x) → (¬ e24 x) → (¬ e83 x) → (¬ e84 x) → (¬ e51 x) → (¬ e101 x) → (¬ e102 x) → (¬ e54 x) → (¬ e103 x) → (¬ e104 x) → (¬ e57 x) → (¬ e105 x) → (¬ e106 x) → (¬ e60 x) → (¬ e107 x) → (¬ e108 x) → False :=
  no18 (mixed h 0 2 5 6 9 (by decide))

theorem c15 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e27 x) → (¬ e85 x) → (¬ e86 x) → (¬ e30 x) → (¬ e87 x) → (¬ e88 x) → (¬ e39 x) → (¬ e93 x) → (¬ e94 x) → (¬ e42 x) → (¬ e95 x) → (¬ e96 x) → (¬ e63 x) → (¬ e109 x) → (¬ e110 x) → (¬ e66 x) → (¬ e111 x) → (¬ e112 x) → False :=
  no18 (mixed h 0 2 5 7 8 (by decide))

theorem c16 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e27 x) → (¬ e85 x) → (¬ e86 x) → (¬ e30 x) → (¬ e87 x) → (¬ e88 x) → (¬ e51 x) → (¬ e101 x) → (¬ e102 x) → (¬ e54 x) → (¬ e103 x) → (¬ e104 x) → (¬ e69 x) → (¬ e113 x) → (¬ e114 x) → (¬ e72 x) → (¬ e115 x) → (¬ e116 x) → False :=
  no18 (mixed h 0 2 5 7 9 (by decide))

theorem c17 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e93 x) → (¬ e94 x) → (¬ e42 x) → (¬ e95 x) → (¬ e96 x) → (¬ e51 x) → (¬ e101 x) → (¬ e102 x) → (¬ e54 x) → (¬ e103 x) → (¬ e104 x) → (¬ e75 x) → (¬ e117 x) → (¬ e118 x) → (¬ e78 x) → (¬ e119 x) → (¬ e120 x) → False :=
  no18 (mixed h 0 2 5 8 9 (by decide))

theorem c18 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e33 x) → (¬ e89 x) → (¬ e90 x) → (¬ e36 x) → (¬ e91 x) → (¬ e92 x) → (¬ e45 x) → (¬ e97 x) → (¬ e98 x) → (¬ e48 x) → (¬ e99 x) → (¬ e100 x) → (¬ e63 x) → (¬ e109 x) → (¬ e110 x) → (¬ e66 x) → (¬ e111 x) → (¬ e112 x) → False :=
  no18 (mixed h 0 2 6 7 8 (by decide))

theorem c19 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e45 x) → (¬ e97 x) → (¬ e98 x) → (¬ e48 x) → (¬ e99 x) → (¬ e100 x) → (¬ e57 x) → (¬ e105 x) → (¬ e106 x) → (¬ e60 x) → (¬ e107 x) → (¬ e108 x) → (¬ e75 x) → (¬ e117 x) → (¬ e118 x) → (¬ e78 x) → (¬ e119 x) → (¬ e120 x) → False :=
  no18 (mixed h 0 2 6 8 9 (by decide))

theorem c20 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e109 x) → (¬ e110 x) → (¬ e66 x) → (¬ e111 x) → (¬ e112 x) → (¬ e69 x) → (¬ e113 x) → (¬ e114 x) → (¬ e72 x) → (¬ e115 x) → (¬ e116 x) → (¬ e75 x) → (¬ e117 x) → (¬ e118 x) → (¬ e78 x) → (¬ e119 x) → (¬ e120 x) → False :=
  no18 (mixed h 0 2 7 8 9 (by decide))

theorem c21 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e21 x) → (¬ e121 x) → (¬ e122 x) → (¬ e24 x) → (¬ e123 x) → (¬ e124 x) → (¬ e51 x) → (¬ e141 x) → (¬ e142 x) → (¬ e54 x) → (¬ e143 x) → (¬ e144 x) → (¬ e57 x) → (¬ e145 x) → (¬ e146 x) → (¬ e60 x) → (¬ e147 x) → (¬ e148 x) → False :=
  no18 (mixed h 0 3 5 6 9 (by decide))

theorem c22 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e27 x) → (¬ e125 x) → (¬ e126 x) → (¬ e30 x) → (¬ e127 x) → (¬ e128 x) → (¬ e39 x) → (¬ e133 x) → (¬ e134 x) → (¬ e42 x) → (¬ e135 x) → (¬ e136 x) → (¬ e63 x) → (¬ e149 x) → (¬ e150 x) → (¬ e66 x) → (¬ e151 x) → (¬ e152 x) → False :=
  no18 (mixed h 0 3 5 7 8 (by decide))

theorem c23 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e27 x) → (¬ e125 x) → (¬ e126 x) → (¬ e30 x) → (¬ e127 x) → (¬ e128 x) → (¬ e51 x) → (¬ e141 x) → (¬ e142 x) → (¬ e54 x) → (¬ e143 x) → (¬ e144 x) → (¬ e69 x) → (¬ e153 x) → (¬ e154 x) → (¬ e72 x) → (¬ e155 x) → (¬ e156 x) → False :=
  no18 (mixed h 0 3 5 7 9 (by decide))

theorem c24 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e133 x) → (¬ e134 x) → (¬ e42 x) → (¬ e135 x) → (¬ e136 x) → (¬ e51 x) → (¬ e141 x) → (¬ e142 x) → (¬ e54 x) → (¬ e143 x) → (¬ e144 x) → (¬ e75 x) → (¬ e157 x) → (¬ e158 x) → (¬ e78 x) → (¬ e159 x) → (¬ e160 x) → False :=
  no18 (mixed h 0 3 5 8 9 (by decide))

theorem c25 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e33 x) → (¬ e129 x) → (¬ e130 x) → (¬ e36 x) → (¬ e131 x) → (¬ e132 x) → (¬ e57 x) → (¬ e145 x) → (¬ e146 x) → (¬ e60 x) → (¬ e147 x) → (¬ e148 x) → (¬ e69 x) → (¬ e153 x) → (¬ e154 x) → (¬ e72 x) → (¬ e155 x) → (¬ e156 x) → False :=
  no18 (mixed h 0 3 6 7 9 (by decide))

theorem c26 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e45 x) → (¬ e137 x) → (¬ e138 x) → (¬ e48 x) → (¬ e139 x) → (¬ e140 x) → (¬ e57 x) → (¬ e145 x) → (¬ e146 x) → (¬ e60 x) → (¬ e147 x) → (¬ e148 x) → (¬ e75 x) → (¬ e157 x) → (¬ e158 x) → (¬ e78 x) → (¬ e159 x) → (¬ e160 x) → False :=
  no18 (mixed h 0 3 6 8 9 (by decide))

theorem c27 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e149 x) → (¬ e150 x) → (¬ e66 x) → (¬ e151 x) → (¬ e152 x) → (¬ e69 x) → (¬ e153 x) → (¬ e154 x) → (¬ e72 x) → (¬ e155 x) → (¬ e156 x) → (¬ e75 x) → (¬ e157 x) → (¬ e158 x) → (¬ e78 x) → (¬ e159 x) → (¬ e160 x) → False :=
  no18 (mixed h 0 3 7 8 9 (by decide))

theorem c28 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e21 x) → (¬ e161 x) → (¬ e162 x) → (¬ e24 x) → (¬ e163 x) → (¬ e164 x) → (¬ e39 x) → (¬ e173 x) → (¬ e174 x) → (¬ e42 x) → (¬ e175 x) → (¬ e176 x) → (¬ e45 x) → (¬ e177 x) → (¬ e178 x) → (¬ e48 x) → (¬ e179 x) → (¬ e180 x) → False :=
  no18 (mixed h 0 4 5 6 8 (by decide))

theorem c29 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e21 x) → (¬ e161 x) → (¬ e162 x) → (¬ e24 x) → (¬ e163 x) → (¬ e164 x) → (¬ e51 x) → (¬ e181 x) → (¬ e182 x) → (¬ e54 x) → (¬ e183 x) → (¬ e184 x) → (¬ e57 x) → (¬ e185 x) → (¬ e186 x) → (¬ e60 x) → (¬ e187 x) → (¬ e188 x) → False :=
  no18 (mixed h 0 4 5 6 9 (by decide))

theorem c30 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e27 x) → (¬ e165 x) → (¬ e166 x) → (¬ e30 x) → (¬ e167 x) → (¬ e168 x) → (¬ e39 x) → (¬ e173 x) → (¬ e174 x) → (¬ e42 x) → (¬ e175 x) → (¬ e176 x) → (¬ e63 x) → (¬ e189 x) → (¬ e190 x) → (¬ e66 x) → (¬ e191 x) → (¬ e192 x) → False :=
  no18 (mixed h 0 4 5 7 8 (by decide))

theorem c31 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e27 x) → (¬ e165 x) → (¬ e166 x) → (¬ e30 x) → (¬ e167 x) → (¬ e168 x) → (¬ e51 x) → (¬ e181 x) → (¬ e182 x) → (¬ e54 x) → (¬ e183 x) → (¬ e184 x) → (¬ e69 x) → (¬ e193 x) → (¬ e194 x) → (¬ e72 x) → (¬ e195 x) → (¬ e196 x) → False :=
  no18 (mixed h 0 4 5 7 9 (by decide))

theorem c32 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e39 x) → (¬ e173 x) → (¬ e174 x) → (¬ e42 x) → (¬ e175 x) → (¬ e176 x) → (¬ e51 x) → (¬ e181 x) → (¬ e182 x) → (¬ e54 x) → (¬ e183 x) → (¬ e184 x) → (¬ e75 x) → (¬ e197 x) → (¬ e198 x) → (¬ e78 x) → (¬ e199 x) → (¬ e200 x) → False :=
  no18 (mixed h 0 4 5 8 9 (by decide))

theorem c33 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e33 x) → (¬ e169 x) → (¬ e170 x) → (¬ e36 x) → (¬ e171 x) → (¬ e172 x) → (¬ e57 x) → (¬ e185 x) → (¬ e186 x) → (¬ e60 x) → (¬ e187 x) → (¬ e188 x) → (¬ e69 x) → (¬ e193 x) → (¬ e194 x) → (¬ e72 x) → (¬ e195 x) → (¬ e196 x) → False :=
  no18 (mixed h 0 4 6 7 9 (by decide))

theorem c34 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e45 x) → (¬ e177 x) → (¬ e178 x) → (¬ e48 x) → (¬ e179 x) → (¬ e180 x) → (¬ e57 x) → (¬ e185 x) → (¬ e186 x) → (¬ e60 x) → (¬ e187 x) → (¬ e188 x) → (¬ e75 x) → (¬ e197 x) → (¬ e198 x) → (¬ e78 x) → (¬ e199 x) → (¬ e200 x) → False :=
  no18 (mixed h 0 4 6 8 9 (by decide))

theorem c35 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e63 x) → (¬ e189 x) → (¬ e190 x) → (¬ e66 x) → (¬ e191 x) → (¬ e192 x) → (¬ e69 x) → (¬ e193 x) → (¬ e194 x) → (¬ e72 x) → (¬ e195 x) → (¬ e196 x) → (¬ e75 x) → (¬ e197 x) → (¬ e198 x) → (¬ e78 x) → (¬ e199 x) → (¬ e200 x) → False :=
  no18 (mixed h 0 4 7 8 9 (by decide))

theorem c36 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e28 x) → (¬ e85 x) → (¬ e203 x) → (¬ e31 x) → (¬ e87 x) → (¬ e204 x) → (¬ e40 x) → (¬ e93 x) → (¬ e207 x) → (¬ e43 x) → (¬ e95 x) → (¬ e208 x) → (¬ e64 x) → (¬ e109 x) → (¬ e215 x) → (¬ e67 x) → (¬ e111 x) → (¬ e216 x) → False :=
  no18 (mixed h 1 2 5 7 8 (by decide))

theorem c37 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e28 x) → (¬ e85 x) → (¬ e203 x) → (¬ e31 x) → (¬ e87 x) → (¬ e204 x) → (¬ e52 x) → (¬ e101 x) → (¬ e211 x) → (¬ e55 x) → (¬ e103 x) → (¬ e212 x) → (¬ e70 x) → (¬ e113 x) → (¬ e217 x) → (¬ e73 x) → (¬ e115 x) → (¬ e218 x) → False :=
  no18 (mixed h 1 2 5 7 9 (by decide))

theorem c38 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e93 x) → (¬ e207 x) → (¬ e43 x) → (¬ e95 x) → (¬ e208 x) → (¬ e52 x) → (¬ e101 x) → (¬ e211 x) → (¬ e55 x) → (¬ e103 x) → (¬ e212 x) → (¬ e76 x) → (¬ e117 x) → (¬ e219 x) → (¬ e79 x) → (¬ e119 x) → (¬ e220 x) → False :=
  no18 (mixed h 1 2 5 8 9 (by decide))

theorem c39 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e34 x) → (¬ e89 x) → (¬ e205 x) → (¬ e37 x) → (¬ e91 x) → (¬ e206 x) → (¬ e46 x) → (¬ e97 x) → (¬ e209 x) → (¬ e49 x) → (¬ e99 x) → (¬ e210 x) → (¬ e64 x) → (¬ e109 x) → (¬ e215 x) → (¬ e67 x) → (¬ e111 x) → (¬ e216 x) → False :=
  no18 (mixed h 1 2 6 7 8 (by decide))

theorem c40 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e46 x) → (¬ e97 x) → (¬ e209 x) → (¬ e49 x) → (¬ e99 x) → (¬ e210 x) → (¬ e58 x) → (¬ e105 x) → (¬ e213 x) → (¬ e61 x) → (¬ e107 x) → (¬ e214 x) → (¬ e76 x) → (¬ e117 x) → (¬ e219 x) → (¬ e79 x) → (¬ e119 x) → (¬ e220 x) → False :=
  no18 (mixed h 1 2 6 8 9 (by decide))

theorem c41 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e109 x) → (¬ e215 x) → (¬ e67 x) → (¬ e111 x) → (¬ e216 x) → (¬ e70 x) → (¬ e113 x) → (¬ e217 x) → (¬ e73 x) → (¬ e115 x) → (¬ e218 x) → (¬ e76 x) → (¬ e117 x) → (¬ e219 x) → (¬ e79 x) → (¬ e119 x) → (¬ e220 x) → False :=
  no18 (mixed h 1 2 7 8 9 (by decide))

theorem c42 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e22 x) → (¬ e121 x) → (¬ e221 x) → (¬ e25 x) → (¬ e123 x) → (¬ e222 x) → (¬ e52 x) → (¬ e141 x) → (¬ e231 x) → (¬ e55 x) → (¬ e143 x) → (¬ e232 x) → (¬ e58 x) → (¬ e145 x) → (¬ e233 x) → (¬ e61 x) → (¬ e147 x) → (¬ e234 x) → False :=
  no18 (mixed h 1 3 5 6 9 (by decide))

theorem c43 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e28 x) → (¬ e125 x) → (¬ e223 x) → (¬ e31 x) → (¬ e127 x) → (¬ e224 x) → (¬ e40 x) → (¬ e133 x) → (¬ e227 x) → (¬ e43 x) → (¬ e135 x) → (¬ e228 x) → (¬ e64 x) → (¬ e149 x) → (¬ e235 x) → (¬ e67 x) → (¬ e151 x) → (¬ e236 x) → False :=
  no18 (mixed h 1 3 5 7 8 (by decide))

theorem c44 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e28 x) → (¬ e125 x) → (¬ e223 x) → (¬ e31 x) → (¬ e127 x) → (¬ e224 x) → (¬ e52 x) → (¬ e141 x) → (¬ e231 x) → (¬ e55 x) → (¬ e143 x) → (¬ e232 x) → (¬ e70 x) → (¬ e153 x) → (¬ e237 x) → (¬ e73 x) → (¬ e155 x) → (¬ e238 x) → False :=
  no18 (mixed h 1 3 5 7 9 (by decide))

theorem c45 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e133 x) → (¬ e227 x) → (¬ e43 x) → (¬ e135 x) → (¬ e228 x) → (¬ e52 x) → (¬ e141 x) → (¬ e231 x) → (¬ e55 x) → (¬ e143 x) → (¬ e232 x) → (¬ e76 x) → (¬ e157 x) → (¬ e239 x) → (¬ e79 x) → (¬ e159 x) → (¬ e240 x) → False :=
  no18 (mixed h 1 3 5 8 9 (by decide))

theorem c46 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e34 x) → (¬ e129 x) → (¬ e225 x) → (¬ e37 x) → (¬ e131 x) → (¬ e226 x) → (¬ e46 x) → (¬ e137 x) → (¬ e229 x) → (¬ e49 x) → (¬ e139 x) → (¬ e230 x) → (¬ e64 x) → (¬ e149 x) → (¬ e235 x) → (¬ e67 x) → (¬ e151 x) → (¬ e236 x) → False :=
  no18 (mixed h 1 3 6 7 8 (by decide))

theorem c47 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e34 x) → (¬ e129 x) → (¬ e225 x) → (¬ e37 x) → (¬ e131 x) → (¬ e226 x) → (¬ e58 x) → (¬ e145 x) → (¬ e233 x) → (¬ e61 x) → (¬ e147 x) → (¬ e234 x) → (¬ e70 x) → (¬ e153 x) → (¬ e237 x) → (¬ e73 x) → (¬ e155 x) → (¬ e238 x) → False :=
  no18 (mixed h 1 3 6 7 9 (by decide))

theorem c48 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e46 x) → (¬ e137 x) → (¬ e229 x) → (¬ e49 x) → (¬ e139 x) → (¬ e230 x) → (¬ e58 x) → (¬ e145 x) → (¬ e233 x) → (¬ e61 x) → (¬ e147 x) → (¬ e234 x) → (¬ e76 x) → (¬ e157 x) → (¬ e239 x) → (¬ e79 x) → (¬ e159 x) → (¬ e240 x) → False :=
  no18 (mixed h 1 3 6 8 9 (by decide))

theorem c49 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e149 x) → (¬ e235 x) → (¬ e67 x) → (¬ e151 x) → (¬ e236 x) → (¬ e70 x) → (¬ e153 x) → (¬ e237 x) → (¬ e73 x) → (¬ e155 x) → (¬ e238 x) → (¬ e76 x) → (¬ e157 x) → (¬ e239 x) → (¬ e79 x) → (¬ e159 x) → (¬ e240 x) → False :=
  no18 (mixed h 1 3 7 8 9 (by decide))

theorem c50 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e22 x) → (¬ e161 x) → (¬ e241 x) → (¬ e25 x) → (¬ e163 x) → (¬ e242 x) → (¬ e28 x) → (¬ e165 x) → (¬ e243 x) → (¬ e31 x) → (¬ e167 x) → (¬ e244 x) → (¬ e34 x) → (¬ e169 x) → (¬ e245 x) → (¬ e37 x) → (¬ e171 x) → (¬ e246 x) → False :=
  no18 (mixed h 1 4 5 6 7 (by decide))

theorem c51 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e28 x) → (¬ e165 x) → (¬ e243 x) → (¬ e31 x) → (¬ e167 x) → (¬ e244 x) → (¬ e40 x) → (¬ e173 x) → (¬ e247 x) → (¬ e43 x) → (¬ e175 x) → (¬ e248 x) → (¬ e64 x) → (¬ e189 x) → (¬ e255 x) → (¬ e67 x) → (¬ e191 x) → (¬ e256 x) → False :=
  no18 (mixed h 1 4 5 7 8 (by decide))

theorem c52 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e28 x) → (¬ e165 x) → (¬ e243 x) → (¬ e31 x) → (¬ e167 x) → (¬ e244 x) → (¬ e52 x) → (¬ e181 x) → (¬ e251 x) → (¬ e55 x) → (¬ e183 x) → (¬ e252 x) → (¬ e70 x) → (¬ e193 x) → (¬ e257 x) → (¬ e73 x) → (¬ e195 x) → (¬ e258 x) → False :=
  no18 (mixed h 1 4 5 7 9 (by decide))

theorem c53 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e40 x) → (¬ e173 x) → (¬ e247 x) → (¬ e43 x) → (¬ e175 x) → (¬ e248 x) → (¬ e52 x) → (¬ e181 x) → (¬ e251 x) → (¬ e55 x) → (¬ e183 x) → (¬ e252 x) → (¬ e76 x) → (¬ e197 x) → (¬ e259 x) → (¬ e79 x) → (¬ e199 x) → (¬ e260 x) → False :=
  no18 (mixed h 1 4 5 8 9 (by decide))

theorem c54 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e34 x) → (¬ e169 x) → (¬ e245 x) → (¬ e37 x) → (¬ e171 x) → (¬ e246 x) → (¬ e58 x) → (¬ e185 x) → (¬ e253 x) → (¬ e61 x) → (¬ e187 x) → (¬ e254 x) → (¬ e70 x) → (¬ e193 x) → (¬ e257 x) → (¬ e73 x) → (¬ e195 x) → (¬ e258 x) → False :=
  no18 (mixed h 1 4 6 7 9 (by decide))

theorem c55 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e46 x) → (¬ e177 x) → (¬ e249 x) → (¬ e49 x) → (¬ e179 x) → (¬ e250 x) → (¬ e58 x) → (¬ e185 x) → (¬ e253 x) → (¬ e61 x) → (¬ e187 x) → (¬ e254 x) → (¬ e76 x) → (¬ e197 x) → (¬ e259 x) → (¬ e79 x) → (¬ e199 x) → (¬ e260 x) → False :=
  no18 (mixed h 1 4 6 8 9 (by decide))

theorem c56 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e64 x) → (¬ e189 x) → (¬ e255 x) → (¬ e67 x) → (¬ e191 x) → (¬ e256 x) → (¬ e70 x) → (¬ e193 x) → (¬ e257 x) → (¬ e73 x) → (¬ e195 x) → (¬ e258 x) → (¬ e76 x) → (¬ e197 x) → (¬ e259 x) → (¬ e79 x) → (¬ e199 x) → (¬ e260 x) → False :=
  no18 (mixed h 1 4 7 8 9 (by decide))

theorem c57 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e81 x) → (¬ e121 x) → (¬ e261 x) → (¬ e83 x) → (¬ e123 x) → (¬ e262 x) → (¬ e85 x) → (¬ e125 x) → (¬ e263 x) → (¬ e87 x) → (¬ e127 x) → (¬ e264 x) → (¬ e89 x) → (¬ e129 x) → (¬ e265 x) → (¬ e91 x) → (¬ e131 x) → (¬ e266 x) → False :=
  no18 (mixed h 2 3 5 6 7 (by decide))

theorem c58 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e81 x) → (¬ e121 x) → (¬ e261 x) → (¬ e83 x) → (¬ e123 x) → (¬ e262 x) → (¬ e93 x) → (¬ e133 x) → (¬ e267 x) → (¬ e95 x) → (¬ e135 x) → (¬ e268 x) → (¬ e97 x) → (¬ e137 x) → (¬ e269 x) → (¬ e99 x) → (¬ e139 x) → (¬ e270 x) → False :=
  no18 (mixed h 2 3 5 6 8 (by decide))

theorem c59 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e81 x) → (¬ e121 x) → (¬ e261 x) → (¬ e83 x) → (¬ e123 x) → (¬ e262 x) → (¬ e101 x) → (¬ e141 x) → (¬ e271 x) → (¬ e103 x) → (¬ e143 x) → (¬ e272 x) → (¬ e105 x) → (¬ e145 x) → (¬ e273 x) → (¬ e107 x) → (¬ e147 x) → (¬ e274 x) → False :=
  no18 (mixed h 2 3 5 6 9 (by decide))

theorem c60 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e85 x) → (¬ e125 x) → (¬ e263 x) → (¬ e87 x) → (¬ e127 x) → (¬ e264 x) → (¬ e93 x) → (¬ e133 x) → (¬ e267 x) → (¬ e95 x) → (¬ e135 x) → (¬ e268 x) → (¬ e109 x) → (¬ e149 x) → (¬ e275 x) → (¬ e111 x) → (¬ e151 x) → (¬ e276 x) → False :=
  no18 (mixed h 2 3 5 7 8 (by decide))

theorem c61 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e85 x) → (¬ e125 x) → (¬ e263 x) → (¬ e87 x) → (¬ e127 x) → (¬ e264 x) → (¬ e101 x) → (¬ e141 x) → (¬ e271 x) → (¬ e103 x) → (¬ e143 x) → (¬ e272 x) → (¬ e113 x) → (¬ e153 x) → (¬ e277 x) → (¬ e115 x) → (¬ e155 x) → (¬ e278 x) → False :=
  no18 (mixed h 2 3 5 7 9 (by decide))

theorem c62 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e133 x) → (¬ e267 x) → (¬ e95 x) → (¬ e135 x) → (¬ e268 x) → (¬ e101 x) → (¬ e141 x) → (¬ e271 x) → (¬ e103 x) → (¬ e143 x) → (¬ e272 x) → (¬ e117 x) → (¬ e157 x) → (¬ e279 x) → (¬ e119 x) → (¬ e159 x) → (¬ e280 x) → False :=
  no18 (mixed h 2 3 5 8 9 (by decide))

theorem c63 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e89 x) → (¬ e129 x) → (¬ e265 x) → (¬ e91 x) → (¬ e131 x) → (¬ e266 x) → (¬ e97 x) → (¬ e137 x) → (¬ e269 x) → (¬ e99 x) → (¬ e139 x) → (¬ e270 x) → (¬ e109 x) → (¬ e149 x) → (¬ e275 x) → (¬ e111 x) → (¬ e151 x) → (¬ e276 x) → False :=
  no18 (mixed h 2 3 6 7 8 (by decide))

theorem c64 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e97 x) → (¬ e137 x) → (¬ e269 x) → (¬ e99 x) → (¬ e139 x) → (¬ e270 x) → (¬ e105 x) → (¬ e145 x) → (¬ e273 x) → (¬ e107 x) → (¬ e147 x) → (¬ e274 x) → (¬ e117 x) → (¬ e157 x) → (¬ e279 x) → (¬ e119 x) → (¬ e159 x) → (¬ e280 x) → False :=
  no18 (mixed h 2 3 6 8 9 (by decide))

theorem c65 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → (¬ e149 x) → (¬ e275 x) → (¬ e111 x) → (¬ e151 x) → (¬ e276 x) → (¬ e113 x) → (¬ e153 x) → (¬ e277 x) → (¬ e115 x) → (¬ e155 x) → (¬ e278 x) → (¬ e117 x) → (¬ e157 x) → (¬ e279 x) → (¬ e119 x) → (¬ e159 x) → (¬ e280 x) → False :=
  no18 (mixed h 2 3 7 8 9 (by decide))

theorem c66 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e81 x) → (¬ e161 x) → (¬ e281 x) → (¬ e83 x) → (¬ e163 x) → (¬ e282 x) → (¬ e85 x) → (¬ e165 x) → (¬ e283 x) → (¬ e87 x) → (¬ e167 x) → (¬ e284 x) → (¬ e89 x) → (¬ e169 x) → (¬ e285 x) → (¬ e91 x) → (¬ e171 x) → (¬ e286 x) → False :=
  no18 (mixed h 2 4 5 6 7 (by decide))

theorem c67 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e81 x) → (¬ e161 x) → (¬ e281 x) → (¬ e83 x) → (¬ e163 x) → (¬ e282 x) → (¬ e93 x) → (¬ e173 x) → (¬ e287 x) → (¬ e95 x) → (¬ e175 x) → (¬ e288 x) → (¬ e97 x) → (¬ e177 x) → (¬ e289 x) → (¬ e99 x) → (¬ e179 x) → (¬ e290 x) → False :=
  no18 (mixed h 2 4 5 6 8 (by decide))

theorem c68 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e81 x) → (¬ e161 x) → (¬ e281 x) → (¬ e83 x) → (¬ e163 x) → (¬ e282 x) → (¬ e101 x) → (¬ e181 x) → (¬ e291 x) → (¬ e103 x) → (¬ e183 x) → (¬ e292 x) → (¬ e105 x) → (¬ e185 x) → (¬ e293 x) → (¬ e107 x) → (¬ e187 x) → (¬ e294 x) → False :=
  no18 (mixed h 2 4 5 6 9 (by decide))

theorem c69 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e85 x) → (¬ e165 x) → (¬ e283 x) → (¬ e87 x) → (¬ e167 x) → (¬ e284 x) → (¬ e93 x) → (¬ e173 x) → (¬ e287 x) → (¬ e95 x) → (¬ e175 x) → (¬ e288 x) → (¬ e109 x) → (¬ e189 x) → (¬ e295 x) → (¬ e111 x) → (¬ e191 x) → (¬ e296 x) → False :=
  no18 (mixed h 2 4 5 7 8 (by decide))

theorem c70 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e85 x) → (¬ e165 x) → (¬ e283 x) → (¬ e87 x) → (¬ e167 x) → (¬ e284 x) → (¬ e101 x) → (¬ e181 x) → (¬ e291 x) → (¬ e103 x) → (¬ e183 x) → (¬ e292 x) → (¬ e113 x) → (¬ e193 x) → (¬ e297 x) → (¬ e115 x) → (¬ e195 x) → (¬ e298 x) → False :=
  no18 (mixed h 2 4 5 7 9 (by decide))

theorem c71 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e93 x) → (¬ e173 x) → (¬ e287 x) → (¬ e95 x) → (¬ e175 x) → (¬ e288 x) → (¬ e101 x) → (¬ e181 x) → (¬ e291 x) → (¬ e103 x) → (¬ e183 x) → (¬ e292 x) → (¬ e117 x) → (¬ e197 x) → (¬ e299 x) → (¬ e119 x) → (¬ e199 x) → (¬ e300 x) → False :=
  no18 (mixed h 2 4 5 8 9 (by decide))

theorem c72 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e97 x) → (¬ e177 x) → (¬ e289 x) → (¬ e99 x) → (¬ e179 x) → (¬ e290 x) → (¬ e105 x) → (¬ e185 x) → (¬ e293 x) → (¬ e107 x) → (¬ e187 x) → (¬ e294 x) → (¬ e117 x) → (¬ e197 x) → (¬ e299 x) → (¬ e119 x) → (¬ e199 x) → (¬ e300 x) → False :=
  no18 (mixed h 2 4 6 8 9 (by decide))

theorem c73 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e109 x) → (¬ e189 x) → (¬ e295 x) → (¬ e111 x) → (¬ e191 x) → (¬ e296 x) → (¬ e113 x) → (¬ e193 x) → (¬ e297 x) → (¬ e115 x) → (¬ e195 x) → (¬ e298 x) → (¬ e117 x) → (¬ e197 x) → (¬ e299 x) → (¬ e119 x) → (¬ e199 x) → (¬ e300 x) → False :=
  no18 (mixed h 2 4 7 8 9 (by decide))

theorem c74 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e161 x) → (¬ e301 x) → (¬ e123 x) → (¬ e163 x) → (¬ e302 x) → (¬ e125 x) → (¬ e165 x) → (¬ e303 x) → (¬ e127 x) → (¬ e167 x) → (¬ e304 x) → (¬ e129 x) → (¬ e169 x) → (¬ e305 x) → (¬ e131 x) → (¬ e171 x) → (¬ e306 x) → False :=
  no18 (mixed h 3 4 5 6 7 (by decide))

theorem c75 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e161 x) → (¬ e301 x) → (¬ e123 x) → (¬ e163 x) → (¬ e302 x) → (¬ e133 x) → (¬ e173 x) → (¬ e307 x) → (¬ e135 x) → (¬ e175 x) → (¬ e308 x) → (¬ e137 x) → (¬ e177 x) → (¬ e309 x) → (¬ e139 x) → (¬ e179 x) → (¬ e310 x) → False :=
  no18 (mixed h 3 4 5 6 8 (by decide))

theorem c76 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e121 x) → (¬ e161 x) → (¬ e301 x) → (¬ e123 x) → (¬ e163 x) → (¬ e302 x) → (¬ e141 x) → (¬ e181 x) → (¬ e311 x) → (¬ e143 x) → (¬ e183 x) → (¬ e312 x) → (¬ e145 x) → (¬ e185 x) → (¬ e313 x) → (¬ e147 x) → (¬ e187 x) → (¬ e314 x) → False :=
  no18 (mixed h 3 4 5 6 9 (by decide))

theorem c77 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e125 x) → (¬ e165 x) → (¬ e303 x) → (¬ e127 x) → (¬ e167 x) → (¬ e304 x) → (¬ e133 x) → (¬ e173 x) → (¬ e307 x) → (¬ e135 x) → (¬ e175 x) → (¬ e308 x) → (¬ e149 x) → (¬ e189 x) → (¬ e315 x) → (¬ e151 x) → (¬ e191 x) → (¬ e316 x) → False :=
  no18 (mixed h 3 4 5 7 8 (by decide))

theorem c78 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e125 x) → (¬ e165 x) → (¬ e303 x) → (¬ e127 x) → (¬ e167 x) → (¬ e304 x) → (¬ e141 x) → (¬ e181 x) → (¬ e311 x) → (¬ e143 x) → (¬ e183 x) → (¬ e312 x) → (¬ e153 x) → (¬ e193 x) → (¬ e317 x) → (¬ e155 x) → (¬ e195 x) → (¬ e318 x) → False :=
  no18 (mixed h 3 4 5 7 9 (by decide))

theorem c79 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e133 x) → (¬ e173 x) → (¬ e307 x) → (¬ e135 x) → (¬ e175 x) → (¬ e308 x) → (¬ e141 x) → (¬ e181 x) → (¬ e311 x) → (¬ e143 x) → (¬ e183 x) → (¬ e312 x) → (¬ e157 x) → (¬ e197 x) → (¬ e319 x) → (¬ e159 x) → (¬ e199 x) → (¬ e320 x) → False :=
  no18 (mixed h 3 4 5 8 9 (by decide))

theorem c80 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e129 x) → (¬ e169 x) → (¬ e305 x) → (¬ e131 x) → (¬ e171 x) → (¬ e306 x) → (¬ e145 x) → (¬ e185 x) → (¬ e313 x) → (¬ e147 x) → (¬ e187 x) → (¬ e314 x) → (¬ e153 x) → (¬ e193 x) → (¬ e317 x) → (¬ e155 x) → (¬ e195 x) → (¬ e318 x) → False :=
  no18 (mixed h 3 4 6 7 9 (by decide))

theorem c81 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e137 x) → (¬ e177 x) → (¬ e309 x) → (¬ e139 x) → (¬ e179 x) → (¬ e310 x) → (¬ e145 x) → (¬ e185 x) → (¬ e313 x) → (¬ e147 x) → (¬ e187 x) → (¬ e314 x) → (¬ e157 x) → (¬ e197 x) → (¬ e319 x) → (¬ e159 x) → (¬ e199 x) → (¬ e320 x) → False :=
  no18 (mixed h 3 4 6 8 9 (by decide))

theorem c82 {x : ℕ → ℤ} (h : OddEvenBad x) : (¬ e149 x) → (¬ e189 x) → (¬ e315 x) → (¬ e151 x) → (¬ e191 x) → (¬ e316 x) → (¬ e153 x) → (¬ e193 x) → (¬ e317 x) → (¬ e155 x) → (¬ e195 x) → (¬ e318 x) → (¬ e157 x) → (¬ e197 x) → (¬ e319 x) → (¬ e159 x) → (¬ e199 x) → (¬ e320 x) → False :=
  no18 (mixed h 3 4 7 8 9 (by decide))


end Erdos789.Ten
