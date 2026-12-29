import Erdos959.Table13
import Erdos959.Table14
import Erdos959.Table20
import Erdos959.Table24

/-!
# Finite lower bounds for Erdős problem 959

Each theorem concerns unordered pairs of points in the Euclidean plane.
The extremal quantity maximizes the difference between the two largest
distance multiplicities with ties retained. See notes/959/README.md.
-/

namespace Erdos959

theorem lower_bounds :
    24 ≤ extremalGap 13 ∧ 27 ≤ extremalGap 14 ∧
    30 ≤ extremalGap 15 ∧ 33 ≤ extremalGap 16 ∧
    36 ≤ extremalGap 17 ∧ 39 ≤ extremalGap 18 ∧
    41 ≤ extremalGap 19 ∧ 44 ≤ extremalGap 20 ∧
    48 ≤ extremalGap 21 ∧ 51 ≤ extremalGap 22 ∧
    55 ≤ extremalGap 23 ∧ 58 ≤ extremalGap 24 :=
  ⟨gap13, gap14, gap15, gap16, gap17, gap18, gap19, gap20, gap21, gap22, gap23, gap24⟩

end Erdos959
