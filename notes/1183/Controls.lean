import Erdos1183.CertCore

open Erdos1183 Recipe Cert

-- A pure-colour three-letter prefix passes with a square, but not with a chain.
example : ok 3 7 0 (leaf (double 1 chain) chain) = true := by decide +kernel
example : ok 3 7 0 (leaf chain chain) = false := by decide +kernel
-- Changing one previously monochromatic rank breaks that square.
example : ok 3 5 2 (leaf (double 1 chain) chain) = false := by decide +kernel
-- A one-letter prefix does not advance the construction, hence must be rejected.
example : ok 1 1 0 (leaf chain chain) = false := by decide +kernel

-- Check the highest permitted rank, and the first out-of-range rank.
example : popc (2^71) = 1 := by decide +kernel
example : popc (2^72 - 1) = 72 := by decide +kernel
example : popc (2^72) = 0 := by decide +kernel

-- Two singleton blocks joined with a crossing set give all four subsets.
example : ok 3 7 0 (leaf (.portal 0 (.join true (.edge 0) (.edge 0))) chain) = true :=
  by decide +kernel
-- Deleting the crossing leaves a chain, below threshold.
example : ok 3 7 0 (leaf (.portal 0 (.join false (.edge 0) (.edge 0))) chain) = false :=
  by decide +kernel
-- Moving its ranks by one violates the mask constraint and invalidates the witness.
example : ok 3 7 0 (leaf (.portal 1 (.join true (.edge 0) (.edge 0))) chain) = false :=
  by decide +kernel
