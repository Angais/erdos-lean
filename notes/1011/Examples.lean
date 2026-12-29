import Erdos1011

/-!
Run with lake env lean notes/1011/Examples.lean.
The numerical commands are smoke tests. The main proofs never use the
output of these commands, the external Python programs or an oracle.
-/

open Erdos1011

#check compact_threshold
#check compact_time_limit
#check compact_final
#check rainbow_shift
#check description_threshold
#check threshold_linear
#check start_iff
#check one_row_formula
#check level_bits
#check erdos_1011
#check localized_eq
#check compiled_threshold
#check two_sizes
#check Leads.optimal
#check Leads.plain_full
#check exact_stabilization
#check excess_mono
#check compressed_formula

#eval (List.range 3).map height
#eval (List.range 9).map (erdos_1011.answer 3)
#eval (List.range 6).map (localized 3)
#eval (List.range 5).map (localized 4)
#eval phase 4
#eval (List.range 10).map (describe 3).read
#eval (chooseBest {⟨3,11,20,5,3⟩,⟨3,11,20,4,4⟩}).correction
#eval (List.range 4).map (fun i => (Entry.mk 3 11 20 5 3).eval 4 (11+i))

#eval (List.range 10).map (compact 3).read
#eval (cores 4 2).card
#eval (cores 4 3).card
#eval (List.range 4).map (fun i => familyCap 4 i)
#eval horizon 4 3
