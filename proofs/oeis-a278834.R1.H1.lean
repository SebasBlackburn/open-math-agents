import OMAReductions.R_oeis_a278834_R1
import Mathlib

/-!
Step `H1` of reduction `oeis-a278834.R1`: for the 26 values `n ≤ 25` the digit sum
of `F n` minus `n` stays below `92`.  Each case is a closed computation, so
`interval_cases` followed by `decide` finishes it.
-/

theorem main : OMA.R_oeis_a278834_R1.H1 := by
  intro n hn
  interval_cases n <;> decide

theorem OMA.solution : OMA.R_oeis_a278834_R1.H1 := main
