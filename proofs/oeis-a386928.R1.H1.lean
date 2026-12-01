import OMAReductions.R_oeis_a386928_R1
import Mathlib

/-!
# oeis-a386928, step H1 of the reduction R1

`H1` is the finite bookkeeping part of the reduction `R_oeis_a386928_R1`: every
tabulated entry of A386928 with `29 <= n <= 87` is `0`, `1` or `2`.

This is a bounded computation: split the 59 values of the range and let the
kernel evaluate `List.getD` on the literal table.  No elliptic curve theory is
involved, so the step closes completely.

Credit: @SebasBlackburn
-/

open OMA.R_oeis_a386928_R1

theorem main : OMA.R_oeis_a386928_R1.H1 := by
  intro n hn1 hn2
  interval_cases n <;> decide

theorem OMA.solution : OMA.R_oeis_a386928_R1.H1 := main
