import OMAStatements.S_oeis_a339599
import Mathlib

/-!
# Reduction R1 for `oeis-a339599`

Splits Lescot's conjecture on odd quadratically perfect numbers into a finite
machine-checkable range and the residual range:

* `H1` (finite, decidable): among `k < 26`, the only odd quadratically perfect
  numbers are `1` and `3`. This is checked by kernel computation in the companion
  step file.
* `H2` (open core): the same statement for `25 < k`, which is exactly the remaining
  content of Lescot's conjecture.

`main` is a pure case split on `k <= 25`, so the whole conjecture is concentrated
in `H2`.
-/

open OMA.S_oeis_a339599

namespace OMA.R_oeis_a339599_R1

/-- Finite computational verification: the only odd quadratically perfect numbers
below `26` are `1` and `3`. -/
def H1 : Prop :=
  ∀ k ∈ Finset.range 26, Odd k → IsQuadraticallyPerfect k → k = 1 ∨ k = 3

/-- General remaining case: the conjecture outside the finite box checked in `H1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 25 < k → Odd k → IsQuadraticallyPerfect k → k = 1 ∨ k = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339599.main := by
  intro h1 h2 k hk hq
  by_cases h : k ≤ 25
  · exact h1 k (Finset.mem_range.mpr (by omega)) hk hq
  · exact h2 k (by omega) hk hq

end OMA.R_oeis_a339599_R1
