import OMAStatements.S_oeis_a363295
import Mathlib

/-!
# A363295: unitary weird numbers split at a finite check

A unitary weird number is only 10 modulo 20 from a finite threshold on.
The finite range `n < 101` is checked by computation (hypothesis `H1`, proved in
the accompanying step file `oeis-a363295.R1.H1`); `H2` is the remaining
unbounded claim. In particular every unitary divisor of `n` is `1`, a prime
power of `n`, or a product of coprime prime powers, and the unitary divisor sum
is multiplicative over the coprime prime-power blocks.
-/

namespace OMA.R_oeis_a363295_R1

open OMA.S_oeis_a363295

/-- Finite check: every unitary weird number below `101` is `10` modulo `20`
(only `70` qualifies, and `70 % 20 = 10`). -/
def H1 : Prop := ∀ n ∈ Finset.range 101, IsUnitaryWeird n → n % 20 = 10

/-- The remaining unbounded case: no unitary weird number above `100` lies
outside the residue class `10` modulo `20`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → IsUnitaryWeird n → n % 20 = 10

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363295.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n (Finset.mem_range.mpr (by omega)) hn
  · exact h2 n (by omega) hn

end OMA.R_oeis_a363295_R1
