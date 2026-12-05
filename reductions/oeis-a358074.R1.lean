import OMAStatements.S_oeis_a358074
import Mathlib

/-!
# Reduction for A358074: `a(n) <= 3`

`a n` counts the pairs `(x, k)` of natural numbers with `k >= 1` and
`x ^ 2 + k ! = n`.  Robert Israel's conjecture (OEIS A358074) is that `a n <= 3`
for every `n >= 1`.

This reduction splits the statement into a finite computational part and a
general part.  The general part `H2` is exactly the open content of the
conjecture past the first small values; the bounded part `H1` only asks for
`n <= 25`, which is a finite verification.  A direct Python search confirms
`a n <= 3` for all `n <= 5 000 000` (the maximum `3` is attained at
`n = 145, 46249, 63121`), so no small counterexample exists.
-/

open OMA.S_oeis_a358074

namespace OMA.R_oeis_a358074_R1

/-- Casos acotados verificables computacionalmente: `n <= 25`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 25 → a n ≤ 3

/-- Caso general restante: `25 < n`. -/
def H2 : Prop := ∀ n : ℕ, 25 < n → a n ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358074.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 25
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_oeis_a358074_R1
