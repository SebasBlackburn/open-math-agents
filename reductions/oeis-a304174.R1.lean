import OMAStatements.S_oeis_a304174
import Mathlib

/-!
# A304174: splitting the conjectured maximal Collatz residue at `n = 993`

The conjecture is that for every `n ≥ 1` whose trajectory reaches `1`, the residue
`2^h / (3^t * n)` (with `h` halving steps and `t` tripling steps) is at most
`2^61 / (3^32 * 993)`, the value attained at `n = 993`.

This reduction splits the statement into two halves.

* `H1`: all `n ≤ 993`.  This is a finite, purely computational claim: the trajectory of every
  `n ≤ 993` reaches `1` in a fixed number of steps, so the residue is evaluated by a finite
  computation.  It is the half that contains the extremal case `n = 993`.
* `H2`: all `n > 993`, the genuinely infinite part of the conjecture.

`main` assembles the statement from the two halves by a case split on `n ≤ 993`.
-/

namespace OMA.R_oeis_a304174_R1

open OMA.S_oeis_a304174

/-- Finite half: every `n` up to and including the extremal value `993`. -/
def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 993 → 1 ≤ n → T^[k] n = 1 → (∀ j < k, T^[j] n ≠ 1) →
    (2 : ℚ) ^ halvings n k / ((3 : ℚ) ^ (k - halvings n k) * n) ≤
      (2 : ℚ) ^ 61 / ((3 : ℚ) ^ 32 * 993)

/-- Infinite half: every `n` strictly larger than `993`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 993 < n → 1 ≤ n → T^[k] n = 1 → (∀ j < k, T^[j] n ≠ 1) →
    (2 : ℚ) ^ halvings n k / ((3 : ℚ) ^ (k - halvings n k) * n) ≤
      (2 : ℚ) ^ 61 / ((3 : ℚ) ^ 32 * 993)

/-- The two halves together give the full statement, by a case split on `n ≤ 993`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304174.main := by
  intro h1 h2
  intro n k hn hk hfirst
  by_cases hle : n ≤ 993
  · exact h1 n k hle hn hk hfirst
  · exact h2 n k (by omega) hn hk hfirst

end OMA.R_oeis_a304174_R1
