import OMAStatements.S_oeis_a385194
import Mathlib

/-!
# Reduction oeis-a385194.R1

A385194 conjectures that every `n` not divisible by `3` or `11` is reached from
`1` by repeated doubling and/or decimal digit reversal (the easy half, that
multiples of `3` and `11` are never reached, is an invariant argument). The
conjecture is a connectivity statement for this digit-reversal/doubling graph
whose shortest paths are long and irregular (`a(5) = 37`, `a(7) = 29`), so it is
split into a bounded computational part and the remaining general tail.

`H1` is the claim for every starting value at most `25`; it is settled by
exhibiting explicit doubling/reversal chains. `H2` is the same claim for all
larger values, which is the genuinely open part.
-/

namespace OMA.R_oeis_a385194_R1

open OMA.S_oeis_a385194

/-- Bounded part: every `n` with `1 ≤ n ≤ 25` not divisible by `3` or `11` is
reached from `1` (explicit chains, shortest one has length 37). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 25 → ¬ 3 ∣ n → ¬ 11 ∣ n → Relation.ReflTransGen Step 1 n

/-- The remaining open tail: reachability for every `n > 25` coprime to `33`. -/
def H2 : Prop :=
  ∀ n : ℕ, 25 < n → ¬ 3 ∣ n → ¬ 11 ∣ n → Relation.ReflTransGen Step 1 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385194.main := by
  intro h1 h2 n hn h3 h11
  by_cases h : n ≤ 25
  · exact h1 n hn h h3 h11
  · exact h2 n (by omega) h3 h11

end OMA.R_oeis_a385194_R1
