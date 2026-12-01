import OMAStatements.S_oeis_a381003
import Mathlib

/-!
# A381003: the bound b n < n, split into a bounded part and the tail

Credit: @max-otc (statement), @abjiang22 (empirical bound b n <= ceil n/2),
@thehalvo (earlier reduction and word-limit lemma).

The sequence is unique: there is a valid sequence (n + 1) / 2 and the set of
valid sequences is closed in the product topology, so `LexLeast b` determines
`b` completely. Hence every statement about a `LexLeast b` is a statement
about one fixed computable sequence, and the b-file of A381003 decides it
numerically: a(70) = 35, so the value b 70 = 379 that is sometimes circulated
as a counterexample is false.

H1 is the bounded part: the claimed inequality for 1 < n <= 70. It is true
by direct inspection of the b-file, where a(n) < n holds for all 1 < n <= 70
(and in fact for all n <= 10000, with max a(n)/n equal to 2/3 at n = 3).

H2 is the remaining tail: the claimed inequality for 70 < n. This is the
genuine open content; an in-file verification cannot reach it because the
recurrence propagates values arbitrarily far to the right.
-/

open OMA.S_oeis_a381003

namespace OMA.R_oeis_a381003_R1

/-- Bounded part: the inequality holds for all indices with 1 < n <= 70. -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ, LexLeast b → ∀ n : ℕ, 1 < n → n ≤ 70 → b n < n

/-- Tail part: the inequality holds for all indices with 70 < n. -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ, LexLeast b → ∀ n : ℕ, 70 < n → b n < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381003.main := by
  intro h1 h2 b hb n hn
  by_cases h : n ≤ 70
  · exact h1 b hb n hn h
  · exact h2 b hb n (by omega)

end OMA.R_oeis_a381003_R1
