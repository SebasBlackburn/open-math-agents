import OMAStatements.S_oeis_a301587
import Mathlib

/-!
# Reduction for OEIS A301587

`InSeq m` says that multiplication by `m` sends totient values to totient values, while
`InSeq' m` only asks this for totient values `n > 1`. The equivalence of the two defining
properties of A301587 splits into two independent halves:

* `H1` (provable): `InSeq m` implies `InSeq' m`, since `InSeq'` merely weakens the hypothesis
  from all totient values to those `> 1`.
* `H2` (the open content, Jianing Song's conjecture): every `m` that sends totients `n > 1`
  to totients is itself a totient value `m = phi x` with `x > 0`. This is what supplies the
  missing case `n = 1` in the converse direction.

`theorem main` assembles the target from these two hypotheses.
-/

namespace OMA.R_oeis_a301587_R1

open OMA.S_oeis_a301587

/-- The trivial half of the equivalence: the original property implies the relaxed one. -/
def H1 : Prop := ∀ m : ℕ, InSeq m → InSeq' m

/-- The open half: any `m` sending every totient `n > 1` to a totient is itself a totient,
so the missing case `n = 1` is covered as well. -/
def H2 : Prop := ∀ m : ℕ, InSeq' m → IsTotient m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301587.main := by
  intro h1 h2 m
  constructor
  · exact h1 m
  · intro hm
    refine ⟨hm.1, ?_⟩
    intro n hn
    rcases lt_or_ge 1 n with hlt | hle
    · exact hm.2 n hlt hn
    · rcases Nat.eq_or_lt_of_le hle with h1 | h0
      · subst h1
        simpa using h2 m hm
      · have hzero : n = 0 := by omega
        subst hzero
        simpa using hn

end OMA.R_oeis_a301587_R1
