import OMAStatements.S_oeis_a232270
import Mathlib

/-!
# A232270: reduction to a finite verified window and a general tail

The conjecture splits at `n = 105`: the exceptional values `2, 3, 4, 29, 70, 105`
all lie in the finite window `n ≤ 105` (`H1`), while for the tail `105 < n` one only
needs positivity and the fact that `a n` is never `1` (`H2`).
-/

namespace OMA.R_oeis_a232270_R1

open OMA.S_oeis_a232270

/-- Finite window: positivity for `1 < n ≤ 105` and the complete description of the
level set `a n = 1` inside `n ≤ 105`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → n ≤ 105 → 0 < a n) ∧
    (∀ n : ℕ, n ≤ 105 → (a n = 1 ↔ n ∈ ({2, 3, 4, 29, 70, 105} : Set ℕ)))

/-- General tail: for `105 < n`, `a n` is positive and never equal to `1`. -/
def H2 : Prop :=
  (∀ n : ℕ, 105 < n → 0 < a n) ∧
    (∀ n : ℕ, 105 < n → a n ≠ 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232270.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases h : n ≤ 105
    · exact h1.1 n hn h
    · exact h2.1 n (by omega)
  · ext n
    constructor
    · intro ha
      by_cases h : n ≤ 105
      · exact (h1.2 n h).1 ha
      · exact absurd ha (h2.2 n (by omega))
    · intro hnmem
      by_cases h : n ≤ 105
      · exact (h1.2 n h).2 hnmem
      · exfalso
        have hmem : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 29 ∨ n = 70 ∨ n = 105 := by
          simpa using hnmem
        omega

end OMA.R_oeis_a232270_R1
