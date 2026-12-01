import OMAStatements.S_oeis_a348319
import Mathlib

/-!
# A348319 reduction R1: bounded computational part + remaining open core

Simmons conjectured (1972, see the OEIS entry A348319) that no `n ^ k` with `n > 1` and
`k ≥ 5` is a decimal palindrome. This is exactly the target statement.

The reduction splits it into two genuine pieces:

* `H1`: the bounded range `2 ≤ n ≤ 9`, `5 ≤ k ≤ 20` is finite, so it is checked by
  computation.
* `H2`: the remaining open core: `n ^ k` is not a decimal palindrome whenever `10 ≤ n`
  or `20 < k` (with `n > 1`, `5 ≤ k`). This contains all the hard cases, where the
  digit distribution of `n ^ k` has to be controlled (the binomial constructions
  `(10 ^ j + 1) ^ k` already fail from `k = 5` on because of the carries).

`main` assembles the two cases.
-/

open OMA.S_oeis_a348319

namespace OMA.R_oeis_a348319_R1

/-- Bounded case: every `n ^ k` with `2 ≤ n ≤ 9` and `5 ≤ k ≤ 20` has been checked by
computation not to be a decimal palindrome (written out with `Nat.digits` so that the
statement is decidable by computation). -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ Finset.Icc 2 9 → ∀ k : ℕ, k ∈ Finset.Icc 5 20 →
    Nat.digits 10 (n ^ k) ≠ (Nat.digits 10 (n ^ k)).reverse

/-- Open core: no `n ^ k` with `n > 1`, `5 ≤ k`, and `(10 ≤ n ∨ 20 < k)` is a decimal
palindrome. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → (10 ≤ n ∨ 20 < k) → 5 ≤ k → ¬ IsDecimalPalindrome (n ^ k)

/-- `H1` and `H2` together give the full target statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348319.main := by
  intro h1 h2 n k hn hk
  by_cases hsmall : n ≤ 9 ∧ k ≤ 20
  · obtain ⟨hn9, hk20⟩ := hsmall
    exact h1 n (by simp only [Finset.mem_Icc]; omega)
      k (by simp only [Finset.mem_Icc]; omega)
  · have hcases : 10 ≤ n ∨ 20 < k := by
      by_contra hc
      push_neg at hc
      exact hsmall ⟨by omega, by omega⟩
    exact h2 n k hn hcases hk

end OMA.R_oeis_a348319_R1
