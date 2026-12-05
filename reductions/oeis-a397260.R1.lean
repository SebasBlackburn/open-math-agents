import OMAStatements.S_oeis_a397260
import Mathlib

/-!
# Record indices in A093811: a finite base case

The five record families of A397260 are split at `k = 5`.
`H1` collects the finitely many small members of the five families (`k ≤ 5`).
`H2` collects the remaining members (`5 < k`), which is the open asymptotic part.
The reduction is the resulting case split on `k`.
-/

open OMA.S_oeis_a397260

namespace OMA.R_oeis_a397260_R1

/-- The five record families for the finitely many indices with `k ≤ 5`,
a base range that can be checked computationally. -/
def H1 : Prop :=
  (∀ k : ℕ, k ≤ 5 → IsRecord (8 * 10 ^ k - 2)) ∧
  (∀ k : ℕ, k ≤ 5 → IsRecord (16 * 10 ^ k - 4)) ∧
  (∀ k : ℕ, k ≤ 5 → 1 ≤ k → IsRecord (10 ^ k - 4)) ∧
  (∀ k : ℕ, k ≤ 5 → 1 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
  (∀ k : ℕ, k ≤ 5 → 4 < k → IsRecord (10 ^ k - 2))

/-- The five record families in the asymptotic range `5 < k`. -/
def H2 : Prop :=
  (∀ k : ℕ, 5 < k → IsRecord (8 * 10 ^ k - 2)) ∧
  (∀ k : ℕ, 5 < k → IsRecord (16 * 10 ^ k - 4)) ∧
  (∀ k : ℕ, 5 < k → 1 ≤ k → IsRecord (10 ^ k - 4)) ∧
  (∀ k : ℕ, 5 < k → 1 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
  (∀ k : ℕ, 5 < k → 4 < k → IsRecord (10 ^ k - 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397260.main := by
  intro h1 h2
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := h1
  obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases h : k ≤ 5
    · exact h1a k h
    · exact h2a k (by omega)
  · intro k
    by_cases h : k ≤ 5
    · exact h1b k h
    · exact h2b k (by omega)
  · intro k hk
    by_cases h : k ≤ 5
    · exact h1c k h hk
    · exact h2c k (by omega) hk
  · intro k hk
    by_cases h : k ≤ 5
    · exact h1d k h hk
    · exact h2d k (by omega) hk
  · intro k hk
    by_cases h : k ≤ 5
    · exact h1e k h hk
    · exact h2e k (by omega) hk

end OMA.R_oeis_a397260_R1
