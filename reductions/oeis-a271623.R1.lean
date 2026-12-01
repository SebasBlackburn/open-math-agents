import OMAStatements.S_oeis_a271623
import Mathlib

/-!
# A271623: the orbit of 7 under `n -> 7n+1` (odd) / `n -> n/2` (even) has no repetition

The target is `∀ j k, j < k → term k ≠ term j`, i.e. the orbit never revisits a value.
This is a Collatz-type statement: no cycle of the `7x+1` map other than the known
`1-8-4-2` one is known, and divergence of a single orbit is open. The reduction splits
the claim into a finite kernel-checkable part and the genuinely hard tail:

* `H1` is finite and computable: the first 26 terms are pairwise distinct.
* `H2` is the hard part: a term with index `> 25` never equals any earlier term.
-/

namespace OMA.R_oeis_a271623_R1

open OMA.S_oeis_a271623

/-- Finite part: the first 26 terms (indices `0` to `25`) are pairwise distinct.
Computationally verifiable, e.g. by `decide`. -/
def H1 : Prop :=
  ∀ j k : Fin 26, (j : ℕ) < (k : ℕ) → term (k : ℕ) ≠ term (j : ℕ)

/-- Tail (Collatz-type core): every term with index `> 25` differs from all earlier terms,
including the initial segment `j ≤ 25`. -/
def H2 : Prop :=
  ∀ j k : ℕ, 25 < k → j < k → term k ≠ term j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271623.main := by
  intro h1 h2 j k hjk
  by_cases hk : k ≤ 25
  · have hj : j < 26 := by omega
    exact h1 ⟨j, hj⟩ ⟨k, by omega⟩ (by simpa using hjk)
  · push_neg at hk
    exact h2 j k hk hjk

end OMA.R_oeis_a271623_R1
