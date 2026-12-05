import OMAStatements.S_oeis_a086892
import Mathlib

/-!
# OEIS A086892: bounded verification plus the remaining large range

The Ailon--Rudnick conjecture predicts that `gcd (2 ^ n - 1) (3 ^ n - 1) = 1`
for infinitely many `n`.  There is no known structural recursion in `n`, so we
split the claim into

* `H1`: the finitely many instances `0 <= n < 10`, checked by direct computation;
* `H2`: infinitude of the same set restricted to the remaining range `9 < n`.

`main` is the propositional bookkeeping that `H2` implies the full statement,
since `{n | 9 < n, gcd ... = 1}` is a subset of `{n | 1 <= n, gcd ... = 1}`.
-/

open OMA.S_oeis_a086892

namespace OMA.R_oeis_a086892_R1

/-- The bounded range `n < 10`, decided by direct computation of the gcds. -/
def H1 : Prop :=
  (List.range 10).filter (fun n => Nat.gcd (2 ^ n - 1) (3 ^ n - 1) == 1) =
    [1, 2, 3, 5, 7, 9]

/-- The general range `9 < n`, requiring arithmetic information about the gcds. -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | 9 < n ∧ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086892.main := by
  intro h1 h2
  refine Set.Infinite.mono ?_ h2
  rintro n ⟨hn9, hng⟩
  exact ⟨by omega, hng⟩

end OMA.R_oeis_a086892_R1
