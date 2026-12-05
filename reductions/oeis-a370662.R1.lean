import OMAStatements.S_oeis_a370662
import Mathlib

-- Reduction oeis-a370662.R1 of the A370662 conjecture on Catalan numbers and `2^r - 1`.
-- Credit: @luciusacarr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A370662: the only terms of the form `2^r - 1` with `3 ∤ catalan (2^r - 1)` are `0, 1, 3, 31, 255`

The OEIS entry records the conjecture as verified numerically for `r < 400` through the ternary
criterion (Deutsch-Sagan: `3 ∣ catalan m` iff the ternary expansion of `m` contains a `2`), and it
is not known in general.

We split the statement at `r = 8`:

* `H1` is the finite range `r ≤ 8`, i.e. the values `2^r - 1 = 0, 1, 3, 7, 15, 31, 63, 127, 255`.
  This is a decidable computation: `catalan` is Mathlib's `Nat.catalan` (A000108), and the answer is
  `¬ 3 ∣ catalan (2^r - 1)` precisely for `2^r - 1 ∈ {0, 1, 3, 31, 255}`.
* `H2` is the remaining range `8 < r`, i.e. the genuinely open part of the entry.

`main` is the case split on `r ≤ 8`.
-/

namespace OMA.R_oeis_a370662_R1

/-- Bounded cases: for `r ≤ 8` (so `2^r - 1 ≤ 255`), `3` fails to divide the Catalan number
`catalan (2^r - 1)` exactly for `2^r - 1 ∈ {0, 1, 3, 31, 255}`. -/
def H1 : Prop :=
  ∀ r : ℕ, r ≤ 8 →
    (¬ 3 ∣ catalan (2 ^ r - 1) ↔ 2 ^ r - 1 ∈ ({0, 1, 3, 31, 255} : Finset ℕ))

/-- General remaining case `8 < r` (the open part of the OEIS entry). -/
def H2 : Prop :=
  ∀ r : ℕ, 8 < r →
    (¬ 3 ∣ catalan (2 ^ r - 1) ↔ 2 ^ r - 1 ∈ ({0, 1, 3, 31, 255} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370662.main := by
  intro h1 h2 r
  by_cases hr : r ≤ 8
  · exact h1 r hr
  · exact h2 r (by omega)

end OMA.R_oeis_a370662_R1
