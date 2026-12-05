import OMAStatements.S_oeis_a322072
import Mathlib

/-!
Reduction for OEIS A322072: the difference `a (n + 1) - a n` of consecutive row sums of the
triangle A322071 is a perfect square exactly for `n = 1, 5, 6`.

The target splits into two independent pieces:

* `H1` is the finite range `1 <= n <= 30`; it is a finite computation (the sum defining `a` is
  bounded and `Nat.sqrt` is computable), so it is decidable by evaluation.
* `H2` is the general range `30 < n`, where all the arithmetic difficulty of the conjecture lives.

`H1` uses the computable criterion `Nat.sqrt d * Nat.sqrt d = d` for `IsSquare d` on natural
numbers; the equivalence with `IsSquare` is `isSquare_iff_sqrt` below. Neither piece is proved
here; `main` only shows that they imply the exact target.
-/

open OMA.S_oeis_a322072

namespace OMA.R_oeis_a322072_R1

/-- For natural numbers, the computable criterion `Nat.sqrt d * Nat.sqrt d = d` is `IsSquare d`. -/
theorem isSquare_iff_sqrt (d : ℕ) : IsSquare d ↔ Nat.sqrt d * Nat.sqrt d = d := by
  constructor
  · rintro ⟨r, hr⟩
    rw [hr, Nat.sqrt_eq]
  · intro h
    exact ⟨Nat.sqrt d, h.symm⟩

/-- The conjecture on the bounded range `1 <= n <= 30`, decidable by computation. -/
def H1 : Prop :=
  ∀ n ∈ Finset.Icc 1 30,
    (Nat.sqrt (a (n + 1) - a n) * Nat.sqrt (a (n + 1) - a n) = a (n + 1) - a n ↔
      n = 1 ∨ n = 5 ∨ n = 6)

/-- The conjecture on the general range `30 < n` (the open part). -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n → ¬ IsSquare (a (n + 1) - a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322072.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 30
  · have h := h1 n (Finset.mem_Icc.mpr ⟨hn, hle⟩)
    exact (isSquare_iff_sqrt (a (n + 1) - a n)).trans (h1 n (Finset.mem_Icc.mpr ⟨hn, hle⟩))
  · have hgt : 30 < n := by omega
    have hns : ¬ IsSquare (a (n + 1) - a n) := h2 n hgt
    constructor
    · intro hs
      exact absurd hs hns
    · intro hp
      omega

end OMA.R_oeis_a322072_R1
