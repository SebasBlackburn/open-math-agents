import OMAStatements.S_oeis_a338338
import Mathlib

/-!
# A338338: splitting surjectivity at the value 1000

The target asks that the lexicographically least valid sequence `a` maps the
positive integers bijectively onto the positive integers. Injectivity and
positivity are immediate consequences of `Valid`; the whole difficulty is
surjectivity, i.e. that every positive integer occurs in `a`.

`H1` is the finite-range part: every value up to 1000 occurs. It is a finite
computation about the (conjecturally existing) lex-least sequence.
`H2` is the remaining open core: every value above 1000 occurs; this is the
surjectivity statement for large values, and it is where the difficulty of the
original conjecture sits.
-/

open OMA.S_oeis_a338338

namespace OMA.R_oeis_a338338_R1

/-- Bounded range: every positive integer at most 1000 occurs as some `a x`
with `x ≥ 1`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), LexLeast a → ∀ y : ℕ, 1 ≤ y → y ≤ 1000 → ∃ x : ℕ, 1 ≤ x ∧ a x = y

/-- Open core: every integer strictly larger than 1000 occurs as some `a x`
with `x ≥ 1`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), LexLeast a → ∀ y : ℕ, 1000 < y → ∃ x : ℕ, 1 ≤ x ∧ a x = y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338338.main := by
  intro h1 h2 a ha
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact Nat.succ_le_of_lt (ha.1.1 x hx)
  · exact ha.1.2.1
  · intro y hy
    by_cases h : y ≤ 1000
    · obtain ⟨x, hx, rfl⟩ := h1 a ha y hy h
      exact ⟨x, hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := h2 a ha y (Nat.lt_of_not_le h)
      exact ⟨x, hx, rfl⟩

end OMA.R_oeis_a338338_R1
