import OMAReductions.R_oeis_a262922_R1

/-!
# Step `H1` of the reduction for A262922

`H1` is the eventually additive case: from some index on the gcd in the
recurrence is always one, so every later step is `a(n+1) = a(n) + (n+2) + R`.
Telescoping twice yields `a(n+2T) + a(n) = 2*a(n+T) + T*T`, whose second
difference `T*T` is positive for every `T > 0`, hence the sequence is not
quasi-periodic.  The proof below is self-contained.
-/

open OMA.S_oeis_a262922

namespace OMA.Staged_oeis_a262922

/-- One additive step, valid once every gcd from `N` on is one. -/
private theorem step_of_coprime (R initial N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → Nat.gcd (sequence R initial n) (n + 2) = 1)
    (k : ℕ) (hk : N ≤ k) :
    sequence R initial (k + 1) = sequence R initial k + (k + 2) + R := by
  have hg : Nat.gcd (sequence R initial k) (k + 2) = 1 := h k hk
  conv_lhs => unfold OMA.S_oeis_a262922.sequence
  rw [if_pos hg]

/-- In the eventually additive case the second difference equals `T*T`. -/
private theorem additive_eq (R initial N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → Nat.gcd (sequence R initial n) (n + 2) = 1) :
    ∀ T n : ℕ, N ≤ n →
      sequence R initial (n + 2 * T) + sequence R initial n
        = 2 * sequence R initial (n + T) + T * T := by
  intro T
  induction T with
  | zero =>
    intro n hn
    simp only [Nat.mul_zero, Nat.add_zero]
    omega
  | succ T ih =>
    intro n hn
    have hA : sequence R initial (n + 2 * T + 1)
        = sequence R initial (n + 2 * T) + (n + 2 * T + 2) + R :=
      step_of_coprime R initial N h (n + 2 * T) (by omega)
    have hB : sequence R initial (n + 2 * T + 1 + 1)
        = sequence R initial (n + 2 * T + 1) + (n + 2 * T + 1 + 2) + R :=
      step_of_coprime R initial N h (n + 2 * T + 1) (by omega)
    have hC : sequence R initial (n + T + 1)
        = sequence R initial (n + T) + (n + T + 2) + R :=
      step_of_coprime R initial N h (n + T) (by omega)
    have hih := ih n hn
    have hsq : (T + 1) * (T + 1) = T * T + 2 * T + 1 := by ring
    have e1 : n + 2 * (T + 1) = n + 2 * T + 1 + 1 := by ring
    have e2 : n + (T + 1) = n + T + 1 := by ring
    rw [e1, e2, hsq, hB, hA, hC]
    omega

/-- The eventually additive case is not quasi-periodic. -/
theorem main : OMA.R_oeis_a262922_R1.H1 := by
  intro R initial hR hi hex
  obtain ⟨N, hN⟩ := hex
  intro hqp
  obtain ⟨T, M, hT, hper⟩ := hqp
  have hkey := additive_eq R initial N hN T (max N M) (le_max_left N M)
  have hnd := hper (max N M) (le_max_right N M)
  have hpos : 0 < T * T := mul_pos hT hT
  omega

end OMA.Staged_oeis_a262922

theorem OMA.solution : OMA.R_oeis_a262922_R1.H1 := OMA.Staged_oeis_a262922.main
