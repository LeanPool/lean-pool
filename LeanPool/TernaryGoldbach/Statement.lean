/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Statements

The ternary Goldbach conjecture (Helfgott's theorem): every odd integer `n > 5` is a sum of
three primes. The finite and asymptotic versions let applications combine bounds on
complementary ranges.
-/

@[expose] public section

namespace TernaryGoldbach

/-- `n` is a sum of three primes. -/
def IsSumOfThreePrimes (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

/-- The ternary Goldbach conjecture: every odd `n > 5` is a sum of three primes. -/
def Statement : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → IsSumOfThreePrimes n

/-- Ternary Goldbach for odd `n` with `5 < n ≤ N`. -/
def TernaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → n ≤ N → IsSumOfThreePrimes n

/-- Ternary Goldbach for odd `n ≥ C`. -/
def TernaryGoldbachFrom (C : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → C ≤ n → IsSumOfThreePrimes n

/-- A finite verification and an asymptotic result with matching ranges give the full
statement. -/
theorem statement_of_upTo_of_from {C : ℕ} (h₁ : TernaryGoldbachUpTo C)
    (h₂ : TernaryGoldbachFrom C) : Statement := by
  intro n hn h5
  rcases le_or_gt C n with h | h
  · exact h₂ n hn h
  · exact h₁ n hn h5 h.le

/-! ## Hypotheses

The analytic proof uses David Platt's finite-height verifications for primitive
Dirichlet L-functions and for the Riemann zeta function. -/

/-- For every primitive character `χ` of conductor `q`, GRH holds for `L(s, χ)` up to height
`10⁸/q` if `q ≤ 3·10⁵` is odd, and up to height `max(10⁸/q, 200 + 7.5·10⁷/q)` if
`q ≤ 4·10⁵` is even.

For `q > 1` the bounds restrict Platt's Dirichlet verification in Theorem 7.1.
For `q = 1` his zeta verification in Theorem 5.1 reaches height `30,610,046,000`.
[Dirichlet verification](https://arxiv.org/abs/1305.3087) ·
[Zeta verification](https://doi.org/10.1090/mcom/3198) -/
def PlattGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 1e8 / q → ρ.re = 1 / 2) ∧
    (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ max (1e8 / q : ℝ) (200 + 7.5e7 / q) → ρ.re = 1 / 2)

end TernaryGoldbach
