/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

public import LeanPool.LargePrimeGaps.Defs

/-!
# The three published theorems (paper, §5.1)

Theorem 1.1 and Corollary 1.2 use three published theorems that are not formalised here. Each is
a `def … : Prop`, transcribed from the original statement, and enters the theorems that use it as
an explicit hypothesis; none is an axiom.

* `BHP`: Baker, Harman, Pintz, *The difference between consecutive primes, II*, Proc. London Math.
  Soc. (3) 83 (2001) 532–562, Theorem 1 (paper, Theorem 5.1).
* `Sander`: J. W. Sander, *On numbers with a large prime power factor*, Acta Math. Hungar. 63
  (1994) 149–165, Theorem 1 (paper, Theorem 5.2), notation adapted.
* `ST76`: T. N. Shorey, R. Tijdeman, *On the greatest prime factors of polynomials at integer
  points*, Compositio Math. 33 (1976) 187–195, Corollary on p. 188 (paper, Theorem 5.3), notation
  adapted.

Where the quotation leaves a choice open, the weakest reading consistent with the source is taken;
the choice is stated in each docstring. Each `Prop` is implied by the published theorem. Only
`BHP`, `Sander` with `j = 1`, `ν = 1/2`, and `ST76` with `A = 3` are used.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real

/-- **Baker–Harman–Pintz** (Proc. London Math. Soc. (3) 83 (2001) 532–562, Theorem 1), as
quoted in the paper (Theorem 5.1): there is `y₀` such that for `y ≥ y₀` the interval
`[y - y ^ 0.525, y]` contains a prime.

Reading: `y` ranges over the integers only. The source states it for real `y`, which implies
this weaker form; the proof of Theorem 1.1 only uses integer `y`. -/
def BHP : Prop :=
  ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
    ∃ p : ℕ, p.Prime ∧ (y : ℝ) - (y : ℝ) ^ (0.525 : ℝ) ≤ p ∧ p ≤ y

/-- **Sander** (Acta Math. Hungar. 63 (1994) 149–165, Theorem 1), notation adapted as in the
paper (Theorem 5.2): let `j ≥ 1` and `ν > 0`. There are `δ_S > 0` and `k_S`,
depending only on `j` and `ν`, such that for all `k > k_S` and
`k ^ (1 + ν) ≤ u ≤ k ^ (δ_S (log k / log log k) ^ (1/2))` we have
`P_j(u, k) ≫ k ^ (1/j + c₇ (log k / log u) ^ 2)`, where `c₇ > 0` and the implied constant `C`
depend only on `j` and `ν`.

Reading: `k`, `u` are integers; `≫` is `∃ C > 0, C · (…) ≤ P_j(u, k)`, with `C` and `c₇`
chosen after `j`, `ν` (as `δ_S`, `k_S`); `(…) ^ (1/2)` is `√`. -/
def Sander : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ ν : ℝ, 0 < ν → ∃ δS > (0 : ℝ), ∃ kS : ℕ, ∃ c₇ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ k u : ℕ, kS < k → (k : ℝ) ^ (1 + ν) ≤ u →
      (u : ℝ) ≤ (k : ℝ) ^ (δS * √(log k / log (log k))) →
      C * (k : ℝ) ^ (1 / (j : ℝ) + c₇ * (log k / log u) ^ 2) ≤ runLargestPrimeWithPower j u k

/-- **Shorey–Tijdeman** (Compositio Math. 33 (1976) 187–195, Corollary on p. 188), notation
adapted as in the paper (Theorem 5.3): let `A > 0`. There is
`c_ST = c_ST(A) > 0` such that for all integers `n > e^{e^e}` and `2 ≤ h ≤ exp ((log₂ n) ^ A)`,
`P[∏_{i=1}^h (n + i)] ≥ c_ST h (log₂ n / log₃ n) (log h + log₃ n)`. -/
def ST76 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ cST > (0 : ℝ), ∀ n h : ℕ, exp (exp (exp 1)) < n → 2 ≤ h →
    (h : ℝ) ≤ exp (log (log n) ^ A) →
    cST * h * (log (log n) / log (log (log n))) * (log h + log (log (log n))) ≤
      largestPrimeFactor (∏ i ∈ Icc 1 h, (n + i))

end LargePrimeGaps
