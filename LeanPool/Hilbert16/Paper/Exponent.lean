/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeanPool.Hilbert16.Paper.RefinedLogMargin

/-!
# The exact exponent in the Hilbert-number lower bound

[Lemma 2.15 of Liu, Qin and Sun](https://arxiv.org/html/2611.37789v1#S2.Thmthm15) proves the strict bound used in Theorem 1.1.

This module proves the numerical comparison from a rational upper bound on the square
root and the logarithm inequality `refined_log_margin`.
-/

@[expose] public section

namespace Hilbert16

/-- The growth exponent in Theorem 1.1 is strictly larger than 2.221004.

Proof: Put `λ = 101 + Real.sqrt 10593`, `U = 203922301 / 1000000` and
`e = 555251 / 250000`, all in the reals. The real square root is nonnegative, so
`λ ≥ 101 > 1`. The exact integer identity
`102922301^2 - 10593 * 1000000^2 = 43134601 > 0` implies
`10593 < (102922301 / 1000000)^2`. Both inputs are nonnegative, so `Real.sqrt_lt`
gives `Real.sqrt 10593 < 102922301 / 1000000`, hence `λ < U`.

By `Real.log_pos`, `0 < Real.log λ`. By `Real.log_lt_log`,
`Real.log λ < Real.log U`. The unconditional refined comparison in DAG node
`A05_RefinedLogMargin` is
`555251 * Real.log U < 500000 * Real.log 367`. Multiplying the preceding strict
logarithm comparison by the positive integer 555251 and chaining the inequalities gives
`555251 * Real.log λ < 500000 * Real.log 367`. Divide by the strictly positive real
`250000 * Real.log λ` to obtain `e < 2 * Real.log 367 / Real.log λ`, as required.
-/
theorem exponent_lower_bound :
    (555251 : ℝ) / 250000 < 2 * Real.log 367 / Real.log (101 + Real.sqrt 10593) := by
  have hsqrt : Real.sqrt 10593 < (102922301 : ℝ) / 1000000 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hone : (1 : ℝ) < 101 + Real.sqrt 10593 := by
    linarith [Real.sqrt_nonneg (10593 : ℝ)]
  have hlog : Real.log (101 + Real.sqrt 10593) <
      Real.log ((203922301 : ℝ) / 1000000) :=
    Real.log_lt_log (by linarith) (by linarith)
  apply (lt_div_iff₀ (Real.log_pos hone)).2
  linarith [refined_log_margin]

end Hilbert16
