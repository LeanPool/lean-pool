/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Finite rational inequalities for the refined logarithm estimate

The proof of [Lemma 2.15 of Liu, Qin and Sun](https://arxiv.org/html/2611.37789v1#S2.Thmthm15) uses finite logarithm sums and
rational remainders to certify the exponent `555251 / 250000`. This module checks
their strict comparison by evaluating the sums in real arithmetic.
-/

@[expose] public section

open scoped BigOperators

namespace Hilbert16

/-- The strict finite rational comparison needed by the refined logarithm margin.

This supplies the finite rational comparison in the proof of Lemma 2.15.

Proof: Use the explicit local `S`, `E`, `a`, `b`, and `c` in the statement. The sum
has twelve terms, indexed by the naturals 0 through 11, with highest power 23. The
remainder has power 25. All summand denominators are positive integers cast to the reals.
Lean expands the sums with `Finset.sum_range_succ` and checks the resulting strict
rational inequality, including both full remainders, with `norm_num`.

The size of the margin can also be seen from the rational bounds
`693147/1000000 ≤ S a`, `360184/1000000 ≤ S b`, and `S c + E c ≤ 465710/1000000`.
At `a = 1/3` the remaining error is `E a = 1/(4*3^23) ≤ 1/1000000000`.
Subtracting the left-hand side from the right-hand side gives
`113243*S a + 500000*S b - 555251*(S c + E c) - 3886757*E a`.
These four bounds give a lower bound of
`(102511*1000 - 3886757)/1000000000 = 98624243/1000000000 > 0`.
-/
theorem refined_rational_margin :
    let S : ℝ → ℝ := fun t ↦
      2 * ∑ i ∈ Finset.range 12, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)
    let E : ℝ → ℝ := fun t ↦ 2 * t ^ (25 : ℕ) / (1 - t ^ (2 : ℕ))
    let a : ℝ := 1 / 3
    let b : ℝ := 111 / 623
    let c : ℝ := 75922301 / 331922301
    555251 * (7 * (S a + E a) + S c + E c) < 500000 * (8 * S a + S b) := by
  -- Exact rational normalization checks all twelve terms and both full remainders.
  norm_num [Finset.sum_range_succ]

end Hilbert16
