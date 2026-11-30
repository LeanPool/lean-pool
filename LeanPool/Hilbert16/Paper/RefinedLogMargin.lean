/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import LeanPool.Hilbert16.Paper.RefinedRationalMargin

/-!
# Refined logarithm margin for the exact target exponent

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.2, lines 109–122,
and §4.2, lines 446–450. DAG node `A05_RefinedLogMargin` supplies the local numerical
completion allowed by `coord/PROOF_ROUTE.md`. The source's displayed integer witness
proves the exponent `2221 / 1000`; its six-decimal asymptotic claim requires the finer
comparison used here, with the rational upper bound `203922301 / 1000000`.

This module bounds the two logarithms by finite sums and uses
`refined_rational_margin` for the strict arithmetic comparison.
-/

@[expose] public section

namespace Hilbert16

/-- The refined rational upper bound on the Perron root has the required logarithm margin.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.2, lines 109–122,
and §4.2, lines 446–450, with the local numerical completion described in
`coord/PROOF_ROUTE.md` and DAG node `A05_RefinedLogMargin`. The refined finite
certificate is an agent-written completion, not a claim printed in the manuscript.

Proof: Put `U = 203922301 / 1000000`, `a = 1 / 3`, `b = 111 / 623`, and
`c = 75922301 / 331922301`, as reals. Define local finite expressions
`S(t) = 2 * ∑ i ∈ Finset.range 12, t^(2*i+1) / (2*i+1)` and
`E(t) = 2 * t^25 / (1-t^2)`, with natural powers and denominators cast to the reals.
The inequalities `3 * 111 = 333 < 623` and
`3 * 75922301 = 227766903 < 331922301` show that each of `a`, `b`, and `c`
lies in `(0, 1/3]`. Hence each is less than 1, all denominators `1-t^2` are
positive, and every summand denominator `2*i+1` is positive.

For each of these three parameters, apply `Real.sum_range_le_log_div` and
`Real.log_div_le_sum_range_add` with `n = 12`. Multiply by the positive scalar 2
to obtain `S(t) ≤ Real.log ((1+t)/(1-t)) ≤ S(t)+E(t)`. The factor 2 is necessary
because the Mathlib estimates bound half the logarithm. The highest summand power
is 23 and the upper remainder power is 25.

Exact rational identities give `(1+a)/(1-a) = 2` and
`(1+b)/(1-b) = (734/623)/(512/623) = 367/256`. For the third parameter,
`(1+c)/(1-c) = (407844602/331922301)/(256000000/331922301)`
`= 203922301/128000000 = U/128`. Every canceled denominator is positive.

The factorizations `367 = 2^8 * (367/256)` and `U = 2^7 * (U/128)` have
positive factors. Applying `Real.log_mul` and `Real.log_pow` therefore gives
`Real.log 367 = 8 * Real.log 2 + Real.log (367/256)` and
`Real.log U = 7 * Real.log 2 + Real.log (U/128)`.

Set `L = 8*S(a)+S(b)` and `H = 7*(S(a)+E(a))+S(c)+E(c)`.
Use the lower bounds for `a` and `b` to obtain `L ≤ Real.log 367`.
Use the upper bounds for `a` and `c` to obtain `Real.log U ≤ H`.
The positive multipliers 8 and 7 preserve the directions of these inequalities.

The imported theorem `refined_rational_margin` gives `555251*H < 500000*L`
by expanding the twelve-term sums and normalizing the resulting rational inequality.

Finally, the coefficients 555251 and 500000 are positive, so
`555251 * Real.log U ≤ 555251*H < 500000*L ≤ 500000 * Real.log 367`.
The strict middle comparison supplies the required strictness.
-/
theorem refined_log_margin :
    (555251 : ℝ) * Real.log ((203922301 : ℝ) / 1000000) <
      (500000 : ℝ) * Real.log 367 := by
  let S : ℝ → ℝ := fun t ↦
    2 * ∑ i ∈ Finset.range 12, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)
  let E : ℝ → ℝ := fun t ↦ 2 * t ^ (25 : ℕ) / (1 - t ^ (2 : ℕ))
  have lower (t : ℝ) (ht₀ : 0 ≤ t) (ht : t < 1) :
      S t ≤ Real.log ((1 + t) / (1 - t)) := by
    dsimp only [S]
    push_cast
    linarith only [Real.sum_range_le_log_div ht₀ ht 12]
  have upper (t : ℝ) (ht₀ : 0 ≤ t) (ht : t < 1) :
      Real.log ((1 + t) / (1 - t)) ≤ S t + E t := by
    dsimp only [S, E]
    push_cast
    have h := Real.log_div_le_sum_range_add ht₀ ht 12
    norm_num only at h
    rw [mul_div_assoc]
    linarith only [h]
  have ha : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  have hb : (1 + (111 / 623 : ℝ)) / (1 - 111 / 623) = 367 / 256 := by norm_num
  have hc : (1 + (75922301 / 331922301 : ℝ)) / (1 - 75922301 / 331922301) =
      (203922301 / 1000000) / 128 := by norm_num
  have ha_lower := lower (1 / 3) (by norm_num) (by norm_num)
  have hb_lower := lower (111 / 623) (by norm_num) (by norm_num)
  have ha_upper := upper (1 / 3) (by norm_num) (by norm_num)
  have hc_upper := upper (75922301 / 331922301) (by norm_num) (by norm_num)
  rw [ha] at ha_lower ha_upper
  rw [hb] at hb_lower
  rw [hc] at hc_upper
  have log367 : Real.log 367 = 8 * Real.log 2 + Real.log (367 / 256) := by
    calc
      Real.log 367 = Real.log ((2 : ℝ) ^ 8 * (367 / 256)) := by norm_num
      _ = Real.log ((2 : ℝ) ^ 8) + Real.log (367 / 256) :=
        Real.log_mul (by norm_num) (by norm_num)
      _ = 8 * Real.log 2 + Real.log (367 / 256) := by rw [Real.log_pow]; norm_num
  have logU : Real.log ((203922301 : ℝ) / 1000000) =
      7 * Real.log 2 + Real.log ((203922301 / 1000000) / 128) := by
    calc
      Real.log ((203922301 : ℝ) / 1000000) =
          Real.log ((2 : ℝ) ^ 7 * ((203922301 / 1000000) / 128)) := by norm_num
      _ = Real.log ((2 : ℝ) ^ 7) + Real.log ((203922301 / 1000000) / 128) :=
        Real.log_mul (by norm_num) (by norm_num)
      _ = 7 * Real.log 2 + Real.log ((203922301 / 1000000) / 128) := by
        rw [Real.log_pow]
        norm_num
  have hL : 8 * S (1 / 3) + S (111 / 623) ≤ Real.log 367 := by
    linarith only [ha_lower, hb_lower, log367]
  have hH : Real.log ((203922301 : ℝ) / 1000000) ≤
      7 * (S (1 / 3) + E (1 / 3)) + S (75922301 / 331922301) +
        E (75922301 / 331922301) := by
    linarith only [ha_upper, hc_upper, logU]
  have margin :
      555251 * (7 * (S (1 / 3) + E (1 / 3)) + S (75922301 / 331922301) +
        E (75922301 / 331922301)) < 500000 * (8 * S (1 / 3) + S (111 / 623)) :=
    refined_rational_margin
  linarith only [hL, hH, margin]

end Hilbert16
