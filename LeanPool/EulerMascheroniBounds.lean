/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second-order Euler–Maclaurin bounds for Euler's constant

Source: url:https://scholarlycommons.pacific.edu/euler-works/583/
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.EulerMascheroniBounds.eulerMascheroniConstant_le_upper`,
  `LeanPool.EulerMascheroniBounds.lower_le_eulerMascheroniConstant`
Tags: euler-mascheroni-constant, euler-maclaurin, numerical-bounds, harmonic-numbers
MSC: 11Y60, 40A25, 65B15
-/

@[expose] public section

/-!
## Mathematical overview

Mathlib bounds Euler's constant `γ` by `1/2 < γ < 2/3`, from the monotone sequences
`Hₙ − log (n + 1)` and `Hₙ − log n`, and the pool's `TernaryGoldbach.Prelim.RamPf.harm_bounds`
gives `1/(2(n+1)) ≤ Hₙ − log n − γ ≤ 1/(2n)`. Adding the first terms of the Euler–Maclaurin
series gives much faster sequences: from `n = 4` on, `Hₙ − log n − 1/(2n) + 1/(12n²)` decreases to
`γ`, and the same less `1/(120n⁴)` increases to `γ` (`eulerMascheroniConstant_le_upper`,
`lower_le_eulerMascheroniConstant`). Each step is an inequality between `log (1 + 1/n)` and a
rational function of `n`, which follows from ten terms of the series of the logarithm and
becomes, with `n = k + 4`, a polynomial in `k` with positive coefficients.

At `n = 64 = 2⁶`, with the bound `|log 2 − 287209/414355| ≤ 10⁻¹⁰` of Mathlib, this gives
`0.5772156643 < γ < 0.5772156661` (`eulerMascheroniConstant_bounds`), and then
`1.7810724 < e^γ < 1.7810725` (`exp_eulerMascheroniConstant_bounds`). The precision is limited
by that of `log 2`; the pool's `TernaryGoldbach.Prelim.RamPf.gamma_bounds` is sharper, from the
first-order bounds at `n = 20000`.

In E583 (written 1776, published 1785, pp. 46–47) Euler computes `γ` from the same expansion,
and the number `e^γ`; his `e^γ = 1.78106` has its last figure wrong.
-/

open Real Filter Topology

namespace LeanPool.EulerMascheroniBounds

/-- `Hₙ − log n − 1/(2n) + 1/(12n²)`, which decreases to `γ`. -/
noncomputable def upper (n : ℕ) : ℝ :=
  harmonic n - log n - 1 / (2 * n) + 1 / (12 * n ^ 2)

/-- The same, less `1/(120n⁴)`, which increases to `γ`. -/
noncomputable def lower (n : ℕ) : ℝ := upper n - 1 / (120 * n ^ 4)

/-- The first ten terms of the series of `log (1 + x)`. -/
noncomputable def series (x : ℝ) : ℝ :=
  x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - x ^ 6 / 6 + x ^ 7 / 7 - x ^ 8 / 8 +
    x ^ 9 / 9 - x ^ 10 / 10

theorem abs_log_sub_series {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    |log (1 + x) - series x| ≤ x ^ 11 / (1 - x) := by
  have h := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg, abs_of_pos h0]; exact h1) 10
  rw [abs_neg, abs_of_pos h0, sub_neg_eq_add] at h
  have e : (∑ i ∈ Finset.range 10, (-x) ^ (i + 1) / (i + 1 : ℝ)) + log (1 + x) =
      log (1 + x) - series x := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, series]
    ring
  rwa [e] at h

theorem harmonic_succ_real (n : ℕ) : (harmonic (n + 1) : ℝ) = harmonic n + 1 / (n + 1) := by
  rw [harmonic_succ]
  push_cast
  ring

theorem log_succ {n : ℕ} (hn : 0 < n) :
    log ((n + 1 : ℕ) : ℝ) = log n + log (1 + 1 / n) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← log_mul h.ne' (by positivity)]
  congr 1
  push_cast
  field_simp

/-- The step of `upper`, by the lower bound of the logarithm. -/
theorem upper_succ_le (k : ℕ) : upper (k + 4 + 1) ≤ upper (k + 4) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hn : (0 : ℝ) < (k + 4 : ℕ) := by positivity
  have h1 : 1 / ((k + 4 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hn]; push_cast; linarith
  have hb := abs_le.mp (abs_log_sub_series (one_div_pos.mpr hn) h1)
  have key : 0 ≤ series (1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) : ℝ)) ^ 11 /
      (1 - 1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) + 1 : ℝ) - 1 / (2 * ((k + 4 : ℕ) + 1 : ℝ)) +
      1 / (12 * ((k + 4 : ℕ) + 1 : ℝ) ^ 2) + 1 / (2 * ((k + 4 : ℕ) : ℝ)) -
      1 / (12 * ((k + 4 : ℕ) : ℝ) ^ 2)) := by
    have e : series (1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) : ℝ)) ^ 11 /
        (1 - 1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) + 1 : ℝ) - 1 / (2 * ((k + 4 : ℕ) + 1 : ℝ)) +
        1 / (12 * ((k + 4 : ℕ) + 1 : ℝ) ^ 2) + 1 / (2 * ((k + 4 : ℕ) : ℝ)) -
        1 / (12 * ((k + 4 : ℕ) : ℝ) ^ 2)) =
        (84 * k ^ 8 + 2562 * k ^ 7 + 34170 * k ^ 6 + 260265 * k ^ 5 + 1238125 * k ^ 4 +
          3766559 * k ^ 3 + 7152227 * k ^ 2 + 7731580 * k + 3610020) /
        (2520 * ((k : ℝ) + 4) ^ 10 * ((k : ℝ) + 3) * ((k : ℝ) + 5) ^ 2) := by
      simp only [series]
      push_cast
      have e1 : (1 : ℝ) - 1 / ((k : ℝ) + 4) = ((k : ℝ) + 3) / ((k : ℝ) + 4) := by
        field_simp; ring
      have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
      have h4 : (k : ℝ) + 4 ≠ 0 := by positivity
      have h5 : (k : ℝ) + 4 + 1 ≠ 0 := by positivity
      rw [e1]
      field_simp
      ring
    rw [e]
    positivity
  unfold upper
  rw [harmonic_succ_real (k + 4), log_succ (n := k + 4) (by omega)]
  push_cast at hb key ⊢
  linarith [hb.left, key]

/-- The step of `lower`, by the upper bound of the logarithm. -/
theorem lower_le_succ (k : ℕ) : lower (k + 4) ≤ lower (k + 4 + 1) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hn : (0 : ℝ) < (k + 4 : ℕ) := by positivity
  have h1 : 1 / ((k + 4 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hn]; push_cast; linarith
  have hb := abs_le.mp (abs_log_sub_series (one_div_pos.mpr hn) h1)
  have key : 0 ≤ 1 / (120 * ((k + 4 : ℕ) : ℝ) ^ 4) - 1 / (120 * ((k + 4 : ℕ) + 1 : ℝ) ^ 4) -
      (series (1 / ((k + 4 : ℕ) : ℝ)) + (1 / ((k + 4 : ℕ) : ℝ)) ^ 11 /
      (1 - 1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) + 1 : ℝ) - 1 / (2 * ((k + 4 : ℕ) + 1 : ℝ)) +
      1 / (12 * ((k + 4 : ℕ) + 1 : ℝ) ^ 2) + 1 / (2 * ((k + 4 : ℕ) : ℝ)) -
      1 / (12 * ((k + 4 : ℕ) : ℝ) ^ 2))) := by
    have e : 1 / (120 * ((k + 4 : ℕ) : ℝ) ^ 4) - 1 / (120 * ((k + 4 : ℕ) + 1 : ℝ) ^ 4) -
        (series (1 / ((k + 4 : ℕ) : ℝ)) + (1 / ((k + 4 : ℕ) : ℝ)) ^ 11 /
        (1 - 1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) + 1 : ℝ) - 1 / (2 * ((k + 4 : ℕ) + 1 : ℝ)) +
        1 / (12 * ((k + 4 : ℕ) + 1 : ℝ) ^ 2) + 1 / (2 * ((k + 4 : ℕ) : ℝ)) -
        1 / (12 * ((k + 4 : ℕ) : ℝ) ^ 2))) =
        (60 * k ^ 8 + 1890 * k ^ 7 + 26006 * k ^ 6 + 204150 * k ^ 5 + 997666 * k ^ 4 +
          3082975 * k ^ 3 + 5758905 * k ^ 2 + 5623484 * k + 1819212) /
        (2520 * ((k : ℝ) + 4) ^ 10 * ((k : ℝ) + 3) * ((k : ℝ) + 5) ^ 4) := by
      simp only [series]
      push_cast
      have e1 : (1 : ℝ) - 1 / ((k : ℝ) + 4) = ((k : ℝ) + 3) / ((k : ℝ) + 4) := by
        field_simp; ring
      have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
      have h4 : (k : ℝ) + 4 ≠ 0 := by positivity
      have h5 : (k : ℝ) + 4 + 1 ≠ 0 := by positivity
      rw [e1]
      field_simp
      ring
    rw [e]
    positivity
  unfold lower upper
  rw [harmonic_succ_real (k + 4), log_succ (n := k + 4) (by omega)]
  push_cast at hb key ⊢
  linarith [hb.right, key]

theorem tendsto_upper : Tendsto upper atTop (𝓝 eulerMascheroniConstant) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := (tendsto_harmonic_sub_log.sub (h.const_mul (1 / 2))).add
    ((h.pow 2).const_mul (1 / 12))
  simp only [mul_zero, sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h2
  refine h2.congr fun n ↦ ?_
  simp only [upper]
  ring

theorem tendsto_lower : Tendsto lower atTop (𝓝 eulerMascheroniConstant) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := tendsto_upper.sub ((h.pow 4).const_mul (1 / 120))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at h2
  refine h2.congr fun n ↦ ?_
  simp only [lower]
  ring

/-- `γ ≤ Hₙ − log n − 1/(2n) + 1/(12n²)` for `n ≥ 4`. -/
theorem eulerMascheroniConstant_le_upper {n : ℕ} (hn : 4 ≤ n) :
    eulerMascheroniConstant ≤ upper n := by
  have ha : Antitone fun k ↦ upper (k + 4) := antitone_nat_of_succ_le fun k ↦ upper_succ_le k
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ha.le_of_tendsto (tendsto_upper.comp (tendsto_add_atTop_nat 4)) k

/-- `Hₙ − log n − 1/(2n) + 1/(12n²) − 1/(120n⁴) ≤ γ` for `n ≥ 4`. -/
theorem lower_le_eulerMascheroniConstant {n : ℕ} (hn : 4 ≤ n) :
    lower n ≤ eulerMascheroniConstant := by
  have hm : Monotone fun k ↦ lower (k + 4) := monotone_nat_of_le_succ fun k ↦ lower_le_succ k
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hm.ge_of_tendsto (tendsto_lower.comp (tendsto_add_atTop_nat 4)) k

theorem harmonic_64 :
    harmonic 64 = 623171679694215690971693339 / 131362987122535807501262400 := by
  decide +kernel

theorem log_64 : log ((64 : ℕ) : ℝ) = 6 * log 2 := by
  rw [show ((64 : ℕ) : ℝ) = 2 ^ 6 by norm_num, log_pow]
  norm_num

/-- **Euler's constant to nine decimal places**: `0.5772156643 < γ < 0.5772156661`. -/
theorem eulerMascheroniConstant_bounds :
    0.5772156643 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.5772156661 := by
  have h2 := abs_le.mp log_two_near_10
  have hu := eulerMascheroniConstant_le_upper (n := 64) (by norm_num)
  have hl := lower_le_eulerMascheroniConstant (n := 64) (by norm_num)
  simp only [lower, upper, harmonic_64, log_64] at hu hl
  push_cast at hu hl
  constructor <;> nlinarith [h2.left, h2.right]

/-- `1.7810724 < e^γ < 1.7810725`. -/
theorem exp_eulerMascheroniConstant_bounds :
    1.7810724 < exp eulerMascheroniConstant ∧ exp eulerMascheroniConstant < 1.7810725 := by
  obtain ⟨h1, h2⟩ := eulerMascheroniConstant_bounds
  have hlo : 1.7810724 < exp 0.5772156643 := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 14)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hhi : exp 0.5772156661 < 1.7810725 := by
    refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 14) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact ⟨hlo.trans (exp_lt_exp.mpr h1), (exp_lt_exp.mpr h2).trans hhi⟩

end LeanPool.EulerMascheroniBounds
