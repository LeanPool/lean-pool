/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The De Giorgi recurrence

The file proves the De Giorgi recurrence lemma: a nonnegative sequence with
`Y (j+1) ≤ a b^j Y(j)^(1+δ)`, `a, δ > 0`, `b > 1`, and `Y 0 ≤ a^(-1/δ) b^(-1/δ²)` tends to `0`.
With `d = b^(-1/δ) < 1`, induction gives `Y j ≤ d^j Y 0`, since `a Y(0)^δ ≤ d` and
`b^j (d^j)^δ = 1`; then `Y j → 0` by squeezing against the geometric sequence `d^j Y 0`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

/-- For `0 ≤ x`, `(x ^ j) ^ δ = (x ^ δ) ^ j` (natural power `j`, real power `δ`). -/
theorem U1_rpow_pow_comm {x : ℝ} (hx : 0 ≤ x) (j : ℕ) (δ : ℝ) :
    (x ^ j) ^ δ = (x ^ δ) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
    mul_comm]

/-- Under the hypotheses of the De Giorgi recurrence, `Y j ≤ (b ^ (-1 / δ)) ^ j * Y 0`. -/
theorem U1_le_geometric {Y : ℕ → ℝ} {a b δ : ℝ}
    (ha : 0 < a) (hb : 1 < b) (hδ : 0 < δ) (hY : ∀ j, 0 ≤ Y j)
    (hstep : ∀ j, Y (j + 1) ≤ a * b ^ j * Y j ^ (1 + δ))
    (hsmall : Y 0 ≤ a ^ (-1 / δ) * b ^ (-1 / δ ^ 2)) (j : ℕ) :
    Y j ≤ (b ^ (-1 / δ)) ^ j * Y 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set d : ℝ := b ^ (-1 / δ) with hd_def
  have hd0 : 0 ≤ d := Real.rpow_nonneg hb0.le _
  have hdδ : d ^ δ = b⁻¹ := by
    rw [hd_def, ← Real.rpow_mul hb0.le, div_mul_cancel₀ _ hδ.ne', Real.rpow_neg_one]
  -- The smallness condition gives `a * Y 0 ^ δ ≤ d`.
  have hK : a * Y 0 ^ δ ≤ d := by
    have h1 : Y 0 ^ δ ≤ (a ^ (-1 / δ) * b ^ (-1 / δ ^ 2)) ^ δ :=
      Real.rpow_le_rpow (hY 0) hsmall hδ.le
    have h2 : (a ^ (-1 / δ) * b ^ (-1 / δ ^ 2)) ^ δ = a⁻¹ * d := by
      rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb0.le _),
        ← Real.rpow_mul ha.le, ← Real.rpow_mul hb0.le, div_mul_cancel₀ _ hδ.ne',
        Real.rpow_neg_one, hd_def]
      congr 2
      field_simp
    rw [h2] at h1
    calc a * Y 0 ^ δ ≤ a * (a⁻¹ * d) := mul_le_mul_of_nonneg_left h1 ha.le
      _ = d := by field_simp
  induction j with
  | zero => simp
  | succ j ih =>
    have hdj0 : 0 ≤ d ^ j := pow_nonneg hd0 j
    have hY0 := hY 0
    have hpow : Y j ^ (1 + δ) ≤ (d ^ j * Y 0) ^ (1 + δ) :=
      Real.rpow_le_rpow (hY j) ih (by linarith)
    have hsplit : (d ^ j * Y 0) ^ (1 + δ) = d ^ j * Y 0 * ((b⁻¹) ^ j * Y 0 ^ δ) := by
      rw [Real.rpow_add_of_nonneg (mul_nonneg hdj0 hY0) zero_le_one hδ.le, Real.rpow_one,
        Real.mul_rpow hdj0 hY0, U1_rpow_pow_comm hd0, hdδ]
    have hbj : b ^ j * (b⁻¹) ^ j = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hb0.ne', one_pow]
    calc Y (j + 1) ≤ a * b ^ j * Y j ^ (1 + δ) := hstep j
      _ ≤ a * b ^ j * (d ^ j * Y 0) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg ha.le (pow_nonneg hb0.le j))
      _ = (b ^ j * (b⁻¹) ^ j) * (a * Y 0 ^ δ) * (d ^ j * Y 0) := by rw [hsplit]; ring
      _ ≤ 1 * d * (d ^ j * Y 0) := by
          rw [hbj]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK zero_le_one)
            (mul_nonneg hdj0 hY0)
      _ = d ^ (j + 1) * Y 0 := by ring

/-- The De Giorgi recurrence: if `Y ≥ 0`, `Y (j+1) ≤ a b^j Y(j)^(1+δ)` with `a, δ > 0`, `b > 1`
and `Y 0 ≤ a^(-1/δ) b^(-1/δ²)`, then `Y j → 0`. -/
theorem tendsto_zero_of_level_recurrence {Y : ℕ → ℝ} {a b δ : ℝ}
    (ha : 0 < a) (hb : 1 < b) (hδ : 0 < δ) (hY : ∀ j, 0 ≤ Y j)
    (hstep : ∀ j, Y (j + 1) ≤ a * b ^ j * Y j ^ (1 + δ))
    (hsmall : Y 0 ≤ a ^ (-1 / δ) * b ^ (-1 / δ ^ 2)) :
    Tendsto Y atTop (𝓝 0) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hd0 : 0 ≤ b ^ (-1 / δ) := Real.rpow_nonneg hb0.le _
  have hd1 : b ^ (-1 / δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hb (div_neg_of_neg_of_pos neg_one_lt_zero hδ)
  have hgeom : Tendsto (fun j : ℕ => (b ^ (-1 / δ)) ^ j * Y 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const (Y 0)
  exact squeeze_zero hY (U1_le_geometric ha hb hδ hY hstep hsmall) hgeom

end PLaplace.Positive

end
