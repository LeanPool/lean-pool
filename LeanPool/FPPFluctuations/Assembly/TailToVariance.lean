/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Induction.Tools

/-!
# Variance from a stretched-exponential moment

A stretched-exponential moment of order `3 / 2` at scale `C * s ^ (1 / 3)` bounds the
second moment about `μ * s`, and hence the variance, at scale `s ^ (2 / 3)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace FPPFluctuations.Assembly

private theorem sq_le_two_mul_exp_rpow_three_halves {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 ≤ 2 * Real.exp (y ^ ((3 : ℝ) / 2)) := by
  have ht : 0 ≤ y ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hy _
  by_cases h : 1 ≤ y
  · have hy' : y ≤ y ^ ((3 : ℝ) / 2) := by
      calc
        y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ ≤ y ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    calc
      y ^ 2 ≤ (y ^ ((3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hy hy' 2
      _ ≤ 2 * Real.exp (y ^ ((3 : ℝ) / 2)) := by
        linarith only [Real.quadratic_le_exp_of_nonneg ht, ht]
  · have he : 1 ≤ Real.exp (y ^ ((3 : ℝ) / 2)) := Real.one_le_exp ht
    calc
      y ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hy (le_of_not_ge h) 2
      _ ≤ 2 * Real.exp (y ^ ((3 : ℝ) / 2)) := by linarith only [he]

/-- A uniform stretched-exponential moment at scale `s ^ (1 / 3)` gives a variance bound
of order `s ^ (2 / 3)`. -/
theorem evariance_le_rpow_of_lintegral_exp_rpow_le {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {μ C : ℝ} (hC : 0 < C)
    (h : ∀ s : ℝ, 1 ≤ s → AEMeasurable (X s) P ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp
          ((|X s ω - μ * s| / (C * s ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2))) ∂P ≤ 2) :
    ∃ C' : ℝ, ∀ s : ℝ, 1 ≤ s → AEMeasurable (X s) P ∧
      ProbabilityTheory.evariance (X s) P ≤ ENNReal.ofReal (C' * s ^ ((2 : ℝ) / 3)) := by
  refine ⟨4 * C ^ 2, fun s hs => ?_⟩
  obtain ⟨hX, hexp⟩ := h s hs
  refine ⟨hX, ?_⟩
  let a := C * s ^ ((1 : ℝ) / 3)
  let Y : Ω → ℝ := fun ω => X s ω - μ * s
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have ha : 0 < a := mul_pos hC (Real.rpow_pos_of_pos hs_pos _)
  have hY : AEMeasurable Y P := hX.sub_const (μ * s)
  change ∫⁻ ω, ENNReal.ofReal (Real.exp ((|Y ω| / a) ^ ((3 : ℝ) / 2))) ∂P ≤ 2 at hexp
  have hsecond : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal (4 * a ^ 2) := by
    calc
      ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (2 * a ^ 2) *
              ENNReal.ofReal (Real.exp ((|Y ω| / a) ^ ((3 : ℝ) / 2))) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          Y ω ^ 2 = a ^ 2 * (|Y ω| / a) ^ 2 := by
            rw [div_pow, sq_abs, mul_div_cancel₀ _ (pow_ne_zero _ ha.ne')]
          _ ≤ a ^ 2 * (2 * Real.exp ((|Y ω| / a) ^ ((3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left
              (sq_le_two_mul_exp_rpow_three_halves (div_nonneg (abs_nonneg _) ha.le))
              (sq_nonneg a)
          _ = 2 * a ^ 2 * Real.exp ((|Y ω| / a) ^ ((3 : ℝ) / 2)) := by ring
      _ = ENNReal.ofReal (2 * a ^ 2) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((|Y ω| / a) ^ ((3 : ℝ) / 2))) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * a ^ 2) * 2 := mul_le_mul_right hexp _
      _ = ENNReal.ofReal (4 * a ^ 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hYsq : Integrable (fun ω => Y ω ^ 2) P := by
    refine ⟨(hY.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => sq_nonneg (Y ω))]
    exact hsecond.trans_lt ENNReal.ofReal_lt_top
  have hYL : MemLp Y 2 P := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 hYsq
  have hXL : MemLp (X s) 2 P := by
    have hsum : Y + (fun _ => μ * s) = X s := funext fun ω => sub_add_cancel (X s ω) (μ * s)
    rw [← hsum]
    exact hYL.add (memLp_const (μ * s))
  have hscale : (s ^ ((1 : ℝ) / 3)) ^ 2 = s ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
    norm_num
  calc
    ProbabilityTheory.evariance (X s) P ≤ ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P :=
      IsotropicVariance.Paper.Proofs.Induction.evariance_le_lintegral_sq_sub hXL (μ * s)
    _ ≤ ENNReal.ofReal (4 * a ^ 2) := hsecond
    _ = ENNReal.ofReal (4 * C ^ 2 * s ^ ((2 : ℝ) / 3)) := by
      dsimp only [a]
      rw [mul_pow, hscale, mul_assoc]

end FPPFluctuations.Assembly
