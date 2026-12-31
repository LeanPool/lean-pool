/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Free passage time concentration at absolute tolerance `δ² r`. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem pow_mean_scale {r d : ℝ} (hr : 1 ≤ r) (hd₀ : 0 ≤ d) (hd : d ≤ 8 * r) :
    Real.sqrt d * Real.log (2 + d) ≤ 120 * r ^ (3 / 4 : ℝ) := by
  have hr₀ : 0 < r := by linarith
  have hsqrt : Real.sqrt d ≤ 3 * r ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ Real.sqrt (9 * r) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow r,
          show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hlog : Real.log (2 + d) ≤ 40 * r ^ (1 / 4 : ℝ) := by
    have hh := Real.log_le_rpow_div (x := 2 + d) (ε := 1 / 4) (by linarith) (by norm_num)
    have hpow : (2 + d) ^ (1 / 4 : ℝ) ≤ 10 * r ^ (1 / 4 : ℝ) := by
      calc
        _ ≤ (10 * r) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 10 ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hr₀.le
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr₀.le _)
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (x := (10 : ℝ)) (by norm_num) (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    linarith only [hh, hpow]
  calc
    _ ≤ (3 * r ^ (1 / 2 : ℝ)) * (40 * r ^ (1 / 4 : ℝ)) :=
      mul_le_mul hsqrt hlog (Real.log_nonneg (by linarith)) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hr₀]
      norm_num

theorem pow_rpow_four_lower {r δ : ℝ} (hr : 1 ≤ r) (hδ : r ^ (-1 / 10 : ℝ) ≤ δ) :
    r ^ (3 / 5 : ℝ) ≤ δ ^ 4 * r := by
  have hr₀ : 0 < r := by linarith
  calc
    _ = (r ^ (-1 / 10 : ℝ)) ^ 4 * r := by
      rw [← Real.rpow_mul_natCast hr₀.le]
      rw [← Real.rpow_add_one hr₀.ne']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg hr₀.le _) hδ _) hr₀.le

theorem pow_rpow_two_lower {r δ : ℝ} (hr : 1 ≤ r) (hδ : r ^ (-1 / 10 : ℝ) ≤ δ) :
    r ^ (4 / 5 : ℝ) ≤ δ ^ 2 * r := by
  have hr₀ : 0 < r := by linarith
  calc
    _ = (r ^ (-1 / 10 : ℝ)) ^ 2 * r := by
      rw [← Real.rpow_mul_natCast hr₀.le]
      rw [← Real.rpow_add_one hr₀.ne']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg hr₀.le _) hδ _) hr₀.le

theorem pow_measure_free_pair_bad (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ (μ : PtNorm 1), IsTimeConstant P μ →
      ∀ (r δ : ℝ), R₀ ≤ r → r ^ (-1 / 10 : ℝ) ≤ δ → δ ≤ 1 →
      ∀ u v : Vertex 1, ‖point v - point u‖ ≤ 8 * r →
        P {ω | δ ^ 2 * r < |(passageTime ω u v : ℝ) - μ.val (point v - point u)|} ≤
          ENNReal.ofReal (Real.exp (-(c * δ ^ 4 * r))) := by
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨B, hB, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let c : ℝ := (12 * (A + 1))⁻¹ ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hrootc : Real.sqrt c = (12 * (A + 1))⁻¹ := Real.sqrt_sq (by positivity)
  have hcroot : Real.sqrt c ≤ 1 := by
    rw [hrootc, inv_le_one₀ (by positivity)]
    linarith
  have hcA : A * Real.sqrt c ≤ 1 / 12 := by
    rw [hrootc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).eventually_ge_atTop (240 * B))
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num)).eventually_ge_atTop c⁻¹)
  refine ⟨c, max 1 (max T U), hc, le_max_left _ _, ?_⟩
  intro P _ hP μ hμ r δ hr hδ hδ₁ u v hd
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hr₀ : 0 < r := by linarith
  have hδ₀ : 0 < δ := (Real.rpow_pos_of_pos hr₀ _).trans_le hδ
  by_cases huv : u = v
  · subst v
    simp [passageTime_self, not_lt.mpr (show 0 ≤ δ ^ 2 * r by positivity)]
  let d := ‖point v - point u‖
  let q := c * δ ^ 4 * r
  have hq : 1 ≤ q := by
    have hh := mul_le_mul_of_nonneg_left ((hU r ((le_max_right T U).trans
      ((le_max_right 1 _).trans hr))).trans (pow_rpow_four_lower hr₁ hδ)) hc.le
    rw [mul_inv_cancel₀ hc.ne'] at hh
    simpa only [q, mul_assoc] using hh
  have hshift : |(∫ ω, (passageTime ω u v : ℝ) ∂P) - μ.val (point v - point u)| ≤
      δ ^ 2 * r / 2 := by
    obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ u v huv
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have hlog := pow_mean_scale hr₁ (norm_nonneg _) hd
    have hh := mul_le_mul_of_nonneg_right (hT r ((le_max_left T U).trans
      ((le_max_right 1 _).trans hr))) (Real.rpow_nonneg hr₀.le (3 / 4 : ℝ))
    rw [← Real.rpow_add hr₀, show (1 / 20 : ℝ) + 3 / 4 = 4 / 5 by norm_num] at hh
    have hz := hh.trans (pow_rpow_two_lower hr₁ hδ)
    rw [mul_assoc] at hhi
    nlinarith only [hhi, hz, mul_le_mul_of_nonneg_left hlog hB.le]
  have hqle : q ≤ Real.sqrt c * (δ ^ 2 * r) := by
    have hδ₂ : δ ^ 2 ≤ 1 := by nlinarith [mul_nonneg hδ₀.le (sub_nonneg.mpr hδ₁)]
    have hh : Real.sqrt c * δ ^ 2 ≤ 1 := by
      exact (mul_le_mul hcroot hδ₂ (sq_nonneg δ) zero_le_one).trans_eq (one_mul _)
    dsimp [q]
    calc
      c * δ ^ 4 * r = (Real.sqrt c * δ ^ 2) * (Real.sqrt c * (δ ^ 2 * r)) := by
        linear_combination -(δ ^ 4 * r) * Real.sq_sqrt hc.le
      _ ≤ _ := by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hh
          (show 0 ≤ Real.sqrt c * (δ ^ 2 * r) by positivity))
  have hsqrt : Real.sqrt (d * q) ≤ 3 * Real.sqrt c * (δ ^ 2 * r) := by
    calc
      _ ≤ Real.sqrt ((9 * r) * q) := Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith : 0 ≤ q))
      _ = _ := by
        rw [show (9 * r) * q = (3 * Real.sqrt c * (δ ^ 2 * r)) ^ 2 by
          dsimp [q]
          rw [mul_pow, mul_pow, Real.sq_sqrt hc.le]
          ring, Real.sqrt_sq (by positivity)]
  have hscale : A * (Real.sqrt (d * q) + q) ≤ δ ^ 2 * r / 2 := by
    have hh := mul_le_mul_of_nonneg_right hcA (show 0 ≤ δ ^ 2 * r by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hsqrt hqle) hA.le, hh,
      show 0 ≤ δ ^ 2 * r by positivity]
  refine (measure_mono ?_).trans (hconc P hP u v huv q hq)
  intro ω hω
  change δ ^ 2 * r < |(passageTime ω u v : ℝ) - μ.val (point v - point u)| at hω
  change A * (Real.sqrt (d * q) + q) <
    |(passageTime ω u v : ℝ) - ∫ ξ, (passageTime ξ u v : ℝ) ∂P|
  linarith only [hω, hshift, hscale,
    abs_sub_le (passageTime ω u v : ℝ) (∫ ξ, (passageTime ξ u v : ℝ) ∂P)
      (μ.val (point v - point u))]

end FPPLattice
