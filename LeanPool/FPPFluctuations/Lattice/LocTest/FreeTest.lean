/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationTails
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationScale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Classical free passage time bounds at a tolerance slightly above the square-root scale. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem locTest_norm_displacement_le {p x y : Vertex 1} {r : ℝ}
    (hx : ‖point x - point p‖ ≤ r) (hy : ‖point y - point p‖ ≤ r) :
    ‖point y - point x‖ ≤ 2 * r := by
  calc
    ‖point y - point x‖ ≤ ‖point y - point p‖ + ‖point x - point p‖ := by
      simpa only [norm_sub_rev (point p) (point x)] using
        norm_sub_le_norm_sub_add_norm_sub (point y) (point p) (point x)
    _ ≤ 2 * r := by linarith

theorem locTest_timeConstant_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) :
    ∃ B : ℝ, 0 < B ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ x y : Vertex 1,
        μ.val (point y - point x) ≤ B * ‖point y - point x‖ := by
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  obtain ⟨b, hb, hi⟩ := hW.1
  let B := 2 * weightMean F + 1
  refine ⟨B, by dsimp [B]; linarith [weightMean_nonneg F], ?_⟩
  intro P _ hP μ hμ x y
  by_cases hxy : x = y
  · subst y
    simp
  have he := IsIIDWeights.integral_passageTime_le hP (integrable_coe_of_exp hb hi) x y
  have hl : (l1Dist x y : ℝ) ≤ 2 * ‖point y - point x‖ := by
    have h := l1Dist_zero_le_norm_point (y - x)
    simpa [l1Dist, point_sub, one_add_one_eq_two] using h
  refine (hmean P hP μ hμ x y hxy).1.trans (he.trans ?_)
  dsimp [B]
  change (l1Dist x y : ℝ) * weightMean F ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right hl (weightMean_nonneg F),
    norm_nonneg (point y - point x)]

/-- A fixed pair at distance at most `4R` passes the free test with stretched exponential
failure probability. The cutoff is independent of the law's realization and of the pair. -/
theorem locTest_measure_free_pair_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) {aS q : ℝ} (hq : 0 < q)
    (hqa : (1 + q) / 2 < aS) (hq' : q ≤ 1) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ (R : ℝ), R₀ ≤ R →
      ∀ x y : Vertex 1, ‖point y - point x‖ ≤ 4 * R →
        P {ω | R ^ aS < |(passageTime ω x y : ℝ) - μ.val (point y - point x)|} ≤
          ENNReal.ofReal (Real.exp (-(R ^ q))) := by
  obtain ⟨K, hK, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨B, hB, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let t := (1 + q) / 2
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hqa)).eventually_ge_atTop (3 * K + 24 * B / q))
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro P _ hP μ hμ R hR x y hd
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := by linarith
  by_cases hxy : x = y
  · subst y
    have hempty : {ω : Config 1 | R ^ aS <
        |(passageTime ω x x : ℝ) - μ.val (point x - point x)|} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, passageTime_self, NNReal.coe_zero, sub_self, map_zero, abs_zero,
        mem_empty_iff_false, iff_false, not_lt]
      exact Real.rpow_nonneg hR₀.le _
    rw [hempty, measure_empty]
    exact bot_le
  let d := ‖point y - point x‖
  have hpow : (3 * K + 24 * B / q) * R ^ t ≤ R ^ aS := by
    have hh := hT R ((le_max_right _ _).trans hR)
    calc
      _ ≤ R ^ (aS - t) * R ^ t := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hR₀.le _)
      _ = _ := by rw [← Real.rpow_add hR₀]; congr 1; ring
  have hq₁ : 1 ≤ R ^ q := Real.one_le_rpow hR₁ hq.le
  have hsqrt4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by
  norm_num)]
  have hroot : Real.sqrt (d * R ^ q) ≤ 2 * R ^ t := by
    calc
      _ ≤ Real.sqrt (4 * R * R ^ q) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hR₀.le _))
      _ = _ := by
        have hprod : R * R ^ q = R ^ (1 + q) := by
          rw [Real.rpow_add hR₀, Real.rpow_one]
        rw [mul_assoc, hprod, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (R ^ (1 + q)),
          ← Real.rpow_mul hR₀.le, hsqrt4]
        congr 2
        dsimp [t]
        ring
  have hqle : R ^ q ≤ R ^ t :=
    Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp [t]; linarith)
  have hroot' : Real.sqrt d ≤ 2 * R ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ Real.sqrt (4 * R) := Real.sqrt_le_sqrt hd
      _ = _ := by rw [Real.sqrt_mul (by norm_num), hsqrt4, Real.sqrt_eq_rpow R]
  have hlog : Real.log (2 + d) ≤ (12 / q) * R ^ (q / 2) := by
    have h := Real.log_le_rpow_div (x := 2 + d) (ε := q / 2) (by positivity) (by positivity)
    have hle : (2 + d) ^ (q / 2) ≤ 6 * R ^ (q / 2) := by
      calc
        _ ≤ (6 * R) ^ (q / 2) := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ = 6 ^ (q / 2) * R ^ (q / 2) := Real.mul_rpow (by norm_num) hR₀.le
        _ ≤ _ := by
          gcongr
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (x := 6) (y := q / 2) (z := 1) (by norm_num) (by
            linarith only [hq'])
    calc
      _ ≤ (2 + d) ^ (q / 2) / (q / 2) := h
      _ ≤ (6 * R ^ (q / 2)) / (q / 2) := div_le_div_of_nonneg_right hle (by positivity)
      _ = _ := by ring
  obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ x y hxy
  have hshift : |(∫ ω, (passageTime ω x y : ℝ) ∂P) - μ.val (point y - point x)| ≤
      (24 * B / q) * R ^ t := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have hh := mul_le_mul hroot' hlog
      (Real.log_nonneg (by dsimp [d]; linarith [norm_nonneg (point y - point x)]))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hR₀.le _))
    have ht : (2 * R ^ (1 / 2 : ℝ)) * ((12 / q) * R ^ (q / 2)) =
        (24 / q) * R ^ t := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hR₀]
      rw [show (1 / 2 : ℝ) + q / 2 = t by dsimp [t]; ring]
      ring
    rw [ht] at hh
    have hBhh := mul_le_mul_of_nonneg_left hh hB.le
    change _ ≤ μ.val (point y - point x) + B * Real.sqrt d * Real.log (2 + d) at hhi
    rw [mul_assoc] at hhi
    rw [show (24 * B / q) * R ^ t = B * ((24 / q) * R ^ t) by ring]
    linarith only [hhi, hBhh]
  refine (measure_mono ?_).trans (hconc P hP x y hxy (R ^ q) hq₁)
  intro ω hω
  change R ^ aS < |(passageTime ω x y : ℝ) - μ.val (point y - point x)| at hω
  change K * (Real.sqrt (d * R ^ q) + R ^ q) <
    |(passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P|
  have htri := abs_sub_le (passageTime ω x y : ℝ)
    (∫ ω', (passageTime ω' x y : ℝ) ∂P) (μ.val (point y - point x))
  have hthreshold := mul_le_mul_of_nonneg_left (add_le_add hroot hqle) hK.le
  nlinarith only [htri, hthreshold, hshift, hpow, hω]

end FPPLattice
