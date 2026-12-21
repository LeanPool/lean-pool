/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShapeRate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Lower bounds for the Brownian shape exponent

Brownian proof route, step 2, bounds the rate-function integral by the integrals
of `v` and of `sqrt (4 * sqrt (n*T)) * sqrt v`. These give the Gaussian and the
exact `3/2` bounds for the exponent used in `cor:BDPfinitenbound`.
-/

@[expose] public section

namespace PathLaws.LastPassage

open MeasureTheory Set

private theorem shape_integral_quadratic (c : ℝ) (hc : 0 ≤ c) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun v : ℝ => Real.sqrt (v * (v + c))) volume 0 x ∧
      x ^ 2 / 2 ≤ ∫ v in 0..x, Real.sqrt (v * (v + c)) := by
  have hi : IntervalIntegrable (fun v : ℝ => Real.sqrt (v * (v + c))) volume 0 x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx
    fun_prop
  refine ⟨hi, ?_⟩
  -- Pointwise, the shape integrand is at least v.
  have hm := intervalIntegral.integral_mono_on hx (continuous_id.intervalIntegrable 0 x) hi
    (fun v hv => Real.le_sqrt_of_sq_le (by
      change v ^ 2 ≤ v * (v + c)
      nlinarith only [mul_nonneg hv.1 hc]))
  change (∫ v : ℝ in 0..x, v) ≤ _ at hm
  simpa only [integral_id, zero_pow (by decide : 2 ≠ 0), sub_zero] using hm

private theorem shape_integral_three_halves (c : ℝ) (hc : 0 ≤ c) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun v : ℝ => Real.sqrt (v * (v + c))) volume 0 x ∧
      Real.sqrt c * (x ^ ((3 : ℝ) / 2) / ((3 : ℝ) / 2)) ≤
        ∫ v in 0..x, Real.sqrt (v * (v + c)) := by
  have hi : IntervalIntegrable (fun v : ℝ => Real.sqrt (v * (v + c))) volume 0 x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx
    fun_prop
  refine ⟨hi, ?_⟩
  -- The second pointwise bound is sqrt(c) * sqrt(v).
  have hm := intervalIntegral.integral_mono_on hx
    ((Real.continuous_sqrt.intervalIntegrable 0 x).const_mul (Real.sqrt c)) hi
    (fun v _ => show Real.sqrt c * Real.sqrt v ≤ Real.sqrt (v * (v + c)) from
      calc
        _ = Real.sqrt (c * v) := (Real.sqrt_mul hc v).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v]))
  -- Integrate the half power, with its value at zero included.
  have he : (∫ v : ℝ in 0..x, Real.sqrt v) = x ^ ((3 : ℝ) / 2) / ((3 : ℝ) / 2) := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  rw [intervalIntegral.integral_const_mul, he] at hm
  exact hm

variable {n T : ℝ} (hn : 0 < n) (hT : 0 < T)

/-- The Gaussian lower bound for the exact optimized exponent in Brownian proof
route, step 2, for the estimate `cor:BDPfinitenbound`. -/
theorem brownian_optimized_exponent_ge_quadratic {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 * T) ≤
      Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T * (2 * Real.sqrt (n * T) + x) -
        brownianShapeCumulant n T hn hT
          (Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T) := by
  -- Replace the optimized expression by its integral representation.
  rw [(brownian_optimizer_identity hn hT hx).2]
  have hm := (shape_integral_quadratic (4 * Real.sqrt (n * T)) (by positivity) hx).2
  calc
    _ = (1 / T) * (x ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- The exact `4/3` lower bound for the optimized exponent in Brownian proof
route, step 2, with real powers of nonnegative arguments (`cor:BDPfinitenbound`). -/
theorem brownian_optimized_exponent_ge_three_halves {x : ℝ} (hx : 0 ≤ x) :
    (4 / 3 : ℝ) * n ^ ((1 : ℝ) / 4) * T ^ (-(3 : ℝ) / 4) * x ^ ((3 : ℝ) / 2) ≤
      Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T * (2 * Real.sqrt (n * T) + x) -
        brownianShapeCumulant n T hn hT
          (Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T) := by
  rw [(brownian_optimizer_identity hn hT hx).2]
  have hm := (shape_integral_three_halves (4 * Real.sqrt (n * T)) (by positivity) hx).2
  -- Normalize the quarter powers without changing their parameter dependence.
  have hs : Real.sqrt (4 * Real.sqrt (n * T)) = 2 * (n * T) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hn hT).le]
    norm_num
  have ht : T ^ ((1 : ℝ) / 4) / T = T ^ (-(3 : ℝ) / 4) := by
    rw [← Real.rpow_sub_one hT.ne']
    norm_num
  have he : (1 / T) * (Real.sqrt (4 * Real.sqrt (n * T)) *
      (x ^ ((3 : ℝ) / 2) / ((3 : ℝ) / 2))) =
        (4 / 3 : ℝ) * n ^ ((1 : ℝ) / 4) * T ^ (-(3 : ℝ) / 4) * x ^ ((3 : ℝ) / 2) := by
    rw [hs, Real.mul_rpow hn.le hT.le]
    calc
      _ = (4 / 3 : ℝ) * n ^ ((1 : ℝ) / 4) *
          (T ^ ((1 : ℝ) / 4) / T) * x ^ ((3 : ℝ) / 2) := by ring
      _ = _ := by rw [ht]
  rw [← he]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end PathLaws.LastPassage
