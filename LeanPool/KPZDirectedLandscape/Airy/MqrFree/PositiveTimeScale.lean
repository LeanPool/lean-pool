/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.AiryKernel
public import LeanPool.KPZDirectedLandscape.Airy.Vertical.Ai
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Positive-time scaling of the free Airy kernel

At zero spatial argument, positive rescaling preserves the upward ray
orientation and its tangent on each half-line. The contour Jacobian gives
the prefactor in MQR (3.10) and KP3 proof route 7.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem freeRay_scale {a : ℝ} (ha : 0 < a) (u : ℝ) :
    airyRay (a * u) = (a : ℂ) * airyRay u := by
  simp only [airyRay, abs_mul, abs_of_pos ha]
  push_cast
  ring

private theorem freeRay_tangent_scale {a : ℝ} (ha : 0 < a) (u : ℝ) :
    airyRayTangent (a * u) = airyRayTangent u := by
  have hsign : a * u < 0 ↔ u < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ ha : a * u < a * 0 ↔ u < 0)
  simp only [airyRayTangent, hsign]

private theorem freeRay_scale_cube {r : ℝ} (hr : 0 < r) :
    r * (r ^ (-(1 / 3) : ℝ)) ^ (3 : ℕ) = 1 := by
  let p : ℝ := -(1 / 3)
  change r * (r ^ p) ^ (3 : ℕ) = 1
  have hp : p + p + p = -1 := by dsimp [p]; norm_num
  have hc : (r ^ p) ^ (3 : ℕ) = r ^ (p + p + p) := by
    rw [Real.rpow_add hr, Real.rpow_add hr]
    ring
  rw [hc, hp, Real.rpow_neg hr.le, Real.rpow_one, mul_inv_cancel₀ hr.ne']

private theorem freeRay_integrand_scale (r : Ioi (0 : ℝ)) {a : ℝ} (ha : 0 < a)
    (hc : r.val * a ^ (3 : ℕ) = 1) (z v u : ℝ) :
    airyIntegrand r 0 z v (a * u) =
      Complex.exp (airyRay u ^ 3 / 3 - ((a * (v - z) : ℝ) : ℂ) * airyRay u) *
        airyRayTangent u / (2 * (Real.pi : ℂ) * Complex.I) := by
  have hc' : (r.val : ℂ) * (a : ℂ) ^ (3 : ℕ) = 1 := by exact_mod_cast hc
  have hcube : (r.val : ℂ) * ((a : ℂ) * airyRay u) ^ 3 = airyRay u ^ 3 := by
    rw [mul_pow, ← mul_assoc, hc', one_mul]
  rw [airyIntegrand, freeRay_scale ha, freeRay_tangent_scale ha, hcube]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  congr 3
  push_cast
  ring

/-- Positive-time scaling at spatial argument zero, given the normalized ray representation of
the Airy function. -/
theorem freeAiry_zeroSpace_eq_of_inputs
    (h_airyAi_ray_integral : ∀ x : ℝ,
      (∫ u : ℝ, Complex.exp (airyRay u ^ 3 / 3 - (x : ℂ) * airyRay u) * airyRayTangent u /
        (2 * (Real.pi : ℂ) * Complex.I)) = (airyAi x : ℂ))
    (r : Ioi (0 : ℝ)) (z v : ℝ) :
    airyKernel r 0 z v = r.val ^ (-(1 / 3) : ℝ) *
      airyAi (r.val ^ (-(1 / 3) : ℝ) * (v - z)) := by
  let a := r.val ^ (-(1 / 3) : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos r.property _
  have hc : r.val * a ^ (3 : ℕ) = 1 := freeRay_scale_cube r.property
  have hscaled : (∫ u : ℝ, airyIntegrand r 0 z v (a * u)) =
      (airyAi (a * (v - z)) : ℂ) := by
    simp_rw [freeRay_integrand_scale r ha hc]
    exact h_airyAi_ray_integral _
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha)] at hscaled
  have hIntegral : (∫ u : ℝ, airyIntegrand r 0 z v u) = a • (airyAi (a * (v - z)) : ℂ) := by
    rw [← hscaled, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  change (∫ u : ℝ, airyIntegrand r 0 z v u).re = a * airyAi (a * (v - z))
  rw [hIntegral, Complex.smul_re, Complex.ofReal_re, smul_eq_mul]

end KPZDirectedLandscape.Airy
