/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! The pointwise Gaussian density calculation for Brownian bridges. -/

@[expose] public section
namespace GaussianAnalysis
open ProbabilityTheory

/-- Completing the square factors two successive Gaussian densities into the endpoint density
and the conditional bridge density (the scalar calculation used in `lem:BBest`). -/
theorem gaussianPDFReal_bridge_product (d e u v : ℝ) (hd : 0 < d) (he : 0 < e) :
    gaussianPDFReal 0 d.toNNReal v * gaussianPDFReal 0 e.toNNReal (u-v) =
      gaussianPDFReal 0 (d+e).toNNReal u *
        gaussianPDFReal (d/(d+e)*u) (d*e/(d+e)).toNNReal v := by
  have hde : 0 < d + e := add_pos hd he
  have hvar : 0 < d * e / (d + e) := div_pos (mul_pos hd he) hde
  -- The two normalizing factors have the same product.
  have hsq : Real.sqrt (2 * Real.pi * d) * Real.sqrt (2 * Real.pi * e) =
      Real.sqrt (2 * Real.pi * (d + e)) *
        Real.sqrt (2 * Real.pi * (d * e / (d + e))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  -- Complete the square in the middle coordinate.
  have hexp : -v ^ 2 / (2 * d) + -(u - v) ^ 2 / (2 * e) =
      -u ^ 2 / (2 * (d + e)) +
        -(v - d / (d + e) * u) ^ 2 / (2 * (d * e / (d + e))) := by
    field_simp
    ring
  -- Combine the exponentials and the normalizing factors.
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hd.le, Real.coe_toNNReal _ he.le,
    Real.coe_toNNReal _ hde.le, Real.coe_toNNReal _ hvar.le, sub_zero]
  calc
    _ = (Real.sqrt (2 * Real.pi * d) * Real.sqrt (2 * Real.pi * e))⁻¹ *
        Real.exp (-v ^ 2 / (2 * d) + -(u - v) ^ 2 / (2 * e)) := by
      rw [Real.exp_add, mul_inv]
      ring
    _ = _ := by
      rw [hsq, hexp, Real.exp_add, mul_inv]
      ring

end GaussianAnalysis
