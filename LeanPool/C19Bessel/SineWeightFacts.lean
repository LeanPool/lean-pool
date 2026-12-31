/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.AngleScaling

/-! # SineWeightFacts for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory

/-- The literal prepared taper, expressed in the sine-plane coordinates. -/
noncomputable def preparedSinePlaneWeight (p : ℝ × ℝ) : ℝ :=
  preparedSineRadialWeight (p.1 ^ 2 + p.2 ^ 2)

/-- The two original smooth gates give a nonnegative spectral weight. -/
theorem prepared_sine_plane_weight_nonneg (p : ℝ × ℝ) :
    0 ≤ preparedSinePlaneWeight p := by
  unfold preparedSinePlaneWeight preparedSineRadialWeight
  exact mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)

/-- The exact prepared taper lies strictly inside the chart-error square;
this follows from its outer radial gate, rather than an assumed aperture. -/
theorem prepared_sine_plane_weight_support (p : ℝ × ℝ)
    (hw : preparedSinePlaneWeight p ≠ 0) :
    |p.1| ≤ (1 / 25 : ℝ) ∧ |p.2| ≤ (1 / 25 : ℝ) := by
  have hs := (prepared_sine_radial_weight_shell hw).2
  have hu : p.1 ^ 2 < (1 / 25 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg p.2]
  have hv : p.2 ^ 2 < (1 / 25 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg p.1]
  constructor
  · nlinarith [sq_abs p.1, abs_nonneg p.1]
  · nlinarith [sq_abs p.2, abs_nonneg p.2]

/-- The actual angular taper becomes the same sine-plane radial weight. -/
theorem prepared_angle_integrand_sine_weight
    (site : Stage1Native.SharedAction.CubicSite) (u v : ℝ)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    preparedAngleIntegrand site (Real.arcsin u) (Real.arcsin v) =
      C19Airy.phase ((site 0 : ℝ) * Real.arcsin u +
        (site 1 : ℝ) * Real.arcsin v) *
        (preparedSinePlaneWeight (u,v) : ℂ) := by
  have hsu : Real.sin (Real.arcsin u) = u :=
    Real.sin_arcsin (abs_le.mp hu).1 (abs_le.mp hu).2
  have hsv : Real.sin (Real.arcsin v) = v :=
    Real.sin_arcsin (abs_le.mp hv).1 (abs_le.mp hv).2
  simp only [preparedAngleIntegrand, preparedSinePlaneWeight,
    preparedSineRadialWeight, hsu, hsv,
    Complex.ofReal_mul]
  congr 1
  ring_nf

end C19Bessel
