/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.TransverseRadial
public import LeanPool.C19Bessel.BesselRadialBound

/-! # RadialAnnulus for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory


/-- The two factors of the actual radial taper depend only on the sine-plane
radius squared. This is the radial weight used by the later polar integral. -/
noncomputable def preparedSineRadialWeight (s : ℝ) : ℝ :=
  Real.smoothTransition
    ((s - (1 / 32 : ℝ) ^ 2) / ((1 / 8 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2)) *
  Real.smoothTransition
    (((9 / 256 : ℝ) ^ 2 - s) / (9 / 256 : ℝ) ^ 2)

theorem prepared_radial_taper_is_sine_radial (p : ℝ × ℝ) :
    preparedRadialTaper p = preparedSineRadialWeight
      (Real.sin (2 * Real.pi * p.1) ^ 2 + Real.sin (2 * Real.pi * p.2) ^ 2) := rfl

/-- A nonzero value of the declared taper lies strictly between its two
prepared sine radii; this uses no idealized delta ring. -/
theorem prepared_sine_radial_weight_shell {s : ℝ}
    (hw : preparedSineRadialWeight s ≠ 0) :
    (1 / 32 : ℝ) ^ 2 < s ∧ s < (9 / 256 : ℝ) ^ 2 := by
  unfold preparedSineRadialWeight at hw
  obtain ⟨hi, ho⟩ := mul_ne_zero_iff.mp hw
  have hinner : 0 < (s - (1 / 32 : ℝ) ^ 2) /
      ((1 / 8 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2) := by
    by_contra hn
    exact hi (Real.smoothTransition.zero_of_nonpos (le_of_not_gt hn))
  have houter : 0 < ((9 / 256 : ℝ) ^ 2 - s)/(9 / 256 : ℝ) ^ 2 := by
    by_contra hn
    exact ho (Real.smoothTransition.zero_of_nonpos (le_of_not_gt hn))
  have hdin : (0 : ℝ) < (1 / 8) ^ 2 - (1 / 32) ^ 2 := by norm_num
  have hdout : (0 : ℝ) < (9 / 256) ^ 2 := by norm_num
  constructor
  · exact sub_pos.mp ((div_pos_iff_of_pos_right hdin).mp hinner)
  · exact sub_pos.mp ((div_pos_iff_of_pos_right hdout).mp houter)

/-- The sine-plane radius of the actual taper differs from the midpoint
17/512 by at most 1/512, the exact finite-width budget. -/
theorem prepared_sine_radial_weight_halfwidth {s : ℝ}
    (hw : preparedSineRadialWeight s ≠ 0) :
    |Real.sqrt s - (17 / 512 : ℝ)| ≤ (1 / 512 : ℝ) := by
  obtain ⟨hlo,hhi⟩ := prepared_sine_radial_weight_shell hw
  have hs : 0 ≤ s := by nlinarith
  have hr0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hsq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs
  have hrlo : (1 / 32 : ℝ) < Real.sqrt s := by nlinarith
  have hrhi : Real.sqrt s < (9 / 256 : ℝ) := by nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- At every occupied radius of the actual taper, the full-angle `J₀`
kernel differs from the midpoint-ring kernel by the explicit finite-width
budget. This is pointwise; the integral-level prepared-packet bound remains
to be assembled with the chart Jacobian estimate. -/
theorem prepared_sine_radial_bessel_width {s R : ℝ}
    (hw : preparedSineRadialWeight s ≠ 0) :
    ‖((2 * Real.pi : ℝ) : ℂ) *
      (Complex.besselJ 0 (((Real.sqrt s) * R : ℝ) : ℂ) -
       Complex.besselJ 0 (((17 / 512 : ℝ) * R : ℝ) : ℂ))‖ ≤
      (2 * Real.pi) * |R| * (1 / 512 : ℝ) := by
  have h := besselJZero_radial_lipschitz (Real.sqrt s) (17 / 512) R
  exact h.trans (mul_le_mul_of_nonneg_left
    (prepared_sine_radial_weight_halfwidth hw)
    (mul_nonneg (by positivity) (abs_nonneg R)))

end C19Bessel
