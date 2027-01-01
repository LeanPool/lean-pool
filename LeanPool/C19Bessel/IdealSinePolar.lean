/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.SineProduct
public import LeanPool.C19Bessel.IdealPolar

/-! # IdealSinePolar for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory

theorem prepared_sine_support_inside_chart :
    (1 / 25 : ℝ) ≤ sineChartExtent := by
  have hβ : (2 * Real.pi/25 : ℝ) ≤ Real.pi/2 := by
    nlinarith [Real.pi_pos]
  have hs := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ 2 * Real.pi/25) hβ
  have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  calc
    (1 / 25 : ℝ) ≤ 4 / 25 := by norm_num
    _ = (2/Real.pi) * (2 * Real.pi/25) := by field_simp; ring
    _ ≤ sineChartExtent := by simpa only [sineChartExtent] using hs

theorem prepared_sine_plane_weight_outside_zero (p : ℝ × ℝ)
    (hp : p ∉ sineChartSquare) : preparedSinePlaneWeight p = 0 := by
  by_contra hn
  obtain ⟨hu,hv⟩ := prepared_sine_plane_weight_support p hn
  apply hp
  exact ⟨abs_le.mp (hu.trans prepared_sine_support_inside_chart),
    abs_le.mp (hv.trans prepared_sine_support_inside_chart)⟩

/-- The square is merely a chart for the genuinely radial ideal comparator.
The declared taper already vanishes outside it. -/
theorem prepared_ideal_sine_integral_full_plane
    (site : Stage1Native.SharedAction.CubicSite) :
    preparedIdealSineIntegral site =
      ∫ p : ℝ × ℝ,
        (preparedSineRadialWeight (p.1 ^ 2 + p.2 ^ 2) : ℂ) *
          C19Airy.phase ((site 0 : ℝ) * p.1 + (site 1 : ℝ) * p.2) := by
  unfold preparedIdealSineIntegral
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  · intro p hp
    simp [prepared_sine_plane_weight_outside_zero p hp]

/-- The prepared ideal comparator is exactly the polar integral of the
actual finite-width radial taper. -/
theorem prepared_ideal_sine_integral_polar
    (site : Stage1Native.SharedAction.CubicSite) :
    preparedIdealSineIntegral site =
      ∫ p in polarCoord.target,
        p.1 • ((preparedSineRadialWeight (p.1 ^ 2) : ℂ) *
          C19Airy.phase (p.1 * ((site 0 : ℝ) * Real.cos p.2+
            (site 1 : ℝ) * Real.sin p.2))) := by
  rw [prepared_ideal_sine_integral_full_plane]
  exact ideal_radial_plane_polar preparedSineRadialWeight
    (site 0 : ℝ) (site 1 : ℝ)

end C19Bessel
