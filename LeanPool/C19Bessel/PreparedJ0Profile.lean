/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.RadialProfile

/-! # PreparedJ0Profile for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory Ehrenfest

/-- Quantitative `J₀` profile for the *literal native C19 narrow-forward-ring
preparation*. The profile has the same axial factor as the packet; both error
terms are computed from its actual finite-width taper. There is no delta-ring
substitution or assumed Bessel evolution. -/
theorem prepared_native_ring_J0_profile_raw (dt : ℝ)
    (site : Stage1Native.SharedAction.CubicSite) :
    let R : ℝ := ‖(⟨(site 0 : ℝ),(site 1 : ℝ)⟩ : ℂ)‖
    let A : ℂ := ∫ z : ℝ, preparedAxialFactor site z
      ∂(volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))
    let Mchart : ℝ := ∫ p in sineChartSquare,
      preparedSinePlaneWeight p ∂(volume.prod volume)
    let Echart : ℝ :=
      ((625 / 624 : ℝ) ^ 2 *
        (|(site 0 : ℝ)|+|(site 1 : ℝ)|) * ((2 / 25 : ℝ) ^ 3 / 6) +
        ((625 / 624 : ℝ) ^ 2 - 1))
    let Ewidth : ℝ := (2 * Real.pi) * R * (1 / 512 : ℝ)
    ‖(2 * Real.pi : ℝ) • ((2 * Real.pi : ℝ) •
        packetAt dt (narrowForwardRing (9 / 256)) 0 site) -
      A * (preparedRadialMass •
        (((2 * Real.pi : ℝ) : ℂ) *
          Complex.besselJ 0 (((17 / 512 : ℝ) * R : ℝ) : ℂ)))‖ ≤
      ‖A‖ * (Echart * Mchart + Ewidth * preparedRadialMass) := by
  let R : ℝ := ‖(⟨(site 0 : ℝ),(site 1 : ℝ)⟩ : ℂ)‖
  let A : ℂ := ∫ z : ℝ, preparedAxialFactor site z
    ∂(volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))
  let Mchart : ℝ := ∫ p in sineChartSquare,
    preparedSinePlaneWeight p ∂(volume.prod volume)
  let Echart : ℝ := (625 / 624 : ℝ) ^ 2 *
    (|(site 0 : ℝ)|+|(site 1 : ℝ)|) * ((2 / 25 : ℝ) ^ 3 / 6) +
      ((625 / 624 : ℝ) ^ 2 - 1)
  let Ewidth : ℝ := (2 * Real.pi) * R * (1 / 512 : ℝ)
  let J : ℂ := ((2 * Real.pi : ℝ) : ℂ) *
    Complex.besselJ 0 (((17 / 512 : ℝ) * R : ℝ) : ℂ)
  have hchart : ‖preparedSinePlaneIntegral site -
      preparedIdealSineIntegral site‖ ≤ Echart * Mchart := by
    exact prepared_sine_chart_error site
  have hwidth : ‖preparedIdealSineIntegral site -
      preparedRadialMass • J‖ ≤ Ewidth * preparedRadialMass := by
    rw [prepared_ideal_sine_radial_bessel]
    have hp (r : ℝ) :
        r • ((preparedSineRadialWeight (r ^ 2) : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ) *
            Complex.besselJ 0 ((r * R : ℝ) : ℂ))) =
        preparedRadialDensity r •
          (((2 * Real.pi : ℝ) : ℂ) *
            Complex.besselJ 0 ((r * R : ℝ) : ℂ)) := by
      simp only [preparedRadialDensity, mul_smul, Complex.real_smul,
        Complex.ofReal_mul]
    change ‖(∫ r in Set.Ioi (0 : ℝ),
        r • ((preparedSineRadialWeight (r ^ 2) : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ) *
            Complex.besselJ 0 ((r * R : ℝ) : ℂ)))) -
      preparedRadialMass • J‖ ≤ Ewidth * preparedRadialMass
    simp_rw [hp]
    exact prepared_radial_bessel_width_integrated
      (site 0 : ℝ) (site 1 : ℝ)
  have hcombined : ‖preparedSinePlaneIntegral site -
      preparedRadialMass • J‖ ≤
      Echart * Mchart + Ewidth * preparedRadialMass := by
    calc
      ‖preparedSinePlaneIntegral site - preparedRadialMass • J‖ =
          ‖(preparedSinePlaneIntegral site -
              preparedIdealSineIntegral site) +
            (preparedIdealSineIntegral site -
              preparedRadialMass • J)‖ := by
          congr 1
          ring
      _ ≤ ‖preparedSinePlaneIntegral site -
            preparedIdealSineIntegral site‖ +
          ‖preparedIdealSineIntegral site -
            preparedRadialMass • J‖ := norm_add_le _ _
      _ ≤ Echart * Mchart + Ewidth * preparedRadialMass :=
        add_le_add hchart hwidth
  rw [prepared_ring_initial_sine_chart]
  change ‖A * preparedSinePlaneIntegral site -
    A * (preparedRadialMass • J)‖ ≤
      ‖A‖ * (Echart * Mchart + Ewidth * preparedRadialMass)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left hcombined (norm_nonneg A)

/-- The exact prepared-ring J₀ statement shared by the challenge and solution. -/
public def preparedNativeRingJ0Claim : Prop :=
  ∀ (dt : ℝ) (site : Stage1Native.SharedAction.CubicSite),
    let R : ℝ := ‖(⟨(site 0 : ℝ),(site 1 : ℝ)⟩ : ℂ)‖
    let A : ℂ := ∫ z : ℝ, preparedAxialFactor site z
      ∂(volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))
    let Mchart : ℝ := ∫ p in sineChartSquare,
      preparedSinePlaneWeight p ∂(volume.prod volume)
    let Echart : ℝ :=
      ((625 / 624 : ℝ) ^ 2 *
        (|(site 0 : ℝ)|+|(site 1 : ℝ)|) * ((2 / 25 : ℝ) ^ 3 / 6) +
        ((625 / 624 : ℝ) ^ 2 - 1))
    let Ewidth : ℝ := (2 * Real.pi) * R * (1 / 512 : ℝ)
    ‖(2 * Real.pi : ℝ) • ((2 * Real.pi : ℝ) •
        packetAt dt (narrowForwardRing (9 / 256)) 0 site) -
      A * (preparedRadialMass •
        (((2 * Real.pi : ℝ) : ℂ) *
          Complex.besselJ 0 (((17 / 512 : ℝ) * R : ℝ) : ℂ)))‖ ≤
      ‖A‖ * (Echart * Mchart + Ewidth * preparedRadialMass)

/-- The proved profile discharges the public challenge proposition. -/
public theorem prepared_native_ring_J0_profile : preparedNativeRingJ0Claim := by
  intro dt site
  exact prepared_native_ring_J0_profile_raw dt site

end C19Bessel
