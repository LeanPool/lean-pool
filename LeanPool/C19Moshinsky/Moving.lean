/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.Protocol

/-! # The signed incident carrier and moving Fresnel front -/

@[expose] public section

open Complex MeasureTheory Filter C19Talbot C19Wigner Set
open scoped Topology Interval

namespace Moshinsky
noncomputable section

/-- In the positive native time-phase convention a right-moving beam has
spatial carrier exp(-i p x). Its zero-momentum profile is viewed at x − 2tp. -/
def frontCoordinate (p t x : ℝ) : ℝ := x - 2 * t*p

/-- Phase of the plane carrier used to remove the beam's mean momentum. -/
def incidentPhase (p t x : ℝ) : ℂ := unitPhase (-p*x + t*p^2)

/-- The incident beam is prepared on the negative side. The integration
coordinate y is minus the preparation coordinate. -/
def movingAperture (p t width x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..width, fresnelKernel t (x + y) * unitPhase (p*y)

theorem incidentPhase_norm (p t x : ℝ) : ‖incidentPhase p t x‖ = 1 := unitPhase_norm _

private theorem moving_kernel_identity {t : ℝ} (ht : 0 < t) (p x y : ℝ) :
    fresnelKernel t (x + y) * unitPhase (p*y) =
      incidentPhase p t x * fresnelKernel t (frontCoordinate p t x + y) := by
  simp only [fresnelKernel, incidentPhase, unitPhase, frontCoordinate]
  rw [mul_assoc (gaussianScale _), mul_left_comm (exp _) (gaussianScale _),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [ofReal_ne_zero.mpr ht.ne']
  ring

/-- A moving incident wave has exactly the same Fresnel profile in its
moving coordinate, up to the incident phase fixed by the branch. -/
theorem movingAperture_translation {t : ℝ} (ht : 0 < t) (p width x : ℝ) :
    movingAperture p t width x =
      incidentPhase p t x * apertureProfile t width (frontCoordinate p t x) := by
  unfold movingAperture apertureProfile
  simp_rw [moving_kernel_identity ht p x, intervalIntegral.integral_const_mul]

theorem movingAperture_intensity {t : ℝ} (ht : 0 < t) (p width x : ℝ) :
    intensity (movingAperture p t width x) =
      intensity (apertureProfile t width (frontCoordinate p t x)) := by
  rw [movingAperture_translation ht, intensity, norm_mul, incidentPhase_norm, one_mul]
  rfl

/-- At x = 2tp the moving beam has the same hard-aperture widening
benchmark. Replacing p by −p changes the sign of that front coordinate. -/
private theorem moving_front_quarter {t : ℝ} (ht : 0 < t) (p : ℝ) :
    Tendsto (fun width => intensity (movingAperture p t width (2 * t*p))) atTop (𝓝 (1 / 4)) := by
  simp_rw [movingAperture_intensity ht, frontCoordinate, sub_self]
  exact aperture_intensity_tendsto_quarter ht

/-- Fourier coefficient of the actual modulated preparation. -/
def movingSpectrum (width p k : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..width, unitPhase (p*y) * exp (I * (y : ℂ) * (k : ℂ))

theorem movingSpectrum_shift (width p k : ℝ) :
    movingSpectrum width p k = apertureSpectrum width (k+p) := by
  unfold movingSpectrum apertureSpectrum
  apply intervalIntegral.integral_congr_ae
  exact Filter.Eventually.of_forall fun y _ => by
    unfold unitPhase
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring

/-- The regulator is applied relative to the carrier. Its argument is the
same shifted wave number as that of the aperture spectrum. -/
def movingDensity (d width p k : ℝ) : ℂ := spectralDensity d width (k+p)

private theorem movingDensity_from_preparation (d width p k : ℝ) :
    movingDensity d width p k =
      angularNormalization * exp (-(d : ℂ) * ((k+p : ℝ) : ℂ)^2) * movingSpectrum width p k := by
  rw [movingSpectrum_shift]
  rfl

theorem continuous_movingDensity (d width p : ℝ) : Continuous (movingDensity d width p) :=
  (continuous_spectralDensity d width).comp (continuous_id.add continuous_const)

/-- Fourier evolution of the regulated moving preparation. -/
def dampedMovingAperture (d p t width x : ℝ) : ℂ :=
  ∫ k : ℝ, movingDensity d width p k * oscillator t x k

private theorem oscillator_carrier (p t x k : ℝ) :
    oscillator t x (k-p) = incidentPhase p t x * oscillator t (frontCoordinate p t x) k := by
  unfold oscillator incidentPhase frontCoordinate
  rw [← C19Talbot.unitPhase_add]
  congr 1
  ring

theorem dampedMovingAperture_translation (d p t width x : ℝ) :
    dampedMovingAperture d p t width x =
      incidentPhase p t x * dampedAperture d t width (frontCoordinate p t x) := by
  unfold dampedMovingAperture
  conv_lhs =>
    rw [← integral_add_right_eq_self
    (fun k : ℝ => movingDensity d width p k * oscillator t x k) (-p)]
  rw [dampedAperture_eq_density, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k => by
    change movingDensity d width p (k-p) * oscillator t x (k-p) = _
    rw [oscillator_carrier]
    unfold movingDensity
    rw [sub_add_cancel]
    ring

private theorem dampedMovingAperture_tendsto {t width : ℝ} (ht : 0 < t) (hw : 0 ≤ width) (p x : ℝ) :
    Tendsto (fun d => dampedMovingAperture d p t width x) (𝓝[>] (0 : ℝ))
      (𝓝 (movingAperture p t width x)) := by
  simp_rw [dampedMovingAperture_translation, movingAperture_translation ht]
  exact (dampedAperture_tendsto_profile ht hw _).const_mul _

end
end Moshinsky
