/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.AngularDirection

/-! # PolarProfile for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory

/-- Polar-coordinate kernel for the prepared transverse profile. -/
noncomputable def preparedPolarKernel
    (m n : ℝ) (p : ℝ × ℝ) : ℂ :=
  p.1 • ((preparedSineRadialWeight (p.1 ^ 2) : ℂ) *
    C19Airy.phase (p.1 * (m * Real.cos p.2 + n * Real.sin p.2)))

private theorem prepared_polar_kernel_continuous (m n : ℝ) :
    Continuous (preparedPolarKernel m n) := by
  unfold preparedPolarKernel preparedSineRadialWeight C19Airy.phase
  fun_prop (disch := norm_num)

/-- The polar kernel is integrable on the genuine polar target because the
finite radial taper has bounded support and the angular interval is finite. -/
theorem prepared_polar_kernel_integrable (m n : ℝ) :
    Integrable (preparedPolarKernel m n)
      ((volume.prod volume).restrict polarCoord.target) := by
  let K : Set (ℝ × ℝ) :=
    Set.Icc (-(9 / 256 : ℝ)) (9 / 256) ×ˢ
      Set.Icc (-Real.pi) Real.pi
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcompact : IntegrableOn (preparedPolarKernel m n) K
      (volume.prod volume) :=
    (prepared_polar_kernel_continuous m n).continuousOn.integrableOn_compact hK
  apply hcompact.of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet
  intro p hp
  have hrad : preparedSineRadialWeight (p.1 ^ 2) = 0 := by
    by_contra hn
    have hs := (prepared_sine_radial_weight_shell hn).2
    have habs : |p.1| ≤ (9 / 256 : ℝ) := by
      nlinarith [sq_abs p.1, abs_nonneg p.1]
    apply hp.2
    have hangle : p.2 ∈ Set.Icc (-Real.pi) Real.pi := by
      exact ⟨le_of_lt hp.1.2.1, le_of_lt hp.1.2.2⟩
    exact ⟨abs_le.mp habs, hangle⟩
  simp [preparedPolarKernel, hrad]

/-- Fubini separates the actual finite-width radial taper from its angular
kernel on the Mathlib polar chart. -/
theorem prepared_ideal_sine_polar_fubini
    (site : Stage1Native.SharedAction.CubicSite) :
    preparedIdealSineIntegral site =
      ∫ r in Set.Ioi (0 : ℝ),
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          preparedPolarKernel (site 0 : ℝ) (site 1 : ℝ) (r,θ) := by
  rw [prepared_ideal_sine_integral_polar]
  have hm :
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
      (volume.prod volume).restrict polarCoord.target := by
    exact Measure.prod_restrict _ _
  change (∫ p, preparedPolarKernel (site 0 : ℝ) (site 1 : ℝ) p
      ∂(volume.prod volume).restrict polarCoord.target) = _
  rw [← hm]
  have hi : Integrable (preparedPolarKernel (site 0 : ℝ) (site 1 : ℝ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    simpa only [hm] using
      (prepared_polar_kernel_integrable (site 0 : ℝ) (site 1 : ℝ))
  exact MeasureTheory.integral_prod _ hi

/-- The all-direction `J₀` kernel evaluates the angular part of each
occupied radius of the prepared radial spectrum. -/
theorem prepared_polar_angle_bessel (r m n : ℝ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      preparedPolarKernel m n (r,θ)) =
      r • ((preparedSineRadialWeight (r ^ 2) : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ) *
          Complex.besselJ 0 ((r*‖(⟨m,n⟩ : ℂ)‖ : ℝ) : ℂ))) := by
  have hI (f : ℝ → ℂ) :
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, f θ) =
        ∫ θ in -Real.pi..Real.pi, f θ := by
    rw [← integral_Ioc_eq_integral_Ioo]
    exact (intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)).symm
  simp only [preparedPolarKernel]
  rw [hI]
  rw [intervalIntegral.integral_smul]
  rw [intervalIntegral.integral_const_mul]
  rw [polar_angle_direction_eq_besselJZero]

/-- The radial integral of the actual taper has the exact all-direction
`J₀` kernel, before the finite-width approximation. -/
theorem prepared_ideal_sine_radial_bessel
    (site : Stage1Native.SharedAction.CubicSite) :
    preparedIdealSineIntegral site =
      ∫ r in Set.Ioi (0 : ℝ),
        r • ((preparedSineRadialWeight (r ^ 2) : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ) *
            Complex.besselJ 0
              ((r*‖(⟨(site 0 : ℝ),(site 1 : ℝ)⟩ : ℂ)‖ : ℝ) : ℂ))) := by
  rw [prepared_ideal_sine_polar_fubini]
  simp_rw [prepared_polar_angle_bessel]

end C19Bessel
