/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.PolarProfile

/-! # RadialProfile for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory

/-- The real radial density of the actual, finite-width prepared taper. -/
noncomputable def preparedRadialDensity (r : ℝ) : ℝ :=
  r * preparedSineRadialWeight (r ^ 2)

/-- Positive radial weight of the prepared annulus. -/
noncomputable def preparedRadialMass : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), preparedRadialDensity r

private theorem prepared_radial_density_continuous :
    Continuous preparedRadialDensity := by
  unfold preparedRadialDensity preparedSineRadialWeight
  fun_prop (disch := norm_num)

theorem prepared_radial_density_integrable :
    Integrable preparedRadialDensity (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let K : Set ℝ := Set.Icc (-(9 / 256 : ℝ)) (9 / 256)
  have hK : IsCompact K := isCompact_Icc
  have hcompact : IntegrableOn preparedRadialDensity K volume :=
    prepared_radial_density_continuous.continuousOn.integrableOn_compact hK
  apply hcompact.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro r hr
  have hw : preparedSineRadialWeight (r ^ 2) = 0 := by
    by_contra hn
    have hs := (prepared_sine_radial_weight_shell hn).2
    have habs : |r| ≤ (9 / 256 : ℝ) := by
      nlinarith [sq_abs r, abs_nonneg r]
    exact hr.2 (abs_le.mp habs)
  simp [preparedRadialDensity, hw]

private theorem prepared_radial_density_nonneg_ae :
    ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)),
      0 ≤ preparedRadialDensity r := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioi :
      MeasurableSet (Set.Ioi (0 : ℝ)))] with r hr
  unfold preparedRadialDensity preparedSineRadialWeight
  exact mul_nonneg (le_of_lt hr)
    (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _))

/-- The finite-width profile coefficient is genuinely nonzero. The radius
`1/30` lies strictly inside both declared smooth radial gates. -/
theorem prepared_radial_mass_pos : 0 < preparedRadialMass := by
  have hpoint : preparedRadialDensity (1 / 30 : ℝ) ≠ 0 := by
    have hi : 0 < (((1 / 30 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2) /
        ((1 / 8 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2)) := by norm_num
    have ho : 0 < (((9 / 256 : ℝ) ^ 2 - (1 / 30 : ℝ) ^ 2) /
        (9 / 256 : ℝ) ^ 2) := by norm_num
    have hgi : Real.smoothTransition
        (((1 / 30 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2) /
          ((1 / 8 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2)) ≠ 0 := by
      intro hz
      exact (not_le_of_gt hi) (Real.smoothTransition.zero_iff_nonpos.mp hz)
    have hgo : Real.smoothTransition
        (((9 / 256 : ℝ) ^ 2 - (1 / 30 : ℝ) ^ 2) /
          (9 / 256 : ℝ) ^ 2) ≠ 0 := by
      intro hz
      exact (not_le_of_gt ho) (Real.smoothTransition.zero_iff_nonpos.mp hz)
    exact mul_ne_zero (by norm_num) (mul_ne_zero hgi hgo)
  have hmeasure : 0 < volume
      (Function.support preparedRadialDensity ∩ Set.Ioi (0 : ℝ)) := by
    have hopen : IsOpen
        (Function.support preparedRadialDensity ∩ Set.Ioi (0 : ℝ)) :=
      (prepared_radial_density_continuous.isOpen_support).inter isOpen_Ioi
    apply IsOpen.measure_pos volume hopen
    exact ⟨1 / 30, hpoint, by norm_num⟩
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    prepared_radial_density_nonneg_ae
    prepared_radial_density_integrable).2 hmeasure

private theorem prepared_radial_bessel_integrable (m n : ℝ) :
    Integrable (fun r : ℝ =>
      preparedRadialDensity r •
        (((2 * Real.pi : ℝ) : ℂ) *
          Complex.besselJ 0 ((r*‖(⟨m,n⟩ : ℂ)‖ : ℝ) : ℂ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hm :
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
      (volume.prod volume).restrict polarCoord.target := by
    exact Measure.prod_restrict _ _
  have hi : Integrable (preparedPolarKernel m n)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    simpa only [hm] using prepared_polar_kernel_integrable m n
  have hinner := hi.integral_prod_left
  simp_rw [prepared_polar_angle_bessel] at hinner
  convert hinner using 1
  funext r
  simp only [preparedRadialDensity, mul_smul, Complex.real_smul,
    Complex.ofReal_mul]

/-- The finite radial width of the literal taper changes the all-direction
`J₀` profile by at most its exact `1/512` halfwidth times transverse distance
and total spectral mass. -/
theorem prepared_radial_bessel_width_integrated (m n : ℝ) :
    let R : ℝ := ‖(⟨m,n⟩ : ℂ)‖
    ‖(∫ r in Set.Ioi (0 : ℝ),
        preparedRadialDensity r •
          (((2 * Real.pi : ℝ) : ℂ) *
            Complex.besselJ 0 ((r * R : ℝ) : ℂ))) -
        preparedRadialMass •
          (((2 * Real.pi : ℝ) : ℂ) *
            Complex.besselJ 0 (((17 / 512 : ℝ) * R : ℝ) : ℂ))‖ ≤
      ((2 * Real.pi) * R * (1 / 512 : ℝ)) * preparedRadialMass := by
  let R : ℝ := ‖(⟨m,n⟩ : ℂ)‖
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let K : ℝ → ℂ := fun r =>
    ((2 * Real.pi : ℝ) : ℂ) *
      Complex.besselJ 0 ((r * R : ℝ) : ℂ)
  let K₀ : ℂ := ((2 * Real.pi : ℝ) : ℂ) *
    Complex.besselJ 0 (((17 / 512 : ℝ) * R : ℝ) : ℂ)
  let E : ℝ := (2 * Real.pi) * R * (1 / 512 : ℝ)
  have hR : 0 ≤ R := norm_nonneg _
  have hw : Integrable preparedRadialDensity μ :=
    prepared_radial_density_integrable
  have hA : Integrable (fun r => preparedRadialDensity r • K r) μ := by
    simpa only [K, R] using prepared_radial_bessel_integrable m n
  have hB : Integrable (fun r => preparedRadialDensity r • K₀) μ :=
    hw.smul_const K₀
  have hpoint : ∀ᵐ r ∂μ,
      ‖preparedRadialDensity r • K r -
        preparedRadialDensity r • K₀‖ ≤ preparedRadialDensity r * E := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi :
      MeasurableSet (Set.Ioi (0 : ℝ)))] with r hr
    have hdn : 0 ≤ preparedRadialDensity r := by
      unfold preparedRadialDensity
      exact mul_nonneg (le_of_lt hr)
        (mul_nonneg (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.nonneg _))
    by_cases hz : preparedSineRadialWeight (r ^ 2) = 0
    · simp [preparedRadialDensity, hz]
    · have hwidth := prepared_sine_radial_bessel_width
        (s := r ^ 2) (R := R) hz
      rw [Real.sqrt_sq_eq_abs, abs_of_pos hr,
        abs_of_nonneg hR] at hwidth
      have hkernel : ‖K r - K₀‖ ≤ E := by
        simpa only [K, K₀, E, ← mul_sub] using hwidth
      calc
        ‖preparedRadialDensity r • K r -
            preparedRadialDensity r • K₀‖ =
            preparedRadialDensity r * ‖K r - K₀‖ := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hdn]
        _ ≤ preparedRadialDensity r * E :=
          mul_le_mul_of_nonneg_left hkernel hdn
  change ‖(∫ r, preparedRadialDensity r • K r ∂μ) -
      preparedRadialMass • K₀‖ ≤ E * preparedRadialMass
  rw [preparedRadialMass, ← integral_smul_const]
  rw [← integral_sub hA hB]
  calc
    ‖∫ r, (preparedRadialDensity r • K r -
        preparedRadialDensity r • K₀) ∂μ‖ ≤
      ∫ r, ‖preparedRadialDensity r • K r -
        preparedRadialDensity r • K₀‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ r, preparedRadialDensity r * E ∂μ :=
      integral_mono_ae (hA.sub hB).norm (hw.mul_const E) hpoint
    _ = E * ∫ r, preparedRadialDensity r ∂μ := by
      rw [integral_mul_const]
      ring

end C19Bessel
