/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.ChartFactorization

/-! # PreparedIntegralFactor for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest C19Airy Stage1Native.SharedAction MeasureTheory

/-- Transverse factor of the prepared packet integral. -/
noncomputable def preparedTransverseFactor
    (site : Stage1Native.SharedAction.CubicSite) (v : Fin 2 → ℝ) : ℂ :=
  C19Airy.phase ((2 * Real.pi * v 0) * (site 0 : ℝ) +
    (2 * Real.pi * v 1) * (site 1 : ℝ)) *
  (C19Airy.chartGate (1 / 8) (1 / 4)
    (C19Airy.phase (2 * Real.pi * v 0)) : ℂ) *
  (C19Airy.chartGate (1 / 8) (1 / 4)
    (C19Airy.phase (2 * Real.pi * v 1)) : ℂ) *
  (Real.smoothTransition
    ((Real.sin (2 * Real.pi * v 0) ^ 2 + Real.sin (2 * Real.pi * v 1) ^ 2 -
      (1 / 32 : ℝ) ^ 2) / ((1 / 8 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2)) : ℂ) *
  (Real.smoothTransition
    (((9 / 256 : ℝ) ^ 2 -
      (Real.sin (2 * Real.pi * v 0) ^ 2 + Real.sin (2 * Real.pi * v 1) ^ 2)) /
      (9 / 256 : ℝ) ^ 2) : ℂ)

/-- Axial factor of the prepared packet integral. -/
noncomputable def preparedAxialFactor
    (site : Stage1Native.SharedAction.CubicSite) (z : ℝ) : ℂ :=
  C19Airy.phase ((2 * Real.pi * z) * (site 2 : ℝ)) *
  (C19Airy.chartGate (1 / 8) (1 / 4)
    (C19Airy.phase (2 * Real.pi * z)) : ℂ) *
  (Real.smoothTransition
    ((Real.sin (2 * Real.pi * z) - (1 / 10 : ℝ))/(1 / 10 : ℝ)) : ℂ)

/-- The prepared ring's literal Fourier-chart integrand is a product of
transverse and axial factors. This is an identity for every chart point,
including zeros and remote aliases; no aperture factor is silently dropped. -/
theorem prepared_ring_integrand_factors
    (site : Stage1Native.SharedAction.CubicSite) (u : Fin 3 → ℝ) :
    C19Airy.phase (LeanDirac.latticePhase (radians u) site) *
      narrowForwardRing (9 / 256) (toTorus u) =
    preparedAxialFactor site (u 2) *
      preparedTransverseFactor site ![u 0, u 1] := by
  rw [narrow_ring_exact_chart_factors]
  have hp : LeanDirac.latticePhase (radians u) site =
      radians u 0 * (site 0 : ℝ) + radians u 1 * (site 1 : ℝ) +
        radians u 2 * (site 2 : ℝ) := by
    simp [LeanDirac.latticePhase, Fin.sum_univ_three]
  rw [hp]
  rw [show radians u 0 * (site 0 : ℝ) + radians u 1 * (site 1 : ℝ) +
      radians u 2 * (site 2 : ℝ) =
      radians u 2 * (site 2 : ℝ) +
      (radians u 0 * (site 0 : ℝ) + radians u 1 * (site 1 : ℝ)) by ring]
  rw [C19Airy.phase_add]
  change C19Airy.phase (radians u 2 * (site 2 : ℝ)) *
      C19Airy.phase (radians u 0 * (site 0 : ℝ) +
        radians u 1 * (site 1 : ℝ)) * _ = _
  simp [C19Airy.chartAperture, Fin.prod_univ_three,
    C19Airy.axisCharacter_on_lift, radians,
    preparedAxialFactor, preparedTransverseFactor]
  ring

/-- The actual prepared ring's full initial Fourier synthesis is exactly an
axial integral times a transverse integral, with the original chart gates
and smooth radial taper retained. -/
theorem prepared_ring_initial_integral_factors (dt : ℝ)
    (site : Stage1Native.SharedAction.CubicSite) :
    packetAt dt (narrowForwardRing (9 / 256)) 0 site =
      (∫ z : ℝ, preparedAxialFactor site z
        ∂(volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))) *
      (∫ v : Fin 2 → ℝ, preparedTransverseFactor site v
        ∂Measure.pi (fun _ : Fin 2 =>
          (volume : Measure ℝ).restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))) := by
  rw [narrow_ring_initial_chart]
  have hpoint (u : Fin 3 → ℝ) :
      C19Airy.phase (LeanDirac.latticePhase (radians u) site) *
        narrowForwardRing (9 / 256) (toTorus u) =
      preparedAxialFactor site
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 u).1) *
      preparedTransverseFactor site
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 u).2) := by
    rw [prepared_ring_integrand_factors]
    have haxis :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 u).1 = u 2 := rfl
    have htrans :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 u).2 =
          ![u 0, u 1] := by
      funext j
      fin_cases j <;> rfl
    rw [haxis, htrans]
  simp_rw [hpoint]
  exact chart_integral_axial_transverse_factor
    (preparedAxialFactor site) (preparedTransverseFactor site)

end C19Bessel
