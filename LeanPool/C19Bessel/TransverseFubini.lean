/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.RadialAnnulus
public import Mathlib.MeasureTheory.Integral.Prod

/-! # TransverseFubini for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory


/-- The exact transverse integrand after certified chart-gate removal. -/
noncomputable def preparedRadialPlaneIntegrand
    (site : Stage1Native.SharedAction.CubicSite) (p : ℝ × ℝ) : ℂ :=
  C19Airy.phase ((2 * Real.pi * p.1) * (site 0 : ℝ) +
    (2 * Real.pi * p.2) * (site 1 : ℝ)) *
  (preparedRadialTaper p : ℂ)

private theorem prepared_radial_plane_continuous
    (site : Stage1Native.SharedAction.CubicSite) :
    Continuous (preparedRadialPlaneIntegrand site) := by
  unfold preparedRadialPlaneIntegrand preparedRadialTaper C19Airy.phase
  fun_prop (disch := norm_num)

/-- Fubini for the actual prepared transverse radial integral, with its
compact support providing the required Bochner integrability. -/
theorem prepared_transverse_radial_fubini
    (site : Stage1Native.SharedAction.CubicSite) :
    (∫ p in (Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
        Set.Icc (-(1 / 25 : ℝ)) (1 / 25)),
      preparedRadialPlaneIntegrand site p ∂(volume.prod volume)) =
    ∫ x in Set.Icc (-(1 / 25 : ℝ)) (1 / 25),
      ∫ y in Set.Icc (-(1 / 25 : ℝ)) (1 / 25),
        preparedRadialPlaneIntegrand site (x,y) := by
  let A : Set ℝ := Set.Icc (-(1 / 25 : ℝ)) (1 / 25)
  have hc : IsCompact (A ×ˢ A) := isCompact_Icc.prod isCompact_Icc
  have hf : Integrable (preparedRadialPlaneIntegrand site)
      ((volume.prod volume).restrict (A ×ˢ A)) :=
    (prepared_radial_plane_continuous site).continuousOn.integrableOn_compact hc
  have hm : ((volume.restrict A).prod (volume.restrict A)) =
      (volume.prod volume).restrict (A ×ˢ A) := Measure.prod_restrict A A
  change (∫ p, preparedRadialPlaneIntegrand site p
      ∂(volume.prod volume).restrict (A ×ˢ A)) =
    ∫ x, (∫ y, preparedRadialPlaneIntegrand site (x,y)
      ∂volume.restrict A) ∂volume.restrict A
  rw [← hm]
  exact MeasureTheory.integral_prod _ (by simpa only [hm] using hf)

/-- The actual transverse radial integral has the interval-integral form
required by the exact sine-chart substitution. -/
theorem prepared_transverse_radial_nested_interval
    (site : Stage1Native.SharedAction.CubicSite) :
    (∫ p in (Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
        Set.Icc (-(1 / 25 : ℝ)) (1 / 25)),
      preparedRadialPlaneIntegrand site p ∂(volume.prod volume)) =
    ∫ x in (-(1 / 25 : ℝ))..(1 / 25 : ℝ),
      ∫ y in (-(1 / 25 : ℝ))..(1 / 25 : ℝ),
        preparedRadialPlaneIntegrand site (x,y) := by
  have hI (f : ℝ → ℂ) :
      (∫ x in Set.Icc (-(1 / 25 : ℝ)) (1 / 25), f x) =
      ∫ x in (-(1 / 25 : ℝ))..(1 / 25 : ℝ), f x := by
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le (by norm_num :
      (-(1 / 25 : ℝ)) ≤ (1 / 25 : ℝ))).symm
  calc
    _ = ∫ x in Set.Icc (-(1 / 25 : ℝ)) (1 / 25),
          ∫ y in Set.Icc (-(1 / 25 : ℝ)) (1 / 25),
            preparedRadialPlaneIntegrand site (x,y) :=
      prepared_transverse_radial_fubini site
    _ = ∫ x in Set.Icc (-(1 / 25 : ℝ)) (1 / 25),
          ∫ y in (-(1 / 25 : ℝ))..(1 / 25 : ℝ),
            preparedRadialPlaneIntegrand site (x,y) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x _
      exact hI (fun y => preparedRadialPlaneIntegrand site (x,y))
    _ = _ := hI _

end C19Bessel
