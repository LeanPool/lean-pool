/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.IdealPolar

/-! # ChartFactorization for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory

/-- The normalized three-coordinate Brillouin chart factors exactly into
one axial coordinate and the two remaining transverse coordinates. This is
the measure identity needed after the actual prepared spectrum has been
shown to factor on its support. -/
theorem chart_integral_axial_transverse_factor
    (g : ℝ → ℂ) (f : (Fin 2 → ℝ) → ℂ) :
    (∫ u : Fin 3 → ℝ,
      g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 u).1) *
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 u).2)
        ∂C19Airy.chartMeasure) =
      (∫ a : ℝ, g a ∂(volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))) *
      (∫ v : Fin 2 → ℝ, f v ∂Measure.pi (fun _ : Fin 2 =>
        (volume : Measure ℝ).restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))) := by
  let μ : Fin 3 → Measure ℝ := fun _ =>
    (volume : Measure ℝ).restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hpres : MeasurePreserving e (Measure.pi μ)
      ((μ 2).prod (Measure.pi fun j => μ ((2 : Fin 3).succAbove j))) :=
    measurePreserving_piFinSuccAbove μ 2
  have hcomp := hpres.integral_comp'
    (fun q : ℝ × (Fin 2 → ℝ) => g q.1 * f q.2)
  calc
    _ = ∫ q : ℝ × (Fin 2 → ℝ), g q.1 * f q.2
        ∂((μ 2).prod (Measure.pi fun j => μ ((2 : Fin 3).succAbove j))) := by
          simpa only [C19Airy.chartMeasure, μ, e] using hcomp
    _ = _ := by
      simpa [μ] using (integral_prod_mul (μ := μ 2)
        (ν := Measure.pi fun j => μ ((2 : Fin 3).succAbove j)) g f)

end C19Bessel
