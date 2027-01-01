/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.PreparedIntegralFactor

/-! # TransversePlane for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory

/-- The prepared ring's two-coordinate transverse chart uses the ordinary
product measure on the centered Brillouin square. This identity keeps the
literal transverse preparation; the next step is its sine substitution. -/
theorem prepared_transverse_pair_integral
    (site : Stage1Native.SharedAction.CubicSite) :
    (∫ v : Fin 2 → ℝ, preparedTransverseFactor site v
      ∂Measure.pi (fun _ : Fin 2 =>
        (volume : Measure ℝ).restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))) =
    ∫ p : ℝ × ℝ, preparedTransverseFactor site ![p.1,p.2]
      ∂((volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))).prod
        (volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
  have hp := measurePreserving_finTwoArrow μ
  have hi := hp.integral_comp'
    (fun p : ℝ × ℝ => preparedTransverseFactor site ![p.1,p.2])
  have hv (v : Fin 2 → ℝ) : ![v 0,v 1] = v := by
    funext j
    fin_cases j <;> rfl
  simp only [MeasurableEquiv.finTwoArrow_apply, hv] at hi
  simpa only [μ] using hi

end C19Bessel
