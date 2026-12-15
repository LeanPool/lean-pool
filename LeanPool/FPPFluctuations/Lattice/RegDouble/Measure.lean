/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The derivative measure in the slope chart, with its closed-interval characterization. -/

public section

open MeasureTheory CurvatureVariance
open scoped ENNReal

namespace FPPLattice

/-- The Stieltjes measure of the continuous, nondecreasing derivative of the slope cost. -/
@[expose] noncomputable def regSlopeMeasure (μ : PtNorm 1) (_hd : Differentiable ℝ (slopeCost μ))
    (hm : Monotone (deriv (slopeCost μ))) (hc : Continuous (deriv (slopeCost μ))) : Measure ℝ :=
  ({ toFun := deriv (slopeCost μ), mono' := hm,
     right_continuous' := fun _ => hc.continuousAt.continuousWithinAt } :
    StieltjesFunction ℝ).measure

theorem regSlopeMeasure_Icc (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    (hm : Monotone (deriv (slopeCost μ)))
    (hc : Continuous (deriv (slopeCost μ))) (a b : ℝ) :
    regSlopeMeasure μ hd hm hc (Set.Icc a b) =
      ENNReal.ofReal (deriv (slopeCost μ) b - deriv (slopeCost μ) a) := by
  let f : StieltjesFunction ℝ :=
    ⟨deriv (slopeCost μ), hm, fun _ => hc.continuousAt.continuousWithinAt⟩
  have ha : Function.leftLim (deriv (slopeCost μ)) a = deriv (slopeCost μ) a :=
    (hc.continuousAt.continuousWithinAt (s := Set.Iic a)).leftLim_eq
  change f.measure (Set.Icc a b) = _
  rw [f.measure_Icc]
  change ENNReal.ofReal (deriv (slopeCost μ) b - Function.leftLim (deriv (slopeCost μ)) a) = _
  rw [ha]

end FPPLattice
