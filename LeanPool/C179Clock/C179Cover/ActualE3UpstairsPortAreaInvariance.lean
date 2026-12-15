/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.MeasuredLiftHyperbolicArea
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Group.Action

/-! Appendix E: Actual E3 Upstairs Port Area Invariance. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane MeasureTheory
open C179Analytic.MeasuredLiftHyperbolicArea
open scoped MatrixGroups UpperHalfPlane MeasureTheory
attribute [local instance] upperBorel
noncomputable section

theorem c179_E3_original_portArea_eq_stock_volume :
    portArea = (volume : Measure ℍ) :=
  UpperHalfPlane.volume_def.symm

theorem c179_E3_actual_PGL_portArea_invariant :
    SMulInvariantMeasure (PGL(2, ℝ)) ℍ portArea := by
  constructor
  intro p s hs
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective p
  have h : (volume : Measure ℍ) ((fun z : ℍ => g • z) ⁻¹' s) = (volume : Measure ℍ) s :=
    SMulInvariantMeasure.measure_preimage_smul g hs
  simpa only [c179_E3_original_portArea_eq_stock_volume,pglMk_smul] using h

theorem c179_E3_actual_deck_portArea_invariant (Γ : Subgroup PGL(2, ℝ)) :
    SMulInvariantMeasure Γ ℍ portArea := by
  let : SMulInvariantMeasure (PGL(2, ℝ)) ℍ portArea := c179_E3_actual_PGL_portArea_invariant
  constructor
  intro g s hs
  exact SMulInvariantMeasure.measure_preimage_smul (g:PGL(2, ℝ)) hs

end
end C179Cover
