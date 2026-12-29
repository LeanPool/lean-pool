/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Companions.ExistsIsTimeConstant

/-! # Classical bounds for passage times in the increased configuration -/

public section

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

namespace FPPLattice

private theorem lattice_integral_passageTime_map_bumpConfig (P : Measure (Config 1))
    (v : ℝ≥0) (x y : Vertex 1) :
    ∫ ω, (passageTime ω x y : ℝ) ∂(P.map (bumpConfig v)) =
      ∫ ω, (passageTime (bumpConfig v ω) x y : ℝ) ∂P :=
  integral_map (measurable_bumpConfig v).aemeasurable
    (measurable_passageTime_real x y).aestronglyMeasurable

theorem exists_isTimeConstant_map_bumpConfig (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (v : ℝ≥0) :
    ∃ μp : PtNorm 1, IsTimeConstant (P.map (bumpConfig v)) μp :=
  CurvatureVariance.exists_isTimeConstant le_rfl _ (assumptionW_map_bumpWeight hW v) _
    (isIIDWeights_map_bumpConfig hP v)

theorem integrable_passageTime_bumpConfig_of_exp (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (v : ℝ≥0)
    (x y : Vertex 1) : Integrable (fun ω => (passageTime (bumpConfig v ω) x y : ℝ)) P :=
  (integrable_map_measure (measurable_passageTime_real x y).aestronglyMeasurable
    (measurable_bumpConfig v).aemeasurable).mp
    (integrable_passageTime_of_exp _ (exists_integrable_exp_map_bumpWeight hexp v) _
      (isIIDWeights_map_bumpConfig hP v) x y)

/-- Concentration for `T⁺` under the original law. -/
theorem measure_abs_passageTime_bumpConfig_sub_integral_gt_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hW : AssumptionW 1 F) (v : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ x y : Vertex 1, x ≠ y → ∀ w : ℝ, 1 ≤ w →
        P {ω | C * (Real.sqrt (‖point y - point x‖ * w) + w) <
            |(passageTime (bumpConfig v ω) x y : ℝ) -
              ∫ ω', (passageTime (bumpConfig v ω') x y : ℝ) ∂P|} ≤
          ENNReal.ofReal (Real.exp (-w)) := by
  obtain ⟨C, hC, h⟩ := measure_abs_passageTime_sub_integral_gt_le _ (assumptionW_map_bumpWeight hW
    v)
  refine ⟨C, hC, fun P _ hP x y hxy w hw => ?_⟩
  let Q := P.map (bumpConfig v)
  let m := ∫ ω, (passageTime ω x y : ℝ) ∂Q
  let z := C * (Real.sqrt (‖point y - point x‖ * w) + w)
  let A : Set (Config 1) := {ω | z < |(passageTime ω x y : ℝ) - m|}
  have hm : m = ∫ ω, (passageTime (bumpConfig v ω) x y : ℝ) ∂P :=
    lattice_integral_passageTime_map_bumpConfig P v x y
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_passageTime_real x y).sub_const m))
  have hQA : Q A ≤ ENNReal.ofReal (Real.exp (-w)) :=
    h Q (isIIDWeights_map_bumpConfig hP v) x y hxy w hw
  change (P.map (bumpConfig v)) A ≤ _ at hQA
  rw [Measure.map_apply (measurable_bumpConfig v) hA] at hQA
  rw [← hm]
  exact hQA

/-- The nonrandom error for `T⁺`, `μ⁺` the time constant of the increased law. -/
theorem integral_passageTime_bumpConfig_sub_timeConstant_bounds (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hW : AssumptionW 1 F) (v : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μp : PtNorm 1, IsTimeConstant (P.map (bumpConfig v)) μp → ∀ x y : Vertex 1, x ≠ y →
        μp.val (point y - point x) ≤ ∫ ω, (passageTime (bumpConfig v ω) x y : ℝ) ∂P ∧
          ∫ ω, (passageTime (bumpConfig v ω) x y : ℝ) ∂P ≤ μp.val (point y - point x) +
            C * Real.sqrt ‖point y - point x‖ * Real.log (2 + ‖point y - point x‖) := by
  obtain ⟨C, hC, h⟩ :=
    integral_passageTime_sub_timeConstant_bounds _ (assumptionW_map_bumpWeight hW v)
  refine ⟨C, hC, fun P _ hP μp hμp x y hxy => ?_⟩
  rw [← lattice_integral_passageTime_map_bumpConfig]
  exact h _ (isIIDWeights_map_bumpConfig hP v) μp hμp x y hxy

end FPPLattice
