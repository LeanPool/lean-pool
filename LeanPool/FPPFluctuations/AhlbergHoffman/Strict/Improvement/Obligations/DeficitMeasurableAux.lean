/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Auxiliary lemmas for `deficit_measurable`

The cost of a fixed metric-graph walk is a continuous function of the weights, so the metric
passage time between two fixed points is an infimum of continuous functions, hence upper
semicontinuous in the weights. The positive deficit `ofReal (μ (y - x) - T(x, y))` of a fixed pair
is then lower semicontinuous, and so is any supremum of such deficits; lower semicontinuous
functions on the Borel space `Config` are measurable.
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.DeficitMeasurableAux

theorem continuous_stepCost {x y : MetricGraphPoint} (step : MetricGraphStep x y) :
    Continuous (fun ω : Config => metricGraphStepCost ω step) :=
  continuous_const.mul (continuous_apply _)

theorem continuous_walkCost {x y : MetricGraphPoint} (path : MetricGraphWalk x y) :
    Continuous (fun ω : Config => metricGraphWalkCost ω path) := by
  induction path with
  | nil => exact continuous_const
  | cons step tail ih => exact (continuous_stepCost step).add ih

theorem upperSemicontinuous_passageTime_real (x y : MetricGraphPoint) :
    UpperSemicontinuous (fun ω : Config => (metricGraphPassageTime ω x y : ℝ)) := by
  have h : UpperSemicontinuous (fun ω : Config => metricGraphPassageTime ω x y) :=
    upperSemicontinuous_ciInf (fun _ => OrderBot.bddBelow _)
      (fun path => (continuous_walkCost path).upperSemicontinuous)
  exact NNReal.continuous_coe.comp_upperSemicontinuous h (fun _ _ h => h)

theorem lowerSemicontinuous_ofRealDeficit (μ : PlaneNorm) (x y : MetricGraphPoint) :
    LowerSemicontinuous (fun ω : Config =>
      ENNReal.ofReal (μ.val (y.val - x.val) - (metricGraphPassageTime ω x y : ℝ))) := by
  have h : LowerSemicontinuous (fun ω : Config =>
      μ.val (y.val - x.val) - (metricGraphPassageTime ω x y : ℝ)) :=
    (continuous_const.sub continuous_id).comp_upperSemicontinuous_antitone
      (upperSemicontinuous_passageTime_real x y) (fun _ _ hab => sub_le_sub_left hab _)
  exact ENNReal.continuous_ofReal.comp_lowerSemicontinuous h
    (fun _ _ h => ENNReal.ofReal_le_ofReal h)

/-- A supremum of the positive deficits of any family of pairs of metric-graph points is
measurable in the weights. -/
theorem measurable_iSup_ofRealDeficit (μ : PlaneNorm) {ι : Type*}
    (p : ι → MetricGraphPoint × MetricGraphPoint) :
    Measurable (fun ω : Config => ⨆ i : ι,
      ENNReal.ofReal (μ.val ((p i).2.val - (p i).1.val) -
        (metricGraphPassageTime ω (p i).1 (p i).2 : ℝ))) :=
  (lowerSemicontinuous_iSup
    (fun i => lowerSemicontinuous_ofRealDeficit μ (p i).1 (p i).2)).measurable

end AhlbergHoffman.Strict.Improvement.DeficitMeasurableAux
