/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DeficitMeasurableAux

/-!
# Measurability of the lower deficit of a box

Source: Part V, Section 4.3 (the variable `K_n`; "Taking the indicated local suprema and applying
Markov proves the result"; the
expectation of the supremum). Generic. The lower deficit `ω ↦ sup_{(x, y)} (μ(y - x) - T_metric(x,
y))₊` over the metric-graph pairs of a box is a
measurable function of the weights. Proof plan (about 200 lines): for fixed points the metric
passage time is an infimum, over finitely many
edge sequences with rational endpoint fractions, of continuous functions of the weights; it is
jointly continuous in the endpoints, and the
box pairs have a countable dense subset, so the supremum is a countable supremum. Used by
`windowRaw_le_aux` and `gaugeTail`, where the
majorant must be measurable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The lower deficit of a box of metric-graph pairs is measurable (Part V, Section 4.3). -/
theorem deficit_measurable (μ : PlaneNorm) (C₁ : ℝ) (n : ℕ) (a : Plane) :
    Measurable (fun ω : Config =>
      ⨆ xy : {xy : MetricGraphPoint × MetricGraphPoint //
              (∀ i : Fin 2, |xy.1.val i - a i| ≤ C₁ * (n : ℝ)) ∧ (∀ i : Fin 2, |xy.2.val i - a i| ≤
                C₁ * (n : ℝ))},
            ENNReal.ofReal
              (μ.val (xy.val.2.val - xy.val.1.val) -
                (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ))) := by
  exact DeficitMeasurableAux.measurable_iSup_ofRealDeficit μ
    (ι := {xy : MetricGraphPoint × MetricGraphPoint //
              (∀ i : Fin 2, |xy.1.val i - a i| ≤ C₁ * (n : ℝ)) ∧
                (∀ i : Fin 2, |xy.2.val i - a i| ≤ C₁ * (n : ℝ))}) (fun xy => xy.val)

end AhlbergHoffman.Strict.Improvement
