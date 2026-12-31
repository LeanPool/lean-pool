/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PortionExcessGeAux

/-!
# Forward excess and the lower deficit

Source: Part V, Section 4.3 ("Use as `K_n` the supremum of `(μ(n(y - x)) - T(nx, ny))₊` over its
metric-graph point pairs of bounded
scaled distance covering the indicated portions … Every forward subinterval has `Q ≥ -K_n` by `μ ≥
λ_n h`"). Deterministic. For a walk
`p`, occurrence coordinates `u ≤ u'` whose walk points lie in the box `{|z_i - a_i| ≤ C₁ n}`, the
negative part of the forward excess
is at most the lower deficit `K = sup (μ(y - x) - T_metric(x, y))₊` over the metric-graph pairs of
the box (the supremum of
`metric_lowerDeficit_mean`, in `[0, ∞]`). Proof: the portion of the walk from `u` to `u'` is a
metric-graph route
between the two points whose cost is `fractionalOccurrenceCost`, so `T_metric ≤
fractionalOccurrenceCost`; and `λ_n h ≤ μ` on every vector
(`h ≤ μ`, `0 ≤ λ_n < 1`). Used by `windowRaw_le_aux` and `windowAux'_mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The forward excess between two occurrences in a box is at least minus the lower deficit of the
box (Part V, Section 4.3).
-/
theorem portionExcess_ge {μ : PlaneNorm} (f : FlatFace μ) (n : ℕ+) (ω : Config) (p :
  ParametrizedWalk)
    (u u' : ℝ) (huu' : u ≤ u') (a : Plane) (C₁ : ℝ)
    (hu : ∀ i : Fin 2, |walkPoint p u i - a i| ≤ C₁ * (n : ℝ))
    (hu' : ∀ i : Fin 2, |walkPoint p u' i - a i| ≤ C₁ * (n : ℝ)) :
    ENNReal.ofReal (-forwardExcess f.h n ω p u u') ≤
      ⨆ xy : {xy : MetricGraphPoint × MetricGraphPoint //
              (∀ i : Fin 2, |xy.1.val i - a i| ≤ C₁ * (n : ℝ)) ∧ (∀ i : Fin 2, |xy.2.val i - a i| ≤
                C₁ * (n : ℝ))},
            ENNReal.ofReal (μ.val (xy.val.2.val - xy.val.1.val) -
                (metricGraphPassageTime ω xy.val.1 xy.val.2
              : ℝ)) := by
  refine (ENNReal.ofReal_le_ofReal (neg_forwardExcess_le f n ω p huu')).trans ?_
  exact le_iSup
    (fun xy : {xy : MetricGraphPoint × MetricGraphPoint //
        (∀ i : Fin 2, |xy.1.val i - a i| ≤ C₁ * (n : ℝ)) ∧
          (∀ i : Fin 2, |xy.2.val i - a i| ≤ C₁ * (n : ℝ))} =>
      ENNReal.ofReal (μ.val (xy.val.2.val - xy.val.1.val) -
          (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ)))
    ⟨(Roads.walkPointGraph p u, Roads.walkPointGraph p u'), hu, hu'⟩

end AhlbergHoffman.Strict.Improvement
