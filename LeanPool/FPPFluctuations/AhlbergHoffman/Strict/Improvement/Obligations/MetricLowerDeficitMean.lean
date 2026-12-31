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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MetricLowerDeficitMeanAux

/-!
# The mean of the lower deficit over metric-graph pairs (Proposition 2.4, `model:metric`)

Source: Part V, Section 2 ("The expected maximum positive lower deficit in the box over metric-graph
pairs is
`O_{C₁}(n^ξ)`", `ξ = 9/10`) with the proof at Part V, Section 2. For metric-graph points `x, y` of
the box
`{u : |u_i - a_i| ≤ C₁ n}`, `E sup (μ(y - x) - T_metric(x,y))₊ ≤ C n^ξ` with `C` depending on `C₁`
only, for all `n ≥ 1`
and all translates `a`. The positive part is `ENNReal.ofReal` and the expectation is a lower
Lebesgue integral in `[0, ∞]`,
so no integrability default arises. Proof: the positive deficit is always at most `μ_max |y-x|₁ ≤ 4
μ_max C₁ n`
(nonnegativity); off the failure event of `metric_lowerDeficit_prob` (box enlarged by one lattice
step, i.e. `2 C₁` for
`n ≥ 1/C₁`), trimming the nonnegative partial end traversals of a path costs at most `2 μ_max` in
norm displacement (a
path reaching no vertex lies on one edge), so the deficit is at most `n^ξ + 2 μ_max`; the failure
probability is at most
`n^{-2}` for `n` large.
Uses: `metric_lowerDeficit_prob`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The expected maximal positive lower deficit over metric-graph pairs of a box is `O(n^{9/10})`,
uniformly over
translates (Proposition 2.4, metric-graph pairs). -/
theorem metric_lowerDeficit_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ a : Plane,
      ∫⁻ ω, ⨆ xy : {xy : MetricGraphPoint × MetricGraphPoint //
            (∀ i : Fin 2, |xy.1.val i - a i| ≤ C₁ * n) ∧ (∀ i : Fin 2, |xy.2.val i - a i| ≤ C₁ *
            n)},
          ENNReal.ofReal (μ.val (xy.val.2.val - xy.val.1.val) -
            (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ)) ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (9 / 10 : ℝ)) := by
  exact MetricLowerDeficitMeanAux.main P F hPF p hp hMoment hAtom μ hμ C₁ hC₁

end AhlbergHoffman.Strict.Improvement
