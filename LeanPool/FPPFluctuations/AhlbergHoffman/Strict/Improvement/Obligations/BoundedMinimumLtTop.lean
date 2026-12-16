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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoundedMinimumLtTopAux

/-!
# The bounded-length minimum has a finite mean (Part V, Proposition 3.4)

Source: Part V, Section 1, Proposition 2.3 and (2.3). Under the first-moment bound, the mean of the
bounded-length minimum is finite: for `z` and `L` with `|z|₁ ≤ L` there is a
simple path of at most `L` steps from `0` to `z` (a coordinate path with loops erased,
`boundedPaths_nonempty`), the path is
a fixed finite set of edges, so `boundedMinimum ω 0 z L` is at most the sum of the weights of a
fixed finite set of edges,
and each weight has finite mean (`E τ ≤ 1 + E τ^p < ∞`, `p > 1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The mean of the bounded-length minimum is finite. -/
theorem boundedMinimum_lt_top
    (P : Measure Config)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (z : ℤ × ℤ) (L : ℕ) (hL : z.1.natAbs + z.2.natAbs ≤ L) :
    ∫⁻ ω, boundedMinimum ω 0 z L ∂P < ∞ := by
  have hF : ∫⁻ t, (t : ℝ≥0∞) ∂F < ∞ :=
    BoundedMinimumLtTopAux.lintegral_id_lt_top F p hp hMoment
  refine BoundedMinimumLtTopAux.lintegral_boundedMinimum_lt_top hPF hF
    (boundedPaths_nonempty (x := 0) (y := z) ?_)
  simpa using hL

end AhlbergHoffman.Strict.Improvement
