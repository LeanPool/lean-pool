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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonnegAux

/-!
# Nonnegativity of the mean period excess

Source: Part V, Lemma 3.3 and Section 3.2 with (3.7): for each complete period of an admissible
road,
`E D(γ[i,i+1]) = E Q_n(γ[i,i+1]) ≥ 0`; in particular `β = 1 + β_act ≥ 1` (Part V, Sections 3.2 and
10). Stated for every admissible
road in any direction `d`, frame and tracking radius (only `h ≤ μ` is used).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The mean tilted period excess of an admissible road is nonnegative (Part V, (3.7)). -/
theorem periodMean_nonneg
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ}
    {U : PrivateField} (R : AdmissibleRoad P n frame d r U) :
    0 ≤ periodMean f.h R := by
  exact PeriodMeanNonnegAux.main P F hPF p hp hMoment hAtom μ hμ f R

end AhlbergHoffman.Strict.Improvement
