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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DetourCostLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MeanPassageLipschitzAux

/-!
# The mean passage time is Lipschitz (`model:section`)

Source: Part V, Section 2. With `W_b` the least raw cost of the four detour routes of a bond
(`detourCost`),
`w = E W_b` is finite (`W_b ≤ τ_b` and `E τ < ∞`, or the tail bound `P(W_b > t) ≤ 9⁴ P(Y > t/9)`),
`g(z) ≤ w |z|₁`
(follow a coordinate path using the detours), and `|g(z) - g(z')| ≤ w |z - z'|₁` (subadditivity of
`g`, stationarity
and the same coordinate path). The value `w` is the common mean of `detourCost` over all bonds; that
every bond,
vertical ones included, has this mean is the content of `detourCost_law`.
Uses: `detourCost_law`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- `w = E W_b < ∞`, `g(z) ≤ w |z|₁` and `|g(z) - g(z')| ≤ w |z - z'|₁` (Part V, Section 2). -/
theorem meanPassage_lipschitz
    (P : Measure Config)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ w : ℝ, 0 ≤ w ∧ ∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P = ENNReal.ofReal w ∧
      ∀ z z' : ℤ × ℤ,
        meanPassage P z ≤ ENNReal.ofReal (w * latticeL1 z) ∧
        |(meanPassage P z).toReal - (meanPassage P z').toReal| ≤ w * latticeL1 (z - z') := by
  have hfin := MeanPassageLipschitz.lintegral_detourCost_lt_top P F hPF hp hMoment
  have hwE : ∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P =
      ENNReal.ofReal (∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P).toReal :=
    (ENNReal.ofReal_toReal hfin.ne).symm
  refine ⟨(∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P).toReal, ENNReal.toReal_nonneg, hwE, fun z z' =>
    ?_⟩
  refine MeanPassageLipschitz.lipschitz_of_bondMean ENNReal.toReal_nonneg (fun u vertical =>
    ?_) z z'
  rw [← hwE, ← lintegral_map measurable_coe_nnreal_ennreal
    (MeanPassageLipschitz.measurable_detourCost u vertical),
    detourCost_law P F hPF p hp hMoment hAtom μ hμ u vertical,
    lintegral_map measurable_coe_nnreal_ennreal (MeanPassageLipschitz.measurable_detourCost 0
      false)]

end AhlbergHoffman.Strict.Improvement
