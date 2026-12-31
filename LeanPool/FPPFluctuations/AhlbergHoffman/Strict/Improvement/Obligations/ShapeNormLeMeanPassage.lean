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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.Shape.Radial

/-!
# The shape norm is at most the mean passage time

Source: Part V, Section 1 ("Subadditivity gives `μ(z) ≤ g(z) ≤ m₁|z|₁`") and Part V, Section 2
(`μ(z) = inf_k g(kz)/k`). For every
lattice point `z`, the almost-sure shape norm `μ` is at most the mean passage time `g(z) = E
T(0,z)`.
Proof: `g(kz) ≤ k g(z)` by subadditivity and stationarity, and `g(kz)/k → μ(z)` (`floorMean_tendsto`
at `x = z`, where
`⌊kz⌋ = kz`); `g(z)` is finite by `meanPassage_lipschitz` (so `toReal` loses nothing).
Uses: `floorMean_tendsto`, `meanPassage_lipschitz`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- `μ(z) ≤ g(z)` for every lattice point (Part V, Sections 1 and 2). -/
theorem shapeNorm_le_meanPassage
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (z : ℤ × ℤ) :
    μ.val (toPlane z) ≤ (meanPassage P z).toReal := by
  have hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F := MI.integrable_weight_of_moment hp hMoment
  have hg : (meanPassage P z).toReal = meanPassageTime P z := by
    unfold meanPassage meanPassageTime
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => NNReal.coe_nonneg _)
      (Shape.measurable_passageTime_real 0 z).aestronglyMeasurable]
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [hg]
  exact MI.shapeNorm_le_meanPassageTime hPF hF hμ z

end AhlbergHoffman.Strict.Improvement
