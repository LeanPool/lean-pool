/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Norm

/-!
# The shape norm with atoms allowed

This is the proof of `AhlbergHoffman.Shape.exists_planeNorm_ae_tendsto`, with its
atomlessness assumption replaced by the sole consequence used in that proof:
`F {0} < bondCriticalProb 1`. The subcritical cheap-path estimate supplies a
strictly positive lower bound for the lattice time constant. All integrability,
translation, norm extension and radial convergence steps are unchanged.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open AhlbergHoffman.Shape

namespace AhlbergHoffman.Strict.Shape

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- A deterministic norm with radial limits for an iid law whose zero atom is subcritical.
For each fixed lattice direction the limit holds almost surely. -/
theorem exists_planeNorm_ae_tendsto [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F)
    (h0 : F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1))
    (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (passageTime ω 0 (n • z) : ℝ) / n) atTop (𝓝 (μ.val (toPlane z))) :=
  AhlbergHoffman.Shape.exists_planeNorm_ae_tendsto_of_subcritical hP h0 hA

end AhlbergHoffman.Strict.Shape
