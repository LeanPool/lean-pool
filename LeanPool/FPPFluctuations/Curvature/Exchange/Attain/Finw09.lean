/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Finw08
import LeanPool.FPPFluctuations.Curvature.Exchange.Attain.Arrays

/-! Unconditional exports for CX-ATTAIN. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- (CX-ATTAIN, AUD-P4d P4) **Almost sure attainment of the arrays** (pl:4675, as pl:3462–3464 for
the full walks, G1a X4): for every problem in the tilt window (and so for the reference problem, at
`x = 0`), almost surely under the sample law every arrival at a cut `1 ≤ c ≤ m` and every
continuation at a cut `c ≤ m` is finite and attained, primary and secondary. -/
theorem ae_arraysAttained (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ArraysAttained μ t (k ^ 19) pr ω := by
  exact @ae_arraysAttained_of_inputs
    @layeredProfile_attain_moments_of_useful
    F _ hU P _ hP μ hμ

end FPPCurvature
