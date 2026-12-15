/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Repair.Tail
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Strip.Finw08

/-! Unconditional exports for CJ-REPAIR. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- h:repair / h:pinned (pl:3058–3062), for cuts at distance `s ≤ A N_*`, `N_* = 4 n^{1.01}`
(map-G1 D11: G1 uses `A = 16`); the bound does not depend on the tangent. For `k ≥ 2` (so
`L = k¹⁹ ≥ 2` and every layer has an interior column) the layered cost is finite for every
configuration; the deviation is compared in `ℝ≥0∞`, before any `toReal`. -/
theorem layeredTime_sub_passageTime_le_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ i j : ℤ, i < j →
      ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19 ≤ A * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
      ∀ y w : ℤ, |((w - y : ℤ) : ℝ)| ≤ 2 * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) →
        (∀ ω, layeredTime (k ^ 19) i j ω y w < ⊤) ∧
        (∀ ω, ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) ≤
          layeredTime (k ^ 19) i j ω y w) ∧
        P {ω | ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) +
              ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)) <
            layeredTime (k ^ 19) i j ω y w} ≤
          ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20) ^ θ))) := by
  exact @layeredTime_sub_passageTime_le_of_useful_of_inputs
    @strictConvex_timeConstant_of_useful
    @measure_stripTime_sub_passageTime_stretched_of_useful
    F _ hU P _ hP μ hμ A hA

end FPPCurvature
