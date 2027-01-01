/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
public import Mathlib.Basic.Sign.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Tube.Main
import LeanPool.FPPFluctuations.Curvature.Upper.Theorem.Useful

/-! # Geodesic confinement under a useful law. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- (u:tube): with probability at least `3/4` every geodesic to `(n,[nt])` has all its visits
between the faces `l = 0`, `l = n + σ[nt]` in `|j − t l/Λ| ≤ C₀ w`, `w = scWidth μ n t B(n,t)`,
`σ = 0` if `|p| ≤ 7m/8`, else `sign t`. -/
theorem upper_tube (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 3) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      ∀ σ : ℤ, ((σ = 0 ∧ |upperSecant μ ρ 1 n t| ≤ 7 / 8 * μ.val (pt2 0 1)) ∨
          (7 / 8 * μ.val (pt2 0 1) < |upperSecant μ ρ 1 n t| ∧ (σ : ℝ) = SignType.sign t)) →
      (3 / 4 : ℝ≥0∞) ≤ P {ω | ∀ (γ : (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) * t)))),
        γ.IsPath → (walkCost ω γ : ℝ≥0∞) = (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ≥0∞) →
        ∀ q ∈ γ.support, 0 ≤ corColumn σ q →
          corColumn σ q ≤ n + σ * round ((n : ℝ) * t) →
          |(q.2 0 : ℝ) - t * corColumn σ q / (1 + σ * t)| ≤ C₀ * upperWidth μ ρ 1 n t} := by
  exact upper_tube_of_inputs exists_upperTailProfile_of_useful
    measure_abs_passageTime_round_sub_gt_le_envelopeB
    F hF P hP μ hμ ρ hρ hρ'

end FPPCurvature
