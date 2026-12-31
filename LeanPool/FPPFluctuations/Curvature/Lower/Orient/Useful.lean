/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Lower.Orient.Growing
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful

/-! # The forward direction event under a useful law. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology
open SimpleGraph

/-- `s:orientlem` with `s:radius` (pl:1362–1392), growing choice `m = firstMove n`
(`s:firstm`, pl:1355–1357): on an event `G` of overwhelming probability, for starts in
`[−C₀ n, C₀ n]` (pl:1348). -/
theorem exists_forwardAt_goodEvent_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K : ℕ) (A : ℝ) (hA : 0 < A) (κ C₀ : ℝ) (hκ : 0 < κ) (hC₀ : 0 < C₀) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧ ∀ a : ℝ, 0 < a →
      ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
      ∀ p : ℝ, |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      ∀ ψ : ℤ → ℝ, (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      ∀ ω ∈ G, ∀ (k y : ℤ), |(k : ℝ)| ≤ C₀ * n →
      ∀ (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
        PowNearTerminal n ω (fun a => -p * a + ψ a) k y γ 3 →
        ∀ j : ℕ, j ≤ γ.length →
          PowRegularFrom μ n (γ.getVert j) K A a ((firstMove n : ℝ) / 100) ω →
          ForwardAt γ j (firstMove n) β := by
  exact exists_forwardAt_goodEvent_of_useful_of_inputs secondDiff_le_rpow_and_isC1HolderOnCircle
    F hU P hP μ hμ K A hA κ C₀ hκ hC₀

end FPPCurvature
