/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Identity.Short.Split
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Finw08

/-! Unconditional exports for CG-SHORT. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- (CG-SHORT) Paragraph pl:3738: the bounds of l:compact (2) and l:short for a walk split at a cut
with a displacement `0 ≤ e ≤ d` between its two pieces, the pieces in two fields (original or
modified), with `Z` bounding `Z_r` of both fields. -/
theorem compact_split_of_shellZ_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω₁ ω₂ : Config 1) (Z :
      ℝ), 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω₁ ≤
        ENNReal.ofReal Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω₂ ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ (a c b : ℤ) (x z : Vertex 1) (y₁ e : ℤ), 0 ≤ e → e ≤ respShift μ k t →
      ∀ (π₁ : (latticeGraph 1).Walk x (cutSite ((k ^ 19)) c y₁))
        (π₂ : (latticeGraph 1).Walk (cutSite ((k ^ 19)) c (y₁ - e)) z),
        IsLayeredWalk ((k ^ 19)) a c π₁ → IsLayeredWalk ((k ^ 19)) c b π₂ → InSq x → InSq z →
        -(Cst * scaleR μ r t) ≤
            reducedCost μ t (deriv (slopeCost μ) t) ω₁ π₁ + reducedCost μ t (deriv (slopeCost μ) t)
            ω₂ π₂ ∧
        (reducedCost μ t (deriv (slopeCost μ) t) ω₁ π₁ + reducedCost μ t (deriv (slopeCost μ) t) ω₂
        π₂ ≤
            B * scaleR μ r t →
          (∀ v ∈ π₁.support, |scaledY μ t o r v| ≤ Cst) ∧ (∀ v ∈ π₂.support, |scaledY μ t o r v| ≤
          Cst) ∧
          |reducedCost μ t (deriv (slopeCost μ) t) ω₁ π₁| ≤ Cst * scaleR μ r t ∧
          |reducedCost μ t (deriv (slopeCost μ) t) ω₂ π₂| ≤ Cst * scaleR μ r t) := by
  exact @compact_split_of_shellZ_le_of_inputs
    @scaleR_growth
    @joinedTests_of_shellZ_le
    F _ hU P _ hP μ hμ

end FPPCurvature
