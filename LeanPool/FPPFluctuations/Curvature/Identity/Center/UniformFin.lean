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
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Uniform
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Contract.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Final.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08

/-! Unconditional exports for CG-CENTERU. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- (CG-CENTERU, AUD-P4d P1) **Paragraph pl:3805, uniform form**: as the landed `center_holdsWOP`
(CG-CENTER), but the window parameter `ζ` (`m ∈ [respLayers ζ k, 2 respLayers ζ k)`) is bound after
the thresholds `ε₀, λ₀`, which therefore do not depend on `ζ`. Consumers that fix `ζ = h₀/100`
after the test thresholds (CX-TYPA) use this form. -/
theorem center_holdsWOP_uniform (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ CD : ℝ, 0 < CD ∧
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂, ∀ i₀ y₀ : ℤ,
      3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ ≤ (i₀ * (k ^ 19) : ℝ) →
      (i₀ * (k ^ 19) : ℝ) ≤ m * (k ^ 19) - 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ →
      |(y₀ : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 →
      P {ω | shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
      ℝ))) c₁ uStar ε Cε lam i₀
            ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z ∧
          ¬ ∀ (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
          w)),
            |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 → IsLayeredWalk ((k ^ 19)) 0 m π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
            w')),
              IsLayeredWalk ((k ^ 19)) 0 m π' →
                (walkCost ω π : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w - y) ≤
                  (walkCost ω π' : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w' - y)
                  +
                    B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t) →
            ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
            let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
            let o := cutSite ((k ^ 19)) i₀ y₀
            |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
            ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
              let OnSide := fun m' : ℕ => m' ≤ π.length ∧ 0 ≤ σ * ((m' : ℤ) - m₀) ∧
                (σ * ((π.getVert m').1 - (π.getVert m₀).1) : ℝ) ≤ B * r
              (∀ m', OnSide m' → |scaledY μ t o r (π.getVert m')| ≤ C) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → m' ≤ m'' →
                |segmentReduced μ t ω π m' m''| ≤ C * scaleR μ r t) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert m'') - scaledU o r (π.getVert m')| ≤ v →
                  |scaledY μ t o r (π.getVert m'') - scaledY μ t o r (π.getVert m')| ≤
                    C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))} ≤
        ENNReal.ofReal (CD * ((k : ℝ) ^ 20) ^ (-D)) := by
  exact @center_holdsWOP_uniform_of_inputs
    @joinedTests_of_shellZ_le
    @displacement_iterate
    @compact_and_short_of_shellZ_le
    @scaleR_envelopeB_rough_of_useful
    @scaleR_growth
    @profileE_profileK_bounds_of_useful
    @whole_unprimed_holdsWOP
    @respTilt_slope_scales_of_useful
    F _ hU P _ hP μ hμ

end FPPCurvature
