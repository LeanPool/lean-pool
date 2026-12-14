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
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LeanPool.FPPFluctuations.Curvature.Approach.Many.Main
import LeanPool.FPPFluctuations.Curvature.Approach.Moment.Finw09
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Child
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Finw11
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Finw09
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Finw08
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Finw09

/-! The expected count of encounters with many failed radii. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

open Classical in
/-- o:many (pl:4032–4036): given `δ > 0` there are `σ, c₁ > 0` with
`E #{o ∈ ℰ : more than δ|𝒟| radii fail at o} ≤ C n^{−c₁}`; `𝒟 = 𝒟(lam₁, lam₂)` of (l:radii, pl:3644)
is G1a's `radiiExps` (exponents `j`, `r = 2^j L`). -/
theorem encounter_many_fail_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁
    < lam₂)
    (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (hυ' : υ < lam₁ / 2) (hA₀ : 1 ≤ A₀)
    (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ τ : ℝ) (hD₀ : 1 ≤ D₀) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    ∀ δ : ℝ, 0 < δ → ∃ σ c₁ C : ℝ, 0 < σ ∧ 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∫⁻ ω, (((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).filter
          fun ij => δ * ((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card : ℝ) <
            (((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).filter fun j : ℕ =>
              ¬ RadiusPasses μ t (k ^ 19) i₀ i₁ f g σ D₀ τ T₀ (2 ^ j)
                (cutSite (k ^ 19) ij.1 (ij.2 * ⌊scaleW μ (k ^ 19 : ℕ) t⌋₊)) ω).card : ℝ)).card :
        ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-c₁)) := by
  exact encounter_many_fail_le_of_useful_of_inputs
    (h_regular_radii_of_useful := @regular_radii_of_useful)
    (h_condOutside_approach_ge_half_of_regularRadius :=
    @condOutside_approach_ge_half_of_regularRadius)
    (h_approach_moment_of_useful := @approach_moment_of_useful)
    (h_condOutside_crossingFail_le_of_useful := @condOutside_crossingFail_le_of_useful)
    (h_child_of_regularRadius := @child_of_regularRadius)
    (h_setLIntegral_encounterSet_card_le_of_useful := @setLIntegral_encounterSet_card_le_of_useful)
    F hU P hP μ hμ lam₁ lam₂ υ A₀ hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀ D₀ τ hD₀ hτ hτ'

end FPPCurvature
