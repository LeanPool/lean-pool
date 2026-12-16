/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Moment.Finw09
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Main
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CK-TOTAL. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- o:total (pl:4028–4031): uniformly over the prices, `E|ℰ|^j ≤ C_{j,ε} n^ε`; `P* = (log n)^{A₀}`,
`R* = 2 n^{1 − lam₁ + υ}` (o:scale, pl:4004–4006); problems on `N = (i₁ − i₀)L ≤ 3 n^{1.01}`
with deterministic prices and almost surely finite infima. -/
theorem encounterSet_moment_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (hlam₁ : 0 < lam₁) (hlam₁' : lam₁ < 1 /
    20)
    (hυ : 0 < υ) (hυ' : υ < lam₁ / 2) (hA₀ : 1 ≤ A₀) :
    ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∫⁻ ω, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
          ℝ≥0∞) ^ j ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ ε) := by
  exact @encounterSet_moment_le_of_useful_of_inputs
    @scaleR_growth
    @intervalZ_tail_and_freq
    @layerEnds_holdsWOP
    @compact_and_short_of_shellZ_le
    @center_of_shellZ_le
    @approach_moment_of_useful
    F _ hU P _ hP μ hμ lam₁ υ A₀ hlam₁ hlam₁' hυ hυ' hA₀

/-- o:rare (pl:4039–4043): for an event `B` of probability at most `C_B n^{−b}`,
`E[|ℰ| 1_B] ≤ C n^{−b/4}`. -/
theorem setLIntegral_encounterSet_card_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (hlam₁ : 0 < lam₁) (hlam₁' : lam₁ < 1 /
    20)
    (hυ : 0 < υ) (hυ' : υ < lam₁ / 2) (hA₀ : 1 ≤ A₀) :
    ∀ b : ℝ, 0 < b → ∀ CB : ℝ, 0 < CB → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∀ B : Set (Config 1), P B ≤ ENNReal.ofReal (CB * ((k ^ 20 : ℕ) : ℝ) ^ (-b)) →
      ∫⁻ ω in B, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
          ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-(b / 4))) := by
  exact @setLIntegral_encounterSet_card_le_of_useful_of_inputs
    @scaleR_growth
    @intervalZ_tail_and_freq
    @layerEnds_holdsWOP
    @compact_and_short_of_shellZ_le
    @center_of_shellZ_le
    @approach_moment_of_useful
    F _ hU P _ hP μ hμ lam₁ υ A₀ hlam₁ hlam₁' hυ hυ' hA₀

end FPPCurvature
