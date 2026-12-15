/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Main
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Regular radii for the resampling construction. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

open Classical in
/-- For each prescribed positive fraction, one can choose regularity constants so that, except
with probability at most `C n^{−20}`, at every fine location the fraction of irregular radii
is at most the prescribed fraction (pl:4147–4170). -/
theorem regular_radii_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁)
    (hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (hυ' : υ < lam₁ / 2)
    (hA₀ : 1 ≤ A₀) (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ : ℝ) (hD₀ : 1 ≤ D₀) :
    ∀ δ₁ : ℝ, 0 < δ₁ →
    ∃ α Creg D CD : ℝ, 0 < α ∧ 0 < Creg ∧ 10 * ((T₀ : ℝ) + 2) < D ∧ 10 * Creg < D ∧
      10 * (D₀ + 2) < D ∧ 0 < CD ∧
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      P {ω | ∃ ij ∈ (Finset.Icc i₀ i₁) ×ˢ (Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ)
      ^ 3)),
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((ij.1 - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - ij.1) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        |ij.2 * (⌊scaleW μ (k ^ 19 : ℕ) t⌋₊ : ℤ)| ≤ ((k ^ 20 : ℕ) : ℤ) ^ 3 ∧
        δ₁ * ((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card : ℝ) <
          (((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).filter fun j : ℕ =>
            ¬ IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
              (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) ij.1
              (ij.2 * ⌊scaleW μ (k ^ 19 : ℕ) t⌋₊) ω).card : ℝ)} ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-20 : ℝ)) := by
  exact @regular_radii_of_useful_of_inputs
    @intervalZ_tail_and_freq
    @compact_and_short_of_shellZ_le
    @layerEnds_holdsWOP
    @center_of_shellZ_le
    @scaleR_growth
    F _ hU P _ hP μ hμ lam₁ lam₂ υ A₀ hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀ D₀ hD₀

end FPPCurvature
