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
public import LeanPool.FPPFluctuations.Curvature.Stability.Net.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Mass.Finw09
import LeanPool.FPPFluctuations.Curvature.Stability.Net.Ind
import LeanPool.FPPFluctuations.Curvature.Stability.Net.Net
import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Finw09

/-! The visit net and independent-strip estimates, pl:2885–2931. -/

public section

namespace FPPCurvature

open MeasureTheory CurvatureVariance
open scoped NNReal ENNReal

/-- The middle-column visits in one strip admit a bounded interval cover with high probability. -/
theorem visitSet_net_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (D : ℝ) (hD : 1 ≤ D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ r : ℝ, 0 < r → ∃ n₀ : ℕ, ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (a : ℤ) (h : ℝ),
      ENNReal.ofReal (1 - δ) ≤ P {ω | ∃ cs : Finset ℤ, cs.card ≤ K₀ ∧
        ∀ y ∈ visitSet μ t h a n D lam ω, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ r * scaleW μ n t}
          := by
  exact visitSet_net_of_useful_of_inputs
    profile_compact_of_useful
    crossing_coverMass_moment_of_useful
    separate_of_useful
    F hU P hP μ hμ D hD δ hδ

/-- Close middle-column visits in two independent strips have small probability. -/
theorem visitSet_independent_far_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (D : ℝ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ n₀ : ℕ, ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (a : ℤ) (h : ℝ),
      (P.prod P) {z | ∃ y₁ ∈ visitSet μ t h a n D lam z.1, ∃ y₂ ∈ visitSet μ t h a n D lam z.2,
        |((y₁ - y₂ : ℤ) : ℝ)| ≤ r * scaleW μ n t} ≤ ENNReal.ofReal ε := by
  exact visitSet_independent_far_of_useful_of_inputs
    profile_compact_of_useful
    crossing_coverMass_moment_of_useful
    separate_of_useful
    F hU P hP μ hμ D hD ε hε

end FPPCurvature
