/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Holder
import LeanPool.FPPFluctuations.Curvature.Brownian.Shape.Finw12

/-! Conditional assembly of the planar shape theorem (pl:127–147). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

namespace FPPCurvature.Provider

/-- **A-P3** (`main:shape`). -/
theorem contDiff_two_slopeCost_of_useful_of_inputs
    (h_slopeCost_contDiff_two_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ContDiff ℝ 2 (slopeCost μ) ∧
        (∀ t : ℝ, |t| ≤ 1 →
          iteratedDeriv 2 (slopeCost μ) t = 1 / dualCurv μ (deriv (slopeCost μ) t)) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          (∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 (slopeCost μ) t ∧
            iteratedDeriv 2 (slopeCost μ) t ≤ C) ∧
          ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ (iteratedDeriv 2 (slopeCost μ)) (Set.Icc (-1) 1))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ContDiff ℝ 2 (slopeCost μ) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 (slopeCost μ) t ∧ iteratedDeriv 2 (slopeCost μ) t ≤
        C) ∧
      ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ (iteratedDeriv 2 (slopeCost μ)) (Set.Icc (-1) 1) := by
  obtain ⟨hg, _, hbounds⟩ :=
    h_slopeCost_contDiff_two_of_useful F ⟨hexp, huse₀, huse⟩ P hP μ hμ
  exact ⟨hg, hbounds⟩

/-- **A-P3** (`main:shape`). -/
theorem contDiff_two_slopeCost_of_useful (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ContDiff ℝ 2 (slopeCost μ) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 (slopeCost μ) t ∧ iteratedDeriv 2 (slopeCost μ) t ≤
        C) ∧
      ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ (iteratedDeriv 2 (slopeCost μ)) (Set.Icc (-1) 1) := by
  exact contDiff_two_slopeCost_of_useful_of_inputs slopeCost_contDiff_two_of_useful F hexp huse₀
    huse P hP μ hμ

end FPPCurvature.Provider
