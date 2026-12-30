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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
import LeanPool.FPPFluctuations.Curvature.Brownian.Curve.Curvature
import LeanPool.FPPFluctuations.Curvature.Brownian.Shape.Finw12

/-! Conditional assembly of the planar curvature theorem (pl:3316–3324). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

namespace FPPCurvature.Provider

/-- The first coordinate of the slope vector is one, so its norm is positive. -/
private theorem curve_slopeCost_pos (μ : PtNorm 1) (t : ℝ) : 0 < slopeCost μ t := by
  apply lt_of_le_of_ne (apply_nonneg μ.val _)
  intro h
  have hz := congrArg (fun p : Pt 1 => (WithLp.ofLp p).1) (μ.property _ h.symm)
  exact one_ne_zero hz

/-- **A-P4** (the curvature sentence of `th:main`): in the chart `t ↦ (1, t) / g(t)`, `|t| ≤ 1`,
which
covers the boundary of the limit shape up to the symmetries of the square, the curvature
`(x'y'' - y'x'') / (x'² + y'²)^{3/2}` is bounded below by a positive constant and Hölder
  continuous. -/
theorem curvature_limitShape_pos_holder_of_useful_of_inputs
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
    let x : ℝ → ℝ := fun t => 1 / slopeCost μ t
    let y : ℝ → ℝ := fun t => t / slopeCost μ t
    let κ : ℝ → ℝ := fun t =>
      (deriv x t * iteratedDeriv 2 y t - deriv y t * iteratedDeriv 2 x t) /
        ((deriv x t) ^ 2 + (deriv y t) ^ 2) ^ ((3 : ℝ) / 2)
    ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
    ∃ c : ℝ, 0 < c ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, c ≤ κ t) ∧
      ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ κ (Set.Icc (-1) 1) := by
  obtain ⟨hg, _, c, _, hc, _, hbounds, γ, K, hγ, hholder⟩ :=
    h_slopeCost_contDiff_two_of_useful F ⟨hexp, huse₀, huse⟩ P hP μ hμ
  exact curve_curvature_pos_holder hg (curve_slopeCost_pos μ) hc
    (fun t ht => (hbounds t (abs_le.mpr ht)).1) hγ hholder

/-- **A-P4** (the curvature sentence of `th:main`): in the chart `t ↦ (1, t) / g(t)`, `|t| ≤ 1`,
which
covers the boundary of the limit shape up to the symmetries of the square, the curvature
`(x'y'' - y'x'') / (x'² + y'²)^{3/2}` is bounded below by a positive constant and Hölder
  continuous. -/
theorem curvature_limitShape_pos_holder_of_useful (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    let x : ℝ → ℝ := fun t => 1 / slopeCost μ t
    let y : ℝ → ℝ := fun t => t / slopeCost μ t
    let κ : ℝ → ℝ := fun t =>
      (deriv x t * iteratedDeriv 2 y t - deriv y t * iteratedDeriv 2 x t) /
        ((deriv x t) ^ 2 + (deriv y t) ^ 2) ^ ((3 : ℝ) / 2)
    ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
    ∃ c : ℝ, 0 < c ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, c ≤ κ t) ∧
      ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ κ (Set.Icc (-1) 1) := by
  exact curvature_limitShape_pos_holder_of_useful_of_inputs slopeCost_contDiff_two_of_useful F hexp
    huse₀ huse P hP μ hμ

end FPPCurvature.Provider
