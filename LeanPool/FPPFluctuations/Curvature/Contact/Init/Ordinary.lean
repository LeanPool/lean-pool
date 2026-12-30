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
public import LeanPool.FPPFluctuations.Lattice.CorSavings.Cover
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Contact.Tilt.Heavy

/-! Useful laws supply the ordinary path event for the initial rate bound. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem corSavings_exists_ordinary_paths_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (v : ℝ≥0) (θ C : ℝ) (N : ℕ), minWeight F < v ∧ 0 < θ ∧ 0 < C ∧ 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ w : Vertex 1, (n : ℝ) / 4 ≤ ‖point w‖ → ‖point w‖ ≤ 4 * n →
        (2 : ℝ≥0∞)⁻¹ ≤
          P (corSavingsPaths w v (C * n) (θ * n) (μ.val (point w) +
              (n : ℝ) ^ (3 / 5 : ℝ)) univ) := by
  obtain ⟨v, hv, _, C₀, c₂, hC₀, hc₂, N₀, hgeodesic⟩ := exists_heavy_geodesic_of_useful F hU
  refine ⟨v, c₂, C₀, max N₀ 1, hv, hc₂, hC₀, le_max_right _ _, ?_⟩
  intro n hn w hw₁ hw₂
  refine (hgeodesic P hP μ hμ n ((le_max_left _ _).trans hn) w hw₁ hw₂).trans (measure_mono ?_)
  rintro ω ⟨γ, hγ, _, hlength, hheavy, hcost⟩
  exact ⟨γ, hγ, hlength, hheavy, hcost, fun _ _ => mem_univ _⟩

end FPPCurvature
