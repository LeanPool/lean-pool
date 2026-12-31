/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Count.Mean
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Strict.Comparison

/-! Strict comparison and minimum-weight gaps for useful laws (pl:275–282). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
  FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- `b:strict`, `b:strictest` (pl:275–282). -/
theorem exists_strictComparison_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) :
    ∃ v : ℝ≥0, minWeight F < v ∧ 0 < F (Ici v) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ μ μp : PtNorm 1, IsTimeConstant P μ → IsTimeConstant (P.map (bumpConfig v)) μp →
          ∀ a b : ℝ, μ.val (pt2 a b) + c * ‖pt2 a b‖ ≤ μp.val (pt2 a b) ∧
            (minWeight F : ℝ) * (|a| + |b|) + c * ‖pt2 a b‖ ≤ μ.val (pt2 a b) := by
  exact exists_strictComparison_of_useful_of_inputs exists_lintegral_heavyCount_geodesic_ge F hU

/-- `b:strictest`, second inequality in the gap form of the landed `exists_gap_of_atom_lt_half`. -/
theorem exists_gap_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b) := by
  exact exists_gap_of_useful_of_inputs exists_lintegral_heavyCount_geodesic_ge F hU

/-- The gap at every slope (form of the landed `minWeight_mul_lt_slopeCost_of_atom_lt_half`). -/
theorem minWeight_mul_lt_timeConstant_pt2_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) :
    (minWeight F : ℝ) * (1 + |t₀|) < μ.val (pt2 1 t₀) := by
  exact minWeight_mul_lt_timeConstant_pt2_of_useful_of_inputs
    exists_lintegral_heavyCount_geodesic_ge F hU P hP μ hμ t₀

end FPPCurvature
