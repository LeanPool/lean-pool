/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Crowd.Main
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.Finw08

/-! Unconditional exports for CE-CROWD. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- k:crowd / k:sum (pl:2601–2609). -/
theorem disjoint_crossings_crowd_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU :
  UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∃ k₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s k : ℕ, k₀ ≤ k →
      (k : ℝ) ≤ ε * s → ∀ a : ℤ, ∀ h : ℝ,
      P {ω | ∃ (x y : Fin k → Vertex 1) (π : ∀ i, (latticeGraph 1).Walk (x i) (y i)),
          (∀ i, (π i).IsPath ∧ IsStripWalk a (a + s) (π i) ∧ (x i).1 = a ∧ h ≤ (x i).2 0 ∧
            ((x i).2 0 : ℝ) ≤ h + scaleW μ s t ∧ (y i).1 = a + s) ∧
          Pairwise (fun i j => Disjoint (π i).support.toFinset (π j).support.toFinset) ∧
          ∑ i, reducedCost μ t (deriv (slopeCost μ) t) ω (π i) ≤
            c * k ^ 2 * scaleR μ ((s : ℝ) / k) t} ≤
        ENNReal.ofReal (Real.exp (-(c * k ^ 2))) := by
  exact @disjoint_crossings_crowd_of_useful_of_inputs
    @crossing_positive_exponential_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
