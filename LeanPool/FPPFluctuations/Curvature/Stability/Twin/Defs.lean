/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs

/-! The event of two edge-disjoint crossings confined together (pl:2933–2943). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- Two low-cost strip crossings sharing no edge, with close visits in every column. -/
@[expose] def twinEvent (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (m γ : ℝ) : Set (Config 1) :=
  {ω | ∃ (x y x' y' : Vertex 1) (π : (latticeGraph 1).Walk x y) (π' : (latticeGraph 1).Walk x' y'),
    IsStripWalk a (a + n) π ∧ IsStripWalk a (a + n) π' ∧
    x.1 = a ∧ y.1 = a + n ∧ x'.1 = a ∧ y'.1 = a + n ∧
    |lineOffset t h x| ≤ m ^ γ * scaleW μ n t ∧ |lineOffset t h y| ≤ m ^ γ * scaleW μ n t ∧
    |lineOffset t h x'| ≤ m ^ γ * scaleW μ n t ∧ |lineOffset t h y'| ≤ m ^ γ * scaleW μ n t ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ m ^ γ * scaleR μ n t ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω π' ≤ m ^ γ * scaleR μ n t ∧
    (∀ e ∈ π.edges, e ∉ π'.edges) ∧
    ∀ z ∈ π.support ++ π'.support, ∀ z' ∈ π.support ++ π'.support, z.1 = z'.1 →
      |((z.2 0 - z'.2 0 : ℤ) : ℝ)| ≤ scaleW μ n t / m ^ 2}

end FPPCurvature
