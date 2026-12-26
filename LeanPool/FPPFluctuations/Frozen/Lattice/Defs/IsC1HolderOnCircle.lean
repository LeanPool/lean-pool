/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights

/-! Hölder continuity of the angular gradient of a planar norm. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- `μ|_{S¹} ∈ C^{1,α}`: `μ` is differentiable away from the origin and its derivative is
`α`-Hölder on the Euclidean unit circle. For a norm (homogeneous of degree one) this is
equivalent to the `C^{1,α}` regularity of `θ ↦ μ(cos θ, sin θ)` (node D-C1). -/
def IsC1HolderOnCircle (μ : PtNorm 1) (α : ℝ) : Prop :=
  (∀ x : Pt 1, x ≠ 0 → DifferentiableAt ℝ (fun y => μ.val y) x) ∧
    ∃ C : ℝ, ∀ x y : Pt 1, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖fderiv ℝ (fun z => μ.val z) x - fderiv ℝ (fun z => μ.val z) y‖ ≤ C * ‖x - y‖ ^ α

end FPPLattice

end
