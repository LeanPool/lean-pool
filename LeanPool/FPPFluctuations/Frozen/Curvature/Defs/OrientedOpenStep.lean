/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Logic.Relation
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.OpenGraph
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights

/-! Frozen definition of the planar campaign (author-approved with the planar roots, D-24). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance

/-- One open oriented step of bond percolation on `ℤ²`: `y = x + e₁` or `y = x + e₂`, along an
open edge (an edge of `S`). -/
def orientedOpenStep (S : Set (Edge 1)) (x y : Vertex 1) : Prop :=
  (y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1)) ∧ (openGraph 1 S).Adj x y

end FPPCurvature

end
