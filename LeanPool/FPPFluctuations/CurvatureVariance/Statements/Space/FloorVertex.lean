/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Probability.Moments.Variance
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Vertex
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Pt

/-!
# `CurvatureVariance.floorVertex`

One of the definitions in which the statements of this library are written: the main theorem
`CurvatureVariance.lintegral_exp_passageTime_le` (Theorem `thm:main`), its corollary
`CurvatureVariance.evariance_passageTime_floorVertex_le_uniform`, the theorem at one direction
`CurvatureVariance.evariance_passageTime_floorVertex_le`, the results the paper cites and their
companions. Each statement and each definition is in a file of its own, and depends only on Mathlib
and on these definitions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace CurvatureVariance

/-- The coordinatewise floor `⌊x⌋ ∈ ℤ^d` of a point `x ∈ ℝ^d`, taken in the original lattice
coordinates: the target `⌊nξ⌋` of the variance bounds
`CurvatureVariance.evariance_passageTime_floorVertex_le_uniform` and
`CurvatureVariance.evariance_passageTime_floorVertex_le`. -/
noncomputable def floorVertex {m : ℕ} (x : Pt m) : Vertex m :=
  (⌊x.ofLp.1⌋, fun j => ⌊x.ofLp.2 j⌋)

end CurvatureVariance
