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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost

/-! The tangent functional and the reduced cost of a walk. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The tangent line `ℓ_t(v) = g(t) v₁ + p P(v)`, `P(v) = v₂ − t v₁` (pl:2245–2249), with the
slope `p` an explicit argument (the source takes `p = g'(t)`). -/
def tangentLine (μ : PtNorm 1) (t p : ℝ) (z : Vertex 1) : ℝ :=
  slopeCost μ t * z.1 + p * ((z.2 0 : ℝ) - t * z.1)

/-- The reduced cost `A(π) = T(π) − ℓ_t(z)` of a walk of displacement `z = v − u` (pl:2250). -/
def reducedCost (μ : PtNorm 1) (t p : ℝ) (ω : Config 1) {u v : Vertex 1}
    (π : (latticeGraph 1).Walk u v) : ℝ :=
  (walkCost ω π : ℝ) - tangentLine μ t p (v - u)

end FPPCurvature
