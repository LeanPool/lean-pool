/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.

module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteTiltCoordinate
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.PastVariables
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessEnvironment
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessShift
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Recovery
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RightmostCocyclePath
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFacesUnion
public import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeCoordinateTilts
public import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.AbsoluteMomentShape
public import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.Quadrant
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Analysis.ClosedUnitDirections
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.GeodesicSegments
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Coalescence
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.UpRightRay
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.WeightMoments
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ClusterPt

/-! The directed geodesic geometry in Appendix Theorem A.4 of arXiv:1908.09040v3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry

/-- The future variables of Theorem A.1(b). These are the weights at roots
in `I` and both signed fields at every interior direction and every pair
with a root in `I` and a target northeast of that root. -/
def directionalFutureVariables (I : Set Lattice)
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (s : ProcessSample) :
    Sum {x : Lattice // x ∈ I}
      ({p : Lattice × Lattice // p.1 ∈ I ∧ p.1 ≤ p.2} × InteriorDirection × Bool) → ℝ
  | .inl x => processEnvironment s x.val
  | .inr (p, ξ, right) => B ξ right p.val.1 p.val.2 s

end LPP.GeodesicGeometry
