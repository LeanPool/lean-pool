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

/-- A ray is directed into `A` if all of its forward normalized limit
points belong to `A`. -/
def IsDirectedInto (γ : ℕ → Lattice) (A : Set Quadrant) : Prop :=
  ∀ η : ℝ × ℝ,
    MapClusterPt η atTop
      (fun n : ℕ => (((γ n).1 : ℝ) / (n : ℝ), ((γ n).2 : ℝ) / (n : ℝ))) →
    η ∈ quadrantInclusion '' A

end LPP.GeodesicGeometry
