/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.

module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.OneSidedSupportTilt
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFacesUnion
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Analysis.ClosedUnitDirections

/-!
# Direction support faces

The direction-support set `U_ξ` of Section 2.1 of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry

/-- The direction-support set `U_ξ` of Section 2.1 of arXiv:1908.09040v3.
At an interior direction it is the union of the two one-sided support faces.
At an axis direction it is the singleton consisting of that direction.
This is the set used in Theorem A.4(a) and (d). -/
noncomputable def directionSupportFaces
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (ξ : {q : Quadrant // q ∈ closedUnitDirections}) : Set Quadrant := by
  classical
  exact if h : 0 < ξ.val.1 ∧ 0 < ξ.val.2 then
    let η : InteriorDirection := ⟨ξ.val, ⟨h.1, h.2, ξ.property⟩⟩
    Subtype.val '' supportFacesUnion g
      (oneSidedSupportTilt μ g hShape η false)
      (oneSidedSupportTilt μ g hShape η true)
  else {ξ.val}

end LPP.GeodesicGeometry
