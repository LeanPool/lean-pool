/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.

module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.OneSidedSupportTilt
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFace

/-!
# Signed direction face

The contact face `U_{ξ±}` of Section 2.1 of arXiv:1908.09040v3, viewed as quadrant directions.
-/

@[expose] public section

open Filter MeasureTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry

/-- The contact face `U_{ξ±}` of Section 2.1 of arXiv:1908.09040v3, viewed as quadrant
directions. The supporting tilt is the negative one-sided shape gradient. -/
noncomputable def signedDirectionFace
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (ξ : InteriorDirection) (right : Bool) : Set Quadrant :=
  Subtype.val '' supportFace g (oneSidedSupportTilt μ g hShape ξ right)

end LPP.GeodesicGeometry
