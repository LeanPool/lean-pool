/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.

module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.OneSidedSupportTilt
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFacesUnion

/-!
# Direction face interval

The two-face union `U_ξ = [ξ̲, ξ̄]` of Section 2.1 of arXiv:1908.09040v3, the set of directions
used in Theorem A.4(e).
-/

@[expose] public section

open Filter MeasureTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry

/-- The two-face union `U_ξ = [ξ̲, ξ̄]` of Section 2.1 of arXiv:1908.09040v3, the set of
directions used in Theorem A.4(e). It is defined without any differentiability assumption. -/
noncomputable def directionFaceInterval
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (ξ : InteriorDirection) : Set InteriorDirection :=
  supportFacesUnion g
    (oneSidedSupportTilt μ g hShape ξ false) (oneSidedSupportTilt μ g hShape ξ true)

end LPP.GeodesicGeometry
