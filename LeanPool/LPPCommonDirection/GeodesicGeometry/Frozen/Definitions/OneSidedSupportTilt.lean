/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.

module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportTilt
public import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeCoordinateTilts
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions

/-!
# One sided support tilt

The negative one-sided gradient at an interior direction, as a supporting tilt.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry

/-- The negative one-sided gradient at an interior direction, as a supporting
tilt. The sign is right for `true` and left for `false`. -/
noncomputable def oneSidedSupportTilt
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (ξ : InteriorDirection) (right : Bool) : SupportTilt g := by
  let a : ℝ := (ξ.val.1 : ℝ)
  let U₁ : ℝ → ℝ := fun t => quadrantExtension g (a + t, 1 - a)
  let U₂ : ℝ → ℝ := fun t => quadrantExtension g (a, 1 - a + t)
  have hSupport := coordinate_extreme_tilts_support_and_order g hShape.2.2.1 hShape.2.1 ξ
  cases right
  · exact ⟨(-derivWithin U₁ (Iio 0) 0, -derivWithin U₂ (Ioi 0) 0), ⟨ξ, hSupport.1⟩⟩
  · exact ⟨(-derivWithin U₁ (Ioi 0) 0, -derivWithin U₂ (Iio 0) 0), ⟨ξ, hSupport.2.1⟩⟩

end LPP.GeodesicGeometry
