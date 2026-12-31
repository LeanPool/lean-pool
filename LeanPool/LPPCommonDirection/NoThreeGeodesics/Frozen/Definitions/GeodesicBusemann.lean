/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.RealGeodesicCocycles
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemannRay
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemannEnvironment

/-!
# Geodesic Busemann

The field `A_π(x,y)` of `eq:Api`, defined for geodesics that escape in both coordinates on an
event of probability one.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory LPPStatements LPP.Busemann

namespace LPP.NoThreeGeodesics

/-- The field `A_π(x,y)` of `eq:Api`, defined for geodesics that escape
in both coordinates on an event of probability one. Its orientation is `L_x - L_y`.
The construction assumes an absolute moment of order greater than two;
Theorem 3.5(g) relates it to the direction-indexed process and `eq:sandwich`. -/
noncomputable def geodesicBusemann (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (ω : GeodesicBusemannEnvironment μ hμ hmoment)
    (π : GeodesicBusemannRay ω.val) : LatticeField := by
  -- Choose the event where the passage-difference field exists uniquely.
  have hEvent := Classical.choose_spec
    (exists_full_event_unique_real_geodesic_cocycle μ hμ hmoment)
  -- Apply unique existence to this environment and coordinate-escaping geodesic.
  have hUnique := hEvent.2.2 ω.val ω.property (π.val 0) π.val π.property.1.1 π.property.1.2.1
    π.property.1.2.2 π.property.2.1 π.property.2.2
  exact Classical.choose hUnique.exists

end LPP.NoThreeGeodesics
