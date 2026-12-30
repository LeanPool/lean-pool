/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemannRay
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemannEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemann

/-!
# Geodesic Busemann along

The field `A_π` from `eq:Api`, written `A[ω, π]` for an environment and a geodesic in the
domains of `geodesicBusemann`.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory LPPStatements

namespace LPP.NoThreeGeodesics

/-- The field `A_π` from `eq:Api`, written `A[ω, π]` for an environment
and a geodesic in the domains of `geodesicBusemann`. -/
noncomputable abbrev geodesicBusemannAlong {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {hμ : NotAPointMass μ} {hmoment : HasAbsoluteMomentAbove μ 2}
    (ω : GeodesicBusemannEnvironment μ hμ hmoment) (π : GeodesicBusemannRay ω.val) :
    LatticeField :=
  geodesicBusemann μ hμ hmoment ω π

/-- Notation for the Busemann field along a geodesic. -/
scoped notation "A[" ω "," π "]" => geodesicBusemannAlong ω π

end LPP.NoThreeGeodesics
