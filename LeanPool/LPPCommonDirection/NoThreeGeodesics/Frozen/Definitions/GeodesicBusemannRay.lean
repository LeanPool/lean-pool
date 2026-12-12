/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemannDomain

/-!
# Geodesic Busemann ray

Semi-infinite geodesics that escape in both coordinates, the ray domain for `A_π` in `eq:Api`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- Semi-infinite geodesics that escape in both coordinates, the ray
domain for `A_π` in `eq:Api`. -/
abbrev GeodesicBusemannRay (ω : WeightEnvironment) :=
  {π : ℕ → Lattice // π ∈ geodesicBusemannDomain ω}

end LPP.NoThreeGeodesics
