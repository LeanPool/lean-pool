/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsSemiInfiniteGeodesic
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment

/-!
# Semi infinite geodesics

`𝒢_u(ω)`, Section 2.1: all ordinary semi-infinite geodesics from `u`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `𝒢_u(ω)`, Section 2.1: all ordinary semi-infinite geodesics from `u`.
Membership allows every choice among maximizing paths, including ties. -/
def semiInfiniteGeodesics (ω : WeightEnvironment) (u : Lattice) : Set (ℕ → Lattice) :=
  {π | GeodesicGeometry.IsSemiInfiniteGeodesic ω u π}

/-- Notation for the semi-infinite geodesics rooted at a site. -/
scoped notation "𝒢[" ω "," u "]" => semiInfiniteGeodesics ω u

end LPP.NoThreeGeodesics
