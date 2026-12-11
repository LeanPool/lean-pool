/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SignedCocyclePath
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField

/-!
# Selected cocycle geodesic

The path `φ^{B,u,e_i}` from `eq:tiebreak-t`, following the smaller outgoing field increment.
`tieEast = false/true` chooses north/east at ties.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- The path `φ^{B,u,e_i}` from `eq:tiebreak-t`, following the smaller
outgoing field increment. `tieEast = false/true` chooses north/east at ties.
The definition applies to any field; the paper uses recovering cocycles. -/
noncomputable def selectedCocycleGeodesic (B : LatticeField) (tieEast : Bool)
    (u : Lattice) : ℕ → Lattice :=
  GeodesicGeometry.signedCocyclePath B tieEast u

end LPP.NoThreeGeodesics
