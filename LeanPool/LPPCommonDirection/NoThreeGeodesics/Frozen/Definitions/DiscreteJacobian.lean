/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth

/-!
# Discrete jacobian

`J_z(B₁,B₂,B₃)`, equation `eq:J`: the ordered product of incoming-edge differences.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `J_z(B₁,B₂,B₃)`, equation `eq:J`: the ordered product of incoming-edge differences. -/
def discreteJacobian (B₁ B₂ B₃ : LatticeField) (z : Lattice) : ℝ :=
  (B₁ (z - e₁) z - B₂ (z - e₁) z) *
    (B₃ (z - e₂) z - B₂ (z - e₂) z)

/-- Notation for the discrete Jacobian of three ordered cocycles. -/
scoped notation "J[" B₁ "," B₂ "," B₃ "]" => discreteJacobian B₁ B₂ B₃

end LPP.NoThreeGeodesics
