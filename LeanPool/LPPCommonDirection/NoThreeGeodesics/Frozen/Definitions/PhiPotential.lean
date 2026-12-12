/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.CocyclePotential

/-!
# Phi potential

`φ = b_{B₁} - b_{B₂}`, equation `eq:phipsi`: the first potential difference.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `φ = b_{B₁} - b_{B₂}`, equation `eq:phipsi`: the first potential difference. -/
def phiPotential (B₁ B₂ : LatticeField) (x : Lattice) : ℝ :=
  cocyclePotential B₁ x - cocyclePotential B₂ x

end LPP.NoThreeGeodesics
