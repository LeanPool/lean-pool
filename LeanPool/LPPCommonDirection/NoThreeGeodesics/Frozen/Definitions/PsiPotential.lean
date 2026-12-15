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
# Psi potential

`ψ = b_{B₂} - b_{B₃}`, equation `eq:phipsi`: the second potential difference.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `ψ = b_{B₂} - b_{B₃}`, equation `eq:phipsi`: the second potential difference. -/
def psiPotential (B₂ B₃ : LatticeField) (x : Lattice) : ℝ :=
  cocyclePotential B₂ x - cocyclePotential B₃ x

end LPP.NoThreeGeodesics
