/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Antidiagonal level

`ℓ(z)`, Section 2.1: the sum of the two coordinates of a lattice point.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `ℓ(z)`, Section 2.1: the sum of the two coordinates of a lattice point. -/
def antidiagonalLevel (z : Lattice) : ℤ := z.1 + z.2

end LPP.NoThreeGeodesics
