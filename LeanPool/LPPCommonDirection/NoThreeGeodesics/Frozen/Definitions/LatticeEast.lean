/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Lattice east

`e₁`, Section 2.1: the east basis vector on the signed lattice.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `e₁`, Section 2.1: the east basis vector on the signed lattice. -/
abbrev latticeEast : Lattice := (1, 0)

/-- Notation for the east unit vector. -/
scoped notation "e₁" => latticeEast

end LPP.NoThreeGeodesics
