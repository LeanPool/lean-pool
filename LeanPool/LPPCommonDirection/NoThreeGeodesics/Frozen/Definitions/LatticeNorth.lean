/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Lattice north

`e₂`, Section 2.1: the north basis vector on the signed lattice.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `e₂`, Section 2.1: the north basis vector on the signed lattice. -/
abbrev latticeNorth : Lattice := (0, 1)

/-- Notation for the north unit vector. -/
scoped notation "e₂" => latticeNorth

end LPP.NoThreeGeodesics
