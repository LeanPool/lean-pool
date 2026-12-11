/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GreenBoundaryMinus
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GreenBoundaryPlus

/-!
# Green boundary

`ℰ_n`, equation `eq:bd`: the union of the two oriented boundary edge sets.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `ℰ_n`, equation `eq:bd`: the union of the two oriented boundary edge sets. -/
def greenBoundary (n : ℕ) : Finset (Lattice × Lattice) :=
  greenBoundaryMinus n ∪ greenBoundaryPlus n

end LPP.NoThreeGeodesics
