/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField

/-!
# Jump directions

`Ξ⃒^ω`, equation `eq:jumps`: directions where the minus and plus fields differ at some pair of
lattice sites.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `Ξ⃒^ω`, equation `eq:jumps`: directions where the minus and plus
fields differ at some pair of lattice sites. Both fields are evaluated in one environment. -/
def jumpDirections (Bminus Bplus : Direction → LatticeField) : Set Direction :=
  {ξ | Bminus ξ ≠ Bplus ξ}

end LPP.NoThreeGeodesics
