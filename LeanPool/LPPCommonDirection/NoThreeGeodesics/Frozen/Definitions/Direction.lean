/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.InteriorDirection

/-!
# Direction

`ri 𝒰`, Section 2.1: the interior of the unit-sum direction segment.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.NoThreeGeodesics

/-- `ri 𝒰`, Section 2.1: the interior of the unit-sum direction segment. -/
abbrev Direction := InteriorDirection

end LPP.NoThreeGeodesics
