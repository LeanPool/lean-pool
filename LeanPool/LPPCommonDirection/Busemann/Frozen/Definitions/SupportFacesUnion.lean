/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFace

/-!
# Support faces union

The union of two support faces; for the extreme pair at ξ this is U_ξ.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- The union of two support faces; for the extreme pair at ξ this is U_ξ. -/
def supportFacesUnion (g : Quadrant → ℝ)
    (hMinus hPlus : SupportTilt g) : Set InteriorDirection :=
  supportFace g hMinus ∪ supportFace g hPlus

end LPP.Busemann
