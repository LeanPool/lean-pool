/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportTilt

/-!
# Support face

The interior contact face of one support tilt.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- The interior contact face of one support tilt. -/
def supportFace (g : Quadrant → ℝ) (h : SupportTilt g) :
    Set InteriorDirection :=
  {η | SupportsAt g η h.val}

end LPP.Busemann
