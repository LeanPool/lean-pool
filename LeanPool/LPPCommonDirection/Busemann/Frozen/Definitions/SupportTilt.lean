/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportsAt

/-!
# Support tilt

JR's support-tilt domain H: negative supports with some interior contact.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- JR's support-tilt domain H: negative supports with some interior contact. -/
abbrev SupportTilt (g : Quadrant → ℝ) :=
  {h : ℝ × ℝ // ∃ ξ : InteriorDirection, SupportsAt g ξ h}

end LPP.Busemann
