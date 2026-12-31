/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.InteriorDirection

/-!
# Supports at

JR arXiv:1810.03580v3, (2.5): the negative tilt is an affine supergradient of the shape at an
interior direction.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- JR arXiv:1810.03580v3, (2.5): the negative tilt is an affine
supergradient of the shape at an interior direction. -/
def SupportsAt (g : Quadrant → ℝ) (ξ : InteriorDirection)
    (h : ℝ × ℝ) : Prop :=
  ∀ z : Quadrant,
    (-h.1) * ((ξ.val.1 : ℝ) - (z.1 : ℝ)) +
      (-h.2) * ((ξ.val.2 : ℝ) - (z.2 : ℝ)) ≤ g ξ.val - g z

end LPP.Busemann
