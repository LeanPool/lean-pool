/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Analysis.ToQuadrant

/-!
# Quadrant extension

Auxiliary extension for local calculus.
-/

@[expose] public section

namespace LPPDifferentiability

/-- Auxiliary extension for local calculus. Its values outside the quadrant
have no shape interpretation. -/
def quadrantExtension (g : Quadrant → ℝ) (x : ℝ × ℝ) : ℝ := g (toQuadrant x)

end LPPDifferentiability
