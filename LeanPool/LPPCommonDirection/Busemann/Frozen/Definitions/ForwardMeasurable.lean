/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ForwardWeightSigma

/-!
# Forward measurable

Every increment with both endpoints northeast of u is measurable from those weights.
-/

@[expose] public section
open LPPDifferentiability

namespace LPP.Busemann

/-- Every increment with both endpoints northeast of u is measurable from those weights.
Strong Existence, accepted source, lines 470–475. -/
def IsForwardMeasurable (B : Lattice → Lattice → Environment → ℝ) : Prop :=
  ∀ u x y : Lattice, u ≤ x → u ≤ y →
    @Measurable Environment ℝ (forwardWeightSigma u) inferInstance (B x y)

end LPP.Busemann
