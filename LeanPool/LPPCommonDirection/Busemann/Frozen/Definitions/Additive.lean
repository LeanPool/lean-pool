/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment

/-!
# Additive

The pointwise additive identity for a real field on ordered lattice-site pairs.
-/

@[expose] public section

namespace LPP.Busemann

/-- The pointwise additive identity for a real field on ordered lattice-site pairs. -/
def isAdditive (B : LPPDifferentiability.Lattice → LPPDifferentiability.Lattice → ℝ) : Prop :=
  ∀ x y z : LPPDifferentiability.Lattice, B x y + B y z = B x z

end LPP.Busemann
