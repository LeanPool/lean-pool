/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment

/-!
# Recovery

Pointwise zero-temperature recovery by the two outgoing edge increments.
-/

@[expose] public section

namespace LPP.Busemann

/-- Pointwise zero-temperature recovery by the two outgoing edge increments. -/
def recoversEnvironment (ω : LPPDifferentiability.Environment) (B : LPPDifferentiability.Lattice
    → LPPDifferentiability.Lattice → ℝ) : Prop :=
  ∀ x : LPPDifferentiability.Lattice,
    min (B x (x + ((1 : ℤ), (0 : ℤ)))) (B x (x + ((0 : ℤ), (1 : ℤ)))) = ω x

end LPP.Busemann
