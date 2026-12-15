/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.StrongExistence.Imports

/-!
# Rightmost cocycle successor

Follow a minimal outgoing cocycle increment, taking e1 at a tie.
-/

@[expose] public section
open LPPDifferentiability

namespace LPP.Busemann

/-- Follow a minimal outgoing cocycle increment, taking e1 at a tie.
Strong Existence, accepted source, lines 423–427. -/
noncomputable def rightmostCocycleSuccessor
    (B : Lattice → Lattice → ℝ) (x : Lattice) : Lattice := by
  classical
  exact x + if B x (x + (1, 0)) ≤ B x (x + (0, 1)) then (1, 0) else (0, 1)

end LPP.Busemann
