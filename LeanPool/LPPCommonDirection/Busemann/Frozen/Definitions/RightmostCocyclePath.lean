/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RightmostCocycleSuccessor

/-!
# Rightmost cocycle path

The e1-tiebreak path from u at local time n; its absolute level is u.1+u.2+n.
-/

@[expose] public section
open LPPDifferentiability

namespace LPP.Busemann

/-- The e1-tiebreak path from u at local time n; its absolute level is u.1+u.2+n.
Strong Existence, accepted source, lines 430–438 and 161–166. -/
noncomputable def rightmostCocyclePath
    (B : Lattice → Lattice → ℝ) (u : Lattice) (n : ℕ) : Lattice :=
  (rightmostCocycleSuccessor B)^[n] u

end LPP.Busemann
