/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Ordered pair

The pairs (x,y) that are valid for terminal-excluded last-passage time.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- The pairs (x,y) that are valid for terminal-excluded last-passage time. -/
abbrev OrderedPair := {p : Lattice × Lattice // p.1 ≤ p.2}

end LPP.Busemann
