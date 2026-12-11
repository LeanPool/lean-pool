/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment

/-!
# Process sample

One canonical environment together with a countable array of two outgoing edge values.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- One canonical environment together with a countable array of two outgoing edge values. -/
abbrev ProcessSample := Environment × (ℕ → Lattice → Fin 2 → ℝ)

end LPP.Busemann
