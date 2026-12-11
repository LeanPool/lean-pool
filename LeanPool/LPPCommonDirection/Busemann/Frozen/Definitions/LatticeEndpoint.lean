/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Lattice endpoint

A nonnegative lattice endpoint read as an integer lattice point.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- A nonnegative lattice endpoint read as an integer lattice point. -/
def latticeEndpoint (v : ℕ × ℕ) : Lattice := ((v.1 : ℤ), (v.2 : ℤ))

end LPP.Busemann
