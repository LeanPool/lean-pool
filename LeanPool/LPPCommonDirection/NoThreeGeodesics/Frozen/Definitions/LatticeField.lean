/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Lattice field

A real field `B : ℤ² × ℤ² → ℝ`, as in Section 2.2.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- A real field `B : ℤ² × ℤ² → ℝ`, as in Section 2.2.
Additivity and recovery are separate properties of such a field. -/
abbrev LatticeField := Lattice → Lattice → ℝ

end LPP.NoThreeGeodesics
