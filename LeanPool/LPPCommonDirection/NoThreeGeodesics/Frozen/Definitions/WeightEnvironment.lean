/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment

/-!
# Weight environment

`Ω = ℝ^(ℤ²)`, Section 2.1: real vertex weights on the lattice.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `Ω = ℝ^(ℤ²)`, Section 2.1: real vertex weights on the lattice. -/
abbrev WeightEnvironment := Environment

end LPP.NoThreeGeodesics
