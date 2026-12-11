/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GreenBoundaryPlus
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GreenEdgeIntegral

/-!
# Green boundary term plus

`∑_{e ∈ ℰ_n^+} I(e)`, equation `eq:circ`: the right-and-top term to be subtracted.
-/

@[expose] public section

open LPPDifferentiability
open scoped BigOperators

namespace LPP.NoThreeGeodesics

/-- `∑_{e ∈ ℰ_n^+} I(e)`, equation `eq:circ`: the right-and-top term to be subtracted. -/
def greenBoundaryTermPlus (φ ψ : Lattice → ℝ) (n : ℕ) : ℝ :=
  ∑ e ∈ greenBoundaryPlus n, greenEdgeIntegral φ ψ e

end LPP.NoThreeGeodesics
