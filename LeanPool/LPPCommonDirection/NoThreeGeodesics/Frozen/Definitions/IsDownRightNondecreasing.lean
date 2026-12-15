/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth

/-!
# Is down right nondecreasing

Down-right nondecreasing `φ`, equation `eq:es`: weak increase on east and south edges.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- Down-right nondecreasing `φ`, equation `eq:es`: weak increase on east and south edges. -/
def IsDownRightNondecreasing (φ : Lattice → ℝ) : Prop :=
  ∀ x : Lattice, φ x ≤ φ (x + e₁) ∧ φ x ≤ φ (x - e₂)

end LPP.NoThreeGeodesics
