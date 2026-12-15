/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DiscreteJacobian

/-!
# Jacobian box sum

`∑_{z ∈ {1,…,n}²} J_z`, equation `eq:circ`: the Jacobian sum over the positive-coordinate box.
-/

@[expose] public section

open LPPDifferentiability
open scoped BigOperators

namespace LPP.NoThreeGeodesics

/-- `∑_{z ∈ {1,…,n}²} J_z`, equation `eq:circ`: the Jacobian sum over
the positive-coordinate box. The box is empty when `n = 0`. -/
def jacobianBoxSum (B₁ B₂ B₃ : LatticeField) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    J[B₁,B₂,B₃] ((i : ℤ) + 1, (j : ℤ) + 1)

end LPP.NoThreeGeodesics
