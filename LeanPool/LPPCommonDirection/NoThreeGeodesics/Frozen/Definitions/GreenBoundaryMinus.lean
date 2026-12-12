/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union

/-!
# Green boundary minus

`ℰ_n^-`, equation `eq:bd`: the south-pointing left and east-pointing bottom edges.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `ℰ_n^-`, equation `eq:bd`: the south-pointing left and east-pointing bottom edges. -/
def greenBoundaryMinus (n : ℕ) : Finset (Lattice × Lattice) :=
  ((Finset.range n).image fun j : ℕ =>
    (((0 : ℤ), (j : ℤ) + 1), ((0 : ℤ), (j : ℤ)))) ∪
  ((Finset.range n).image fun j : ℕ =>
    (((j : ℤ), (0 : ℤ)), ((j : ℤ) + 1, (0 : ℤ))))

end LPP.NoThreeGeodesics
