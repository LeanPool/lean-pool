/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Green edge integral

`I(e)`, equation `eq:I`: first-potential increment times the terminal second potential.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `I(e)`, equation `eq:I`: first-potential increment times the terminal second potential. -/
def greenEdgeIntegral (φ ψ : Lattice → ℝ) (e : Lattice × Lattice) : ℝ :=
  (φ e.2 - φ e.1) * ψ e.2

end LPP.NoThreeGeodesics
