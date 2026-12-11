/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Green rectangle area

`(φ(ne₁)-φ(ne₂))(ψ(ne₁)-ψ(ne₂))`, equation `eq:circ-bd`: the endpoint rectangle area appearing
in the Green bound.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `(φ(ne₁)-φ(ne₂))(ψ(ne₁)-ψ(ne₂))`, equation `eq:circ-bd`:
the endpoint rectangle area appearing in the Green bound. -/
def greenRectangleArea (φ ψ : Lattice → ℝ) (n : ℕ) : ℝ :=
  (φ ((n : ℤ), 0) - φ (0, (n : ℤ))) *
    (ψ ((n : ℤ), 0) - ψ (0, (n : ℤ)))

end LPP.NoThreeGeodesics
