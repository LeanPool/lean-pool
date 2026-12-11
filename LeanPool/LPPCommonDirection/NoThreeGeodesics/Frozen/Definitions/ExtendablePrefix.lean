/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.IsPrefix
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SemiInfiniteGeodesics

/-!
# Extendable prefix

Extendable `σ`, Section 6.2, `eq:family`: an ordinary geodesic has prefix `σ`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- Extendable `σ`, Section 6.2, `eq:family`: an ordinary geodesic has prefix `σ`. -/
def IsExtendablePrefix (ω : WeightEnvironment) {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) : Prop :=
  ∃ π : ℕ → Lattice, π ∈ 𝒢[ω,u] ∧ IsPrefix σ π

end LPP.NoThreeGeodesics
