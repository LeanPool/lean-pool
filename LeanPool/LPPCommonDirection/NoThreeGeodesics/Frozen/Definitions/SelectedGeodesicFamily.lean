/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ExtendablePrefix
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.EastFirstExtension

/-!
# Selected geodesic family

`𝒞(ω)`, equation `eq:family`: the selected paths over all extendable finite prefixes.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `𝒞(ω)`, equation `eq:family`: the selected paths over all extendable finite prefixes. -/
def selectedGeodesicFamily (ω : WeightEnvironment) : Set (ℕ → Lattice) :=
  {π | ∃ (u : Lattice) (d : ℕ × ℕ) (σ : Path u d) (h : IsExtendablePrefix ω σ),
    π = eastFirstExtension σ ⟨ω, h⟩}

end LPP.NoThreeGeodesics
