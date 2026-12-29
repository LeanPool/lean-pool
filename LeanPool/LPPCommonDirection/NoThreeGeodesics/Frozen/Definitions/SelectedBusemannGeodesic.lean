/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SelectedCocycleGeodesic

/-! # Selected Busemann geodesic -/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- The path `φ^{B,u,e_i}` from `eq:tiebreak-t`, with the branch and tie
rule chosen independently. `fieldPlus = false/true` selects the minus/plus branch;
`tieEast = false/true` chooses north/east at ties. -/
noncomputable def selectedBusemannGeodesic
    (ω : WeightEnvironment) (Bminus Bplus : RecoveringCocycle ω) (fieldPlus tieEast : Bool)
    (u : Lattice) : ℕ → Lattice :=
  selectedCocycleGeodesic (if fieldPlus then Bplus.val else Bminus.val) tieEast u

end LPP.NoThreeGeodesics
