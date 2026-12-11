/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Additive
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Recovery
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField

/-!
# Recovering cocycle

`B`, equations `eq:cocycle`, `eq:recovery`: an additive, ω-recovering field.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.NoThreeGeodesics

/-- `B`, equations `eq:cocycle`, `eq:recovery`: an additive, ω-recovering field. -/
abbrev RecoveringCocycle (ω : WeightEnvironment) :=
  {B : LatticeField // isAdditive B ∧ recoversEnvironment ω B}

end LPP.NoThreeGeodesics
