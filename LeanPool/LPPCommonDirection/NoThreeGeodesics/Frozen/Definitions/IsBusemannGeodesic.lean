/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.UpRightRay
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.CalibratesRay

/-!
# Is Busemann geodesic

A semi-infinite `B`-geodesic from `u`, Section 2.2, `eq:calibration`: an admissible ray
following minimal increments, with all ties allowed.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- A semi-infinite `B`-geodesic from `u`, Section 2.2,
`eq:calibration`: an admissible ray following minimal increments, with all ties allowed. -/
def IsBusemannGeodesic (ω : WeightEnvironment) (B : RecoveringCocycle ω)
    (u : Lattice) (π : ℕ → Lattice) : Prop :=
  π 0 = u ∧ IsUpRightRay π ∧ CalibratesRay ω B.val π

end LPP.NoThreeGeodesics
