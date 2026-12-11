/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.PassageDifferenceLimits
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Additive
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Recovery
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.CalibratesRay

/-!
# Is geodesic Busemann

The properties of `A_π` in `eq:Api`: passage-difference limits for every pair of lattice sites,
additivity, recovery and calibration of the ray.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.NoThreeGeodesics

/-- The properties of `A_π` in `eq:Api`: passage-difference limits
for every pair of lattice sites, additivity, recovery and calibration of the ray. -/
def IsGeodesicBusemann (ω : WeightEnvironment) (π : ℕ → Lattice) (A : LatticeField) : Prop :=
  hasPassageDifferenceLimits ω π A ∧ isAdditive A ∧ recoversEnvironment ω A ∧
    CalibratesRay ω A π

end LPP.NoThreeGeodesics
