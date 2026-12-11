/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField

/-!
# Calibrates ray

Calibration of a ray by `B`, Section 2.2, `eq:calibration`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- Calibration of a ray by `B`, Section 2.2, `eq:calibration`.
Every edge increment equals the weight at its starting vertex. The starting point,
up-right steps, additivity and recovery are separate conditions; ties are allowed. -/
def CalibratesRay (ω : WeightEnvironment) (B : LatticeField) (π : ℕ → Lattice) : Prop :=
  ∀ n : ℕ, B (π n) (π (n + 1)) = ω (π n)

end LPP.NoThreeGeodesics
