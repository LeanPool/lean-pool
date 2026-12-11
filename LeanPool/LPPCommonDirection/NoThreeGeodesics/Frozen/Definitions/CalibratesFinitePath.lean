/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Path
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField

/-!
# Calibrates finite path

Calibration of a finite path by `B`, Section 2.2, `eq:calibration`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- Calibration of a finite path by `B`, Section 2.2, `eq:calibration`.
On each traversed edge, the field increment equals the weight at its starting vertex.
The terminal weight is excluded; additivity and recovery are separate assumptions. -/
def CalibratesFinitePath (ω : WeightEnvironment) (B : LatticeField)
    {u : Lattice} {d : ℕ × ℕ} (σ : Path u d) : Prop :=
  ∀ k : Fin (d.1 + d.2),
    B (σ.vertex k.castSucc) (σ.vertex k.succ) = ω (σ.vertex k.castSucc)

end LPP.NoThreeGeodesics
