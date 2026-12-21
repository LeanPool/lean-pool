/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.CalibratesFinitePath

/-!
# Is Busemann geodesic segment

A finite `B`-geodesic, Section 2.2, `eq:calibration`: every traversed edge is minimal; there is
no terminal-vertex condition.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- A finite `B`-geodesic, Section 2.2, `eq:calibration`:
every traversed edge is minimal; there is no terminal-vertex condition. -/
def IsBusemannGeodesicSegment (ω : WeightEnvironment) (B : RecoveringCocycle ω)
    {u : Lattice} {d : ℕ × ℕ} (σ : Path u d) : Prop :=
  CalibratesFinitePath ω B.val σ

end LPP.NoThreeGeodesics
