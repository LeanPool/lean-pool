/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.LevelInterval
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Sublinear left -/

@[expose] public section

open Set Filter Topology

namespace PathLaws.Polymer.SemiDiscrete

/-- Sublinear growth at negative infinity on every row of the level interval. -/
def sublinearLeft (B : Environment) (mn : LevelInterval) : Prop :=
  ∀ j : ℤ, mn.val.1 ≤ j → j ≤ mn.val.2 →
    Tendsto (fun x : ℝ => B j x / x) atBot (𝓝 0)

end PathLaws.Polymer.SemiDiscrete

end
