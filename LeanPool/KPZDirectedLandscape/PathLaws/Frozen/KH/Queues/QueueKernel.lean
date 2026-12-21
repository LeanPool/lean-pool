/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.Increment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Queue kernel -/

@[expose] public section


namespace PathLaws.Queues

/-- The exponential of `β` times the difference of the two increments from `x` to `y`. -/
noncomputable def queueKernel (β : PositiveTemperature) (B Y : PinnedPath) (y x : ℝ) : ℝ :=
  Real.exp (β.val * (increment B x y - increment Y x y))

end PathLaws.Queues

end
