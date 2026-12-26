/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Queue weight -/

@[expose] public section


namespace PathLaws.Queues

/-- The pointwise exponential weight associated with the difference of the input paths. -/
noncomputable def queueWeight (β : PositiveTemperature) (B Y : PinnedPath) (x : ℝ) : ℝ :=
  Real.exp (β.val * (Y x - B x))

end PathLaws.Queues

end
