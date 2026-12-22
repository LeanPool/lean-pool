/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueInput
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Q -/

@[expose] public section


namespace PathLaws.Queues

/-- The workload at `y`, given by the log integral divided by `β`. -/
noncomputable def q (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  β.val⁻¹ * Real.log (queueIntegral β p y)

end PathLaws.Queues

end
