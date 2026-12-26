/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueInput
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.Q

/-! # R -/

@[expose] public section


namespace PathLaws.Queues

/-- The centered residual queue path obtained by subtracting the workload increment. -/
noncomputable def r (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  p.val.1 y + q β p 0 - q β p y

end PathLaws.Queues

end
