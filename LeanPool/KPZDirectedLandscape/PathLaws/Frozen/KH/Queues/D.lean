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

/-! # D -/

@[expose] public section


namespace PathLaws.Queues

/-- The queue departure path, centered so that its value at zero is zero. -/
noncomputable def d (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  p.val.2 y + q β p y - q β p 0

end PathLaws.Queues

end
