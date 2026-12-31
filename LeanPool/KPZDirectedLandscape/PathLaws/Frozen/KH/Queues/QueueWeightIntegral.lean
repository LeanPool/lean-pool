/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueInput
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Queue weight integral -/

@[expose] public section


namespace PathLaws.Queues

/-- The integral of the queue weight up to time `y`. -/
noncomputable def queueWeightIntegral (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  ∫ x in Set.Iic y, queueWeight β p.val.1 p.val.2 x

end PathLaws.Queues

end
