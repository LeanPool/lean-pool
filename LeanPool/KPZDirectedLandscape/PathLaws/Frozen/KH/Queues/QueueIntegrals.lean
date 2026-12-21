/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Queue integrals -/

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

/-- Integrability and strictly positive mass of the queue kernel at each terminal time. -/
def queueIntegrals (β : PositiveTemperature) (B Y : PinnedPath) : Prop :=
  ∀ y : ℝ,
    (IntegrableOn (queueKernel β B Y y) (Set.Iic y) ∧
      0 < ∫ x in Set.Iic y, queueKernel β B Y y x) ∧
    (IntegrableOn (queueWeight β B Y) (Set.Iic y) ∧
      0 < ∫ x in Set.Iic y, queueWeight β B Y x)

end PathLaws.Queues

end
