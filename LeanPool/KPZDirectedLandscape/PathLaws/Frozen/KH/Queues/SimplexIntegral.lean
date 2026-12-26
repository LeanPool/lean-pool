/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.OrderedSimplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.SimplexWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.SimplexInput
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Simplex integral -/

@[expose] public section


namespace PathLaws.Queues

/-- Integrate the path weight over the simplex of strictly ordered times below `y`. -/
noncomputable def simplexIntegral (β : PositiveTemperature) {n : ℕ} (Y : SimplexInput β n)
    (y : ℝ) : ℝ := ∫ x in orderedSimplex n y, simplexWeight β Y.val x

end PathLaws.Queues

end
