/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.OrderedSimplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.SimplexWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Simplex integrals -/

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

/-- Measurability and integrability of the ordered simplex weights at all terminal times. -/
def simplexIntegrals (β : PositiveTemperature) {n : ℕ}
    (Y : Fin (n + 1) → PinnedPath) : Prop :=
  Measurable (simplexWeight β Y) ∧ ∀ y : ℝ,
    MeasurableSet (orderedSimplex n y) ∧
      IntegrableOn (simplexWeight β Y) (orderedSimplex n y) ∧
      0 < ∫ x in orderedSimplex n y, simplexWeight β Y x

end PathLaws.Queues

end
