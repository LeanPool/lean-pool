/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryWeight
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Boundary domain -/

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

/-- The admissible boundary level and integrability condition at terminal time `y`. -/
def boundaryDomain (B : Environment) (β : InverseTemperature) (n : ℤ)
    (f : ℝ → ℝ) (y : ℝ) : Prop :=
  -1 ≤ n ∧ ∀ hn : 0 ≤ n,
    Integrable (boundaryWeight B β n hn f y)
      (volume.comap (Subtype.val : Set.Iic y → ℝ))

end PathLaws.Polymer.SemiDiscrete

end
