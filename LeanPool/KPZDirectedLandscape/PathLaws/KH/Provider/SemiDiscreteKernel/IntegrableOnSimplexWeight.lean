/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Simplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.SimplexWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.IsCompactSimplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.ContinuousSimplexWeight
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Integrable on simplex weight -/

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

/-- Finite-volume integrability in H `OCYpart`, proved from continuity on the simplex. -/
theorem integrableOn_simplexWeight_provider (B : Environment) (β : InverseTemperature)
    (m : ℤ) (d : ℕ) (x y : ℝ) :
    IntegrableOn (simplexWeight B β m d x y) (simplex d x y) volume := by
  exact (continuous_simplexWeight B β m d x y).continuousOn.integrableOn_compact
    (isCompact_simplex d x y)

end PathLaws.Polymer.SemiDiscrete

end
