/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.SlopeIntegrand
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.SmoothingIntegrand

/-! # Smoothing domain -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

/-- Integrability of the mollification integrands for every row and position. -/
noncomputable def smoothingDomain (φ : ℝ → ℝ) (ε : PositiveReal) (B : Environment) : Prop :=
  ∀ (i : Fin 2) (t : ℝ),
    Integrable (smoothingIntegrand φ ε B i t) ∧
      Integrable (slopeIntegrand φ ε B i t)

end PathLaws.StationaryOneLevel

end
