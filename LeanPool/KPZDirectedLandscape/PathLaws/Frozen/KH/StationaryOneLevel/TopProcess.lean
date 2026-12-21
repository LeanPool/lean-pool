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
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Model
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal

/-! # Top process -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

/-- The upper row read backward from `c` and centered at its value there. -/
noncomputable def topProcess {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (c : ℝ) (s : ℝ≥0) : ℝ :=
  M.val 1 c - M.val 1 (c - s.val)

end PathLaws.StationaryOneLevel

end
