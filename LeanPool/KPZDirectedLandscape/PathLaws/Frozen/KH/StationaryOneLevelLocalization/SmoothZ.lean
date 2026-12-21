/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Model
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Tilt
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothWeight

/-! # Smooth Z -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

/-- The one-level partition function with a smooth terminal cutoff. -/
noncomputable def smoothZ {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) (ℓ : Tilt β) : ℝ :=
  ∫ t in Ioi 0, smoothWeight M ε χ.val a ℓ t

end PathLaws.StationaryOneLevel

end
