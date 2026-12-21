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
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.CutoffScale

/-! # Scaled cutoff -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

/-- Rescale a cutoff profile to the specified spatial scale. -/
noncomputable def scaledCutoff {A : ℝ≥0} (χ : ℝ → ℝ) (L : CutoffScale A) (r : ℝ) : ℝ := χ (r /
  L.val)

end PathLaws.StationaryOneLevel

end
