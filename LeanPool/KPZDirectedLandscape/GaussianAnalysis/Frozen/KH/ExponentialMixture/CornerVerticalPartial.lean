/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.CornerTest
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Corner vertical partial -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis

/-- The partial derivative in the last, vertical coordinate. -/
noncomputable def cornerVerticalPartial {p m : ℕ} (f : CornerTest p m)
    (z : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) : ℝ :=
  fderiv ℝ f.val z ((0, 0), 1)

end GaussianAnalysis

end
