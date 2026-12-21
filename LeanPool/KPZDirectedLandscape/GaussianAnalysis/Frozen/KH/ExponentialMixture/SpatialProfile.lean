/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Spatial profile -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.OneJumpLocalization

/-- The spatial derivative profile of the two-component localized noise test. -/
noncomputable def spatialProfile (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (x : ℝ) (i : Fin 2) (t z : ℝ) : ℝ :=
  if i = 0 then φ.rescale ε (x + t - z) - φ.rescale ε (x - z)
  else φ.rescale ε (x + t - z)

end GaussianAnalysis.OneJumpLocalization

end
