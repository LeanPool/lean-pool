/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Noise
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Energy test -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.OneJumpLocalization

/-- The pair of mollified interval tests for the chosen branch of the localized energy. -/
noncomputable def energyTest (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (x : ℝ) (k : Fin 2) (t : ℝ) : Noise :=
  if k = 0 then PiLp.single 2 0 (φ.intervalTest ε (x + t) - φ.intervalTest ε x) +
    PiLp.single 2 1 (φ.intervalTest ε (x + t)) else PiLp.single 2 1 (φ.intervalTest ε x)

end GaussianAnalysis.OneJumpLocalization

end
