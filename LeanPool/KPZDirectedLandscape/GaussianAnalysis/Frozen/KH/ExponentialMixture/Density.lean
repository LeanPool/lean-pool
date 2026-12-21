/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Family
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Normalizer
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Density -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.ExponentialMixture

/-- The exponential tilt at parameter `b`, divided by its partition integral. -/
noncomputable def density {T : Type*} [MeasurableSpace T] {ν : Measure T} (K : Family ν) (b : ℝ) (t
  : T) : ℝ :=
  Real.exp (b * K.val.val t) / normalizer K b

end GaussianAnalysis.ExponentialMixture

end
