/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Density
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Family
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Law -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.ExponentialMixture

/-- The probability law obtained by tilting the reference measure with the normalized density. -/
noncomputable def law {T : Type*} [MeasurableSpace T] {ν : Measure T} (K : Family ν) (b : ℝ) :
  Measure T :=
  ν.withDensity (fun t => ENNReal.ofReal (density K b t))

end GaussianAnalysis.ExponentialMixture

end
