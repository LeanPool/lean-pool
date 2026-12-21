/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Mixture domain -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.ExponentialMixture

/-- Integrability and positivity of the exponential partition integral at every real parameter. -/
noncomputable def mixtureDomain {T : Type*} [MeasurableSpace T] (ν : Measure T) (k : T → ℝ) : Prop
  :=
  ∀ b : ℝ, Integrable (fun t => Real.exp (b * k t)) ν ∧
    0 < ∫ t, Real.exp (b * k t) ∂ν

end GaussianAnalysis.ExponentialMixture

end
