/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.GridIncrementVariance

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The independent Gaussian increments on the finite grid on each side of zero
(landscape.tex lines 214 and 695–703, MQR (3.11)). -/
noncomputable def gridGaussian (J : Finset ℝ) : Measure (J → ℝ) :=
  Measure.pi fun x => gaussianReal 0 (gridIncrementVariance J x)

instance (J : Finset ℝ) : IsProbabilityMeasure (gridGaussian J) := by
  unfold gridGaussian
  infer_instance

end KPZDirectedLandscape

end
