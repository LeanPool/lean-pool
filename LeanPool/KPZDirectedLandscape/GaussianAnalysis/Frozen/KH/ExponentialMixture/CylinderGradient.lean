/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Cylinder
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Cylinder gradient -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.GaussianSobolev

/-- The Hilbert-space gradient of the cylindrical test at the sampled Gaussian coordinates. -/
noncomputable def Cylinder.gradient
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (C : Cylinder H) (W : H → Ω
      → ℝ) (sample : Ω) : H :=
  ∑ i, (fderiv ℝ C.test (fun j => W (C.directions j) sample) (Pi.single i 1)) •
    C.directions i

end GaussianAnalysis.GaussianSobolev

end
