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

/-! # Reconstruct -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.OneJumpLocalization

/-- Add the prescribed direction times the scalar coordinate to each residual path. -/
noncomputable def reconstruct (d : Fin 2 → C(ℝ, ℝ))
    (r : ℝ) (b : Fin 2 → C(ℝ, ℝ)) : Fin 2 → C(ℝ, ℝ) := fun i => b i + r • d i

end GaussianAnalysis.OneJumpLocalization

end
