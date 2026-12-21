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

/-! # Theta -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis

/-- The integral of the scaled mollifier from zero to `t`. -/
noncomputable def theta (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) (t : ℝ) : ℝ :=
  let f : {f : ℝ → ℝ // IntervalIntegrable f volume 0 t} :=
    ⟨φ.rescale ε, (φ.rescale_properties_provider ε).1.continuous.intervalIntegrable 0 t⟩
  ∫ s in 0..t, f.val s

end GaussianAnalysis

end
