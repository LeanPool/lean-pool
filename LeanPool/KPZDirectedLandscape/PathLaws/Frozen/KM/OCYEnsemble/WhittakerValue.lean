/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TriangleCoordinates
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.WhittakerEnergy

/-! # Whittaker value -/

@[expose] public section

open MeasureTheory

namespace PathLaws.Polymer.OCY

/-- The integral relation specifying the Whittaker function value at the state `x`. -/
def whittakerValue (N : ℕ) (x : TodaState N) (r : ℝ) : Prop :=
  Integrable (fun u : TriangleCoordinates N => Real.exp (-whittakerEnergy N x u)) volume ∧
    0 < r ∧ r = ∫ u : TriangleCoordinates N, Real.exp (-whittakerEnergy N x u)

end PathLaws.Polymer.OCY

end
