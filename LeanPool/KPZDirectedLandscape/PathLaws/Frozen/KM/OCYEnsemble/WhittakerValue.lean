/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TriangleCoordinates
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.WhittakerEnergy

/-! # Whittaker value -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def whittaker_value (N : ℕ) (x : TodaState N) (r : ℝ) : Prop :=
  Integrable (fun u : TriangleCoordinates N => Real.exp (-whittakerEnergy N x u)) volume ∧
    0 < r ∧ r = ∫ u : TriangleCoordinates N, Real.exp (-whittakerEnergy N x u)

end PathLaws.Polymer.OCY

end
