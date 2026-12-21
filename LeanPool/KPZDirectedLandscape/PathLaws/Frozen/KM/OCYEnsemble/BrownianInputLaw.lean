/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.InputPaths

/-! # Brownian input law -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws.Polymer.OCY

/-- The product of independent Wiener path laws for the O’Connell–Yor input rows. -/
noncomputable def brownianInputLaw (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    Measure (InputPaths N) := Measure.pi fun _ : Fin (N + 1) => (W : Measure C(ℝ≥0, ℝ))

end PathLaws.Polymer.OCY

end
