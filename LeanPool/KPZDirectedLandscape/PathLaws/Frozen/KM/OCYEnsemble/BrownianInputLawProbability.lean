/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLaw

/-! # Brownian input law probability -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

instance brownianInputLaw_probability (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    IsProbabilityMeasure (brownianInputLaw N W) := by
  change IsProbabilityMeasure
    (Measure.pi fun _ : Fin (N + 1) => (W : Measure C(ℝ≥0, ℝ)))
  infer_instance

end PathLaws.Polymer.OCY

end
