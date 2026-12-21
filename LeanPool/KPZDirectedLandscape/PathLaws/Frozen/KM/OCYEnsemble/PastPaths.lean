/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveTime

/-! # Past paths -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

abbrev PastPaths (N : ℕ) (t : PositiveTime) :=
  Fin (N + 1) → C({s : PositiveTime // s ≤ t}, ℝ)

end PathLaws.Polymer.OCY

end
