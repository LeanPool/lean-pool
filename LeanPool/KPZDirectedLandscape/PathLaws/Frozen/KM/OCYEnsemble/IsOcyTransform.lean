/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveRestriction
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TransformWord
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TransformSteps

/-! # Is ocy transform -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def is_ocy_transform (N : ℕ) (T : InputPaths N → EnsemblePaths N) : Prop :=
  ∀ w, transform_steps N (transformWord N) (positiveRestriction N w) (T w)

end PathLaws.Polymer.OCY

end
