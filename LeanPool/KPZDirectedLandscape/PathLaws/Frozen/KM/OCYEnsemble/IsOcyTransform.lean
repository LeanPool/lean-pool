/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveRestriction
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TransformWord
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TransformSteps

/-! # Is ocy transform -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- The condition that the map implements the canonical word of elementary transforms. -/
def isOcyTransform (N : ℕ) (T : InputPaths N → EnsemblePaths N) : Prop :=
  ∀ w, transformSteps N (transformWord N) (positiveRestriction N w) (T w)

end PathLaws.Polymer.OCY

end
