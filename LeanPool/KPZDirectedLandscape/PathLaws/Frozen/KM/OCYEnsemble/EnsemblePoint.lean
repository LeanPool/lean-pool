/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState

/-! # Ensemble point -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- Evaluate all ensemble rows at one time to obtain the Toda state. -/
def ensemblePoint (N : ℕ) (η : EnsemblePaths N) (t : PositiveTime) : TodaState N :=
  fun i => η i t

end PathLaws.Polymer.OCY

end
