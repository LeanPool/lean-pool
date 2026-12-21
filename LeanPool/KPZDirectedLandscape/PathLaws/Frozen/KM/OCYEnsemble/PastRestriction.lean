/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PastPaths

import Mathlib.Tactic.FunProp

/-! # Past restriction -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- Read the observed past of each ensemble coordinate up to time `t`. -/
def pastRestriction (N : ℕ) (t : PositiveTime) (η : EnsemblePaths N) : PastPaths N t :=
  fun i => ⟨fun s => η i s.val, by fun_prop⟩

end PathLaws.Polymer.OCY

end
