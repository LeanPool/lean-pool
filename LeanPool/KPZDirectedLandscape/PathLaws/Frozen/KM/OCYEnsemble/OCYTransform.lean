/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.IsOcyTransform

/-! # OCY transform -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- Maps implementing the O’Connell–Yor path transform. -/
abbrev OCYTransform (N : ℕ) := {T : InputPaths N → EnsemblePaths N // isOcyTransform N T}

end PathLaws.Polymer.OCY

end
