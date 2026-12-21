/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.ElementaryTransform

/-! # Transform steps -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- Apply the elementary transforms in the order specified by the list of row indices. -/
def transformSteps (N : ℕ) :
    List (Fin N) → EnsemblePaths N → EnsemblePaths N → Prop
  | [], η, ξ => ξ = η
  | i :: word, η, ξ => ∃ ζ, elementaryTransform N i η ζ ∧ transformSteps N word ζ ξ

end PathLaws.Polymer.OCY

end
