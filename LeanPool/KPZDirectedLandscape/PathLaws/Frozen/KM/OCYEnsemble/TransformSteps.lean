/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.ElementaryTransform

/-! # Transform steps -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def transform_steps (N : ℕ) :
    List (Fin N) → EnsemblePaths N → EnsemblePaths N → Prop
  | [], η, ξ => ξ = η
  | i :: word, η, ξ => ∃ ζ, elementary_transform N i η ζ ∧ transform_steps N word ζ ξ

end PathLaws.Polymer.OCY

end
