/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths

/-! # Positive restriction -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- Restrict all continuous input paths to strictly positive times. -/
def positiveRestriction (N : ℕ) (w : InputPaths N) : EnsemblePaths N :=
  fun i => ⟨fun t => w i ⟨t.val, t.property.le⟩,
    (w i).continuous.comp (continuous_subtypeVal.nnRealMk fun t => t.property.le)⟩

end PathLaws.Polymer.OCY

end
