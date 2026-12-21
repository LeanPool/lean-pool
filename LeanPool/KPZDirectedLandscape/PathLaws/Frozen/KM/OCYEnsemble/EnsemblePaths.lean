/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveTime

/-! # Ensemble paths -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- The continuous ensemble rows indexed by strictly positive time. -/
abbrev EnsemblePaths (N : ℕ) := Fin (N + 1) → C(PositiveTime, ℝ)

end PathLaws.Polymer.OCY

end
