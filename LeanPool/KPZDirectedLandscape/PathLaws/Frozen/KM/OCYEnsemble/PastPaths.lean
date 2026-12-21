/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveTime

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Past paths -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- The ensemble paths restricted to positive times at or before `t`. -/
abbrev PastPaths (N : ℕ) (t : PositiveTime) :=
  Fin (N + 1) → C({s : PositiveTime // s ≤ t}, ℝ)

end PathLaws.Polymer.OCY

end
