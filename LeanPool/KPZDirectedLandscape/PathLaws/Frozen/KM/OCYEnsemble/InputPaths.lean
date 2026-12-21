/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Input paths -/

@[expose] public section

open scoped NNReal

namespace PathLaws.Polymer.OCY

/-- A family of continuous real input paths on nonnegative time. -/
abbrev InputPaths (N : ℕ) := Fin (N + 1) → C(ℝ≥0, ℝ)

end PathLaws.Polymer.OCY

end
