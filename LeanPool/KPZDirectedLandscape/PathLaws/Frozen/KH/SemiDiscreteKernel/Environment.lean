/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Environment -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

/-- An integer-indexed family of continuous real row paths. -/
abbrev Environment := ℤ → C(ℝ, ℝ)

end PathLaws.Polymer.SemiDiscrete

end
