/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Pinned path -/

@[expose] public section


namespace PathLaws.Queues

/-- A continuous real path taking value zero at the origin. -/
abbrev PinnedPath := {f : C(ℝ, ℝ) // f 0 = 0}

end PathLaws.Queues

end
