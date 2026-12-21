/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Ordered endpoints -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

/-- An ordered pair of real endpoints for the interval of allowed jump times. -/
abbrev OrderedEndpoints := {xy : ℝ × ℝ // xy.1 ≤ xy.2}

end PathLaws.Polymer.SemiDiscrete

end
