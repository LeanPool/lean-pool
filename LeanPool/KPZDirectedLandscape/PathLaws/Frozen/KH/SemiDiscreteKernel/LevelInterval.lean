/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Level interval -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

/-- An ordered pair of integer levels for a finite polymer segment. -/
abbrev LevelInterval := {mn : ℤ × ℤ // mn.1 ≤ mn.2}

end PathLaws.Polymer.SemiDiscrete

end
