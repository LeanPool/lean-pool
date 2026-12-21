/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Inverse temperature -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

/-- Positive inverse temperatures for the semi-discrete polymer. -/
abbrev InverseTemperature := Set.Ioi (0 : ℝ)

end PathLaws.Polymer.SemiDiscrete

end
