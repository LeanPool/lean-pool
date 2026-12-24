/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic

/-! # Positive time -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- The subtype of strictly positive real times. -/
abbrev PositiveTime := Set.Ioi (0 : ℝ)

end PathLaws.Polymer.OCY

end
