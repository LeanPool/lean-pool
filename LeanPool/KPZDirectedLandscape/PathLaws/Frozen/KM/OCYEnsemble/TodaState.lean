/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic

/-! # Toda state -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- The real heights of the `N + 1` Toda coordinates at one time. -/
abbrev TodaState (N : ℕ) := Fin (N + 1) → ℝ

end PathLaws.Polymer.OCY

end
