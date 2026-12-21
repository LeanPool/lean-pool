/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic

/-! # Positive temperature -/

@[expose] public section


namespace PathLaws.Queues

/-- Positive real values of the queue parameter `β`. -/
abbrev PositiveTemperature := {β : ℝ // 0 < β}

end PathLaws.Queues

end
