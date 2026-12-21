/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic

/-! # Increment -/

@[expose] public section


namespace PathLaws.Queues

/-- The increment of a real function from `x` to `y`. -/
def increment (f : ℝ → ℝ) (x y : ℝ) : ℝ := f y - f x

end PathLaws.Queues

end
