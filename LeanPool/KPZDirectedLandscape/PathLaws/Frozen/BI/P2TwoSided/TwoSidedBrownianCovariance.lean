/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic

/-! # Two sided brownian covariance -/

@[expose] public section

namespace PathLaws

/-- The covariance of two-sided standard Brownian motion at real times `x` and `y`. -/
noncomputable def twoSidedBrownianCovariance (x y : ℝ) : ℝ :=
  (|x| + |y| - |x - y|) / 2

end PathLaws

end
