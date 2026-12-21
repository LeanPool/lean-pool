/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Indicator

/-! # Oriented interval indicator -/

@[expose] public section

namespace PathLaws

/-- The signed indicator of the oriented interval from `a` to `b`. -/
noncomputable def orientedIntervalIndicator (a b : ℝ) : ℝ → ℝ :=
  fun z =>
    (Set.Ioc a b).indicator (fun _ : ℝ => (1 : ℝ)) z -
    (Set.Ioc b a).indicator (fun _ : ℝ => (1 : ℝ)) z

end PathLaws

end
