/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.Increment
public import Mathlib.Basic.Real.Basic

/-! # Increment le -/

@[expose] public section


namespace PathLaws.Queues

/-- The pointwise comparison of the increments of two paths over ordered times. -/
def incrementLe (f g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x < y → increment f x y ≤ increment g x y

end PathLaws.Queues

end
