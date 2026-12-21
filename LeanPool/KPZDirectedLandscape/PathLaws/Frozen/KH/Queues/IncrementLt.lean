/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.Increment
public import Mathlib.Basic.Real.Basic

/-! # Increment lt -/

@[expose] public section


namespace PathLaws.Queues

/-- Strict comparison of the increments of two paths over every ordered time pair. -/
def incrementLt (f g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x < y → increment f x y < increment g x y

end PathLaws.Queues

end
