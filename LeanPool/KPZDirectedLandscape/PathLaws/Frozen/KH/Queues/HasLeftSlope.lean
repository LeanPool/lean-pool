/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Has left slope -/

@[expose] public section

open Filter Topology

namespace PathLaws.Queues

/-- The limiting slope of the ratio `f x / x` as `x` tends to negative infinity. -/
def hasLeftSlope (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun x : ℝ => f x / x) atBot (𝓝 a)

end PathLaws.Queues

end
