/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Rescale brownian path -/

@[expose] public section

open Set
universe u v

namespace PathLaws

/-- Evaluate the path at time `a * x` and multiply its height by `c`. -/
noncomputable def rescaleBrownianPath (a c : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun x := c * w (a * x)
  continuous_toFun := continuous_const.mul
    (w.continuous.comp (continuous_const.mul continuous_id))

end PathLaws

end
