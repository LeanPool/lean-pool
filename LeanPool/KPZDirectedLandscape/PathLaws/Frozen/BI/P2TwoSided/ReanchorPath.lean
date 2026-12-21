/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Reanchor path -/

@[expose] public section

namespace PathLaws

/-- Shift time by `a` and subtract the value at the new origin. -/
def reanchorPath (a : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun x := w (x + a) - w a
  continuous_toFun :=
    (w.continuous.comp (continuous_id.add continuous_const)).sub
      continuous_const

end PathLaws

end
